import Multiflow.Optimization.SupportReduction.DoubleCliqueCompactBasisRead
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-! The capacity rows control the number of lanes in an independent compact support. -/
namespace Multiflow.DoubleClique.CompactBasisRead
open Finset CompactTightSystem Island Island.EdgePriceQuery
variable {n m : ℕ} {G : Network n m}

private def columnLane (G : Network n m) (j : Fin (colCount G)) : Option (Axis n m) :=
  ((colNumber G).symm j).elim (fun _ => none) (fun ia => some ia.1)

def activeLanes {C : Coeff G} {c : E G → ℕ}
    (b : CompactBasisWeights.Basis C (CompactTightRead.rhs G c)) : Finset (Axis n m) :=
  univ.filter fun k => ∃ j : Fin b.rank, columnLane G (b.col j) = some k ∧ b.units[j] ≠ 0

private theorem balance_off {hn : 0<n} {f : Pinned G} (k : Axis n m) (v : V G)
    (j : Fin (colCount G)) (h : columnLane G j ≠ some k) :
    matrix hn f (rowNumber G (.inr (k,v))) j = 0 := by
  obtain ⟨z,rfl⟩ := (colNumber G).surjective j
  cases z with
  | inl e => simp [matrix,entry]
  | inr ia =>
    obtain ⟨i,a⟩ := ia
    have ne : k ≠ i := by
      intro eq
      apply h
      simp [columnLane,eq]
    simp [matrix,entry,ne]

/-- Each active lane gives an independent vector in the space of capacity rows. -/
theorem activeLanes_card_le {hn : 0<n} {f : Pinned G} {c : E G → ℕ}
    (C : Coeff G) (same : C=matrix hn f)
    (b : CompactBasisWeights.Basis C (CompactTightRead.rhs G c)) :
    (activeLanes b).card ≤ G.nE := by
  classical
  let A := activeLanes b
  let u (i : A) (j : Fin b.rank) : ℚ :=
    if columnLane G (b.col j) = some i.val then (b.units[j] : ℚ) else 0
  let col (j : Fin b.rank) (r : Fin (rowCount G)) : ℚ := C r (b.col j)
  let contribution (i : A) (r : Fin (rowCount G)) := ∑ j, u i j * col j r
  let cap (i : A) (e : E G) := contribution i (rowNumber G (.inl e))
  have zeroBalance (i : A) (k : Axis n m) (v : V G) :
      contribution i (rowNumber G (.inr (k,v))) = 0 := by
    let r := rowNumber G (.inr (k,v))
    change (∑ j, u i j * col j r) = 0
    have off (j : Fin b.rank) (h : columnLane G (b.col j) ≠ some k) : col j r = 0 := by
      simp only [col,r,same,balance_off k v _ h,Int.cast_zero]
    by_cases eq : k = i.val
    · have reduce : (∑ j, u i j * col j r) = ∑ j, col j r * (b.units[j] : ℚ) := by
        apply sum_congr rfl
        intro j _
        by_cases hj : columnLane G (b.col j) = some k
        · simp [u,←eq,hj,mul_comm]
        · simp [off j hj]
      rw [reduce]
      simpa [col,r,CompactTightRead.rhs] using b.equations r
    · apply sum_eq_zero
      intro j _
      by_cases hj : columnLane G (b.col j) = some i.val
      · have h : columnLane G (b.col j) ≠ some k := by simpa [hj] using Ne.symm eq
        simp [off j h]
      · simp [u,hj]
  have independent : LinearIndependent ℚ cap := by
    apply Fintype.linearIndependent_iff.mpr
    intro z vanish i
    let w (j : Fin b.rank) := ∑ t : A, z t * u t j
    have null : ∑ j : Fin b.rank, w j • col j = 0 := by
      funext r
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
      calc
        (∑ j, w j * col j r) = ∑ t : A, z t * contribution t r := by
          simp only [w,contribution,Finset.sum_mul,Finset.mul_sum,mul_assoc]
          rw [Finset.sum_comm]
        _ = 0 := by
          obtain ⟨row,rfl⟩ := (rowNumber G).surjective r
          cases row with
          | inl e =>
            simpa only [cap,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
              using congrFun vanish e
          | inr kv =>
            obtain ⟨k,v⟩ := kv
            simp [zeroBalance]
    obtain ⟨j,hj,hpos⟩ := (mem_filter.mp i.property).2
    have onlyLane : w j = z i * (b.units[j] : ℚ) := by
      unfold w
      rw [Finset.sum_eq_single i]
      · simp [u,hj]
      · intro t _ hti
        have ne : i.val ≠ t.val := fun h => hti (Subtype.ext h.symm)
        simp [u,hj,ne]
      · simp
    have independentCols : LinearIndependent ℚ col := b.independent
    have hw := Fintype.linearIndependent_iff.mp independentCols w null j
    rw [onlyLane] at hw
    exact (mul_eq_zero.mp hw).resolve_right (by exact_mod_cast hpos)
  simpa [A,Module.finrank_pi] using independent.fintype_card_le_finrank

open private arcUnits units from Multiflow.Optimization.SupportReduction.DoubleCliqueCompactTightRead

theorem net_zero_of_not_active {hn : 0<n} {f : Pinned G} {c : E G → ℕ}
    {C : Coeff G} (b : CompactBasisWeights.Basis C (CompactTightRead.rhs G c))
    {k : Axis n m} (inactive : k ∉ activeLanes b) (e : E G) :
    CompactTightRead.net hn f (fun j => (scatter b)[j]) k e = 0 := by
  have hz (a : Arc G) : (scatter b)[colNumber G (.inr (k,a))] = 0 := by
    simp only [scatter,Fin.getElem_fin,Vector.getElem_ofFn]
    apply sum_eq_zero
    intro j _
    by_cases eq : b.col j = colNumber G (.inr (k,a))
    · have zero : b.units[j] = 0 := by
        by_contra pos
        exact inactive (mem_filter.mpr ⟨mem_univ _,j,by simp [eq,columnLane],pos⟩)
      rw [if_pos eq]
      exact zero
    · simp [eq]
  simp [CompactTightRead.net,arcUnits,units,hz]

end Multiflow.DoubleClique.CompactBasisRead

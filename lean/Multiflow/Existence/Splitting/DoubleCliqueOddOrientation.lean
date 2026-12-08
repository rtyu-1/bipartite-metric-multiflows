import Multiflow.Existence.Splitting.DoubleCliqueOddSupport
import Multiflow.Algorithm.LineMetrics.DoubleCliqueOrientTrails

/-! Decode a balanced orientation of the odd support into a signed edge flow.
Each odd edge receives its orientation sign. Both this flow and the original
integer flow have the same divergence modulo two, so a discrepancy of at
most one at an ordinary vertex forces exact conservation there. -/
namespace Multiflow.DoubleClique.LineFlow

open Multiflow.ThreeTerminal

private def signs {N : ℕ} (rs : List (Fin N × Bool)) : Vector ℤ N :=
  rs.foldr (fun z a => a.set z.1.val (if z.2 then 1 else -1) z.1.isLt) (Vector.replicate N 0)

private theorem sign_cons {N : ℕ} (z : Fin N × Bool) (rs : List (Fin N × Bool)) (e : Fin N) :
    (signs (z :: rs))[e.val] = if z.1 = e then (if z.2 then 1 else -1) else (signs rs)[e.val] := by
  simp [signs, Vector.getElem_set, Fin.ext_iff]

private theorem sign_off {N : ℕ} (rs : List (Fin N × Bool)) (e : Fin N) (h : e ∉ rs.map Prod.fst) :
    (signs rs)[e.val] = 0 := by
  induction rs with
  | nil => simp [signs]
  | cons z rs ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at h
    simp [sign_cons, Ne.symm h.1, ih h.2]

private theorem sign_on {N : ℕ} (rs : List (Fin N × Bool)) (e : Fin N) (h : e ∈ rs.map Prod.fst) :
    (signs rs)[e.val] = 1 ∨ (signs rs)[e.val] = -1 := by
  induction rs with
  | nil => simp at h
  | cons z rs ih =>
    by_cases eq : z.1 = e
    · cases hb : z.2 <;> simp [sign_cons,eq,hb]
    · rw [sign_cons,if_neg eq]
      exact ih (by simpa [Ne.symm eq] using h)

private theorem divergence_signs {N : ℕ} {α : Type} [DecidableEq α] (t h : Fin N → α)
    (rs : List (Fin N × Bool)) (hnd : (rs.map Prod.fst).Nodup) (v : α) :
    divergence t h (fun e => (signs rs)[e.val]) v = signedSum t h rs v := by
  induction rs with
  | nil => simp [divergence,signs,signedSum]
  | cons z rs ih =>
    obtain ⟨fresh,ht⟩ := List.nodup_cons.mp hnd
    let term (A : Vector ℤ N) (e : Fin N) :=
      (if t e = v then A[e.val] else 0) - (if h e = v then A[e.val] else 0)
    have split (e : Fin N) : term (signs (z::rs)) e =
        (if z.1 = e then contribution t h z v else 0) + term (signs rs) e := by
      by_cases eq : z.1 = e
      · subst e
        simp [term,sign_cons,sign_off rs _ fresh,contribution]
      · simp [term,sign_cons,eq]
    change (∑ e, term (signs (z :: rs)) e) = contribution t h z v + signedSum t h rs v
    simp_rw [split]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ _), ← ih ht]
    rfl

variable {n m : ℕ}

structure OddRead (G : Network n m) (x : Fin G.nE → ℤ) where
  val : Fin G.nE → ℤ
  property : (∀ e, (if x e % 2 = 0 then val e = 0 else val e = 1 ∨ val e = -1)) ∧
    ∀ v, (∀ t, v ≠ G.terminal t) →
      divergence (fun e => (G.edge e).1) (fun e => (G.edge e).2) val v = 0
  ops : ℕ
  bound : ops ≤ 40*(G.nE+1)^3

/-- The work and the signed vector share the odd-edge scan, paired trail
searches, and sign-vector writes. -/
def oddOrientationWithWork (G : Network n m) (x : Fin G.nE → ℤ)
    (balanced : ∀ v, (∀ t, v ≠ G.terminal t) →
      divergence (fun e => (G.edge e).1) (fun e => (G.edge e).2) x v = 0) :
    OddRead G x := by
  let t (e : E G) := (G.edge e).1
  let h (e : E G) := (G.edge e).2
  let r := orientEdgesWithWork t h (oddEdges G x)
  let a := signs r.val
  let z (e : E G) := a[e.val]
  have mem (e : E G) : e ∈ r.val.map Prod.fst ↔ x e % 2 ≠ 0 :=
    r.property.1.mem_iff.trans (mem_oddEdges G x e)
  have support (e : E G) : if x e % 2 = 0 then z e = 0 else z e = 1 ∨ z e = -1 := by
    split
    · next he => exact sign_off _ _ (fun he' => (mem e).mp he' he)
    · next he => exact sign_on _ _ ((mem e).mpr he)
  have cap : (oddEdges G x).length≤G.nE := by simpa using (oddEdges_sublist G x).length_le
  have len : r.val.length=(oddEdges G x).length := by simpa using r.property.1.length_eq
  have poly := Nat.pow_le_pow_left (Nat.add_le_add_right cap 1) 3
  refine ⟨z,⟨support,?_⟩,r.ops+4*G.nE+2*r.val.length+1,?_⟩
  case refine_2 =>
    rw [len]
    nlinarith only [r.bound,poly,cap,Nat.zero_le (G.nE^2),Nat.zero_le (G.nE^3)]
  intro v hv
  have bound := r.property.2 v
  rw [← divergence_signs t h r.val (r.property.1.nodup_iff.mpr (oddEdges_nodup G x))] at bound
  change |divergence t h z v| ≤ 1 at bound
  let q (e : E G) := (x e - z e) / 2
  have edge (e : E G) : x e = z e + 2 * q e := by
    have hs := support e
    dsimp [q]
    split at hs <;> omega
  have eq : divergence t h x v = divergence t h z v + 2 * divergence t h q v := by
    unfold divergence
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    have he := edge e
    split_ifs <;> omega
  have zero : divergence t h x v = 0 := balanced v hv
  change divergence t h z v = 0
  obtain ⟨lo,hi⟩ := abs_le.mp bound
  omega

/-- A conserved signed orientation, equal to zero on even-flow edges and
to a unit sign on odd-flow edges. -/
def oddOrientation (G : Network n m) (x : Fin G.nE → ℤ)
    (balanced : ∀ v, (∀ t, v ≠ G.terminal t) →
      divergence (fun e => (G.edge e).1) (fun e => (G.edge e).2) x v = 0) :
    {z : Fin G.nE → ℤ //
      (∀ e, (if x e % 2 = 0 then z e = 0 else z e = 1 ∨ z e = -1)) ∧
      ∀ v, (∀ t, v ≠ G.terminal t) →
        divergence (fun e => (G.edge e).1) (fun e => (G.edge e).2) z v = 0} :=
  let r := oddOrientationWithWork G x balanced
  ⟨r.val,r.property⟩

end Multiflow.DoubleClique.LineFlow

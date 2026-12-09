import Multiflow.Complexity.Pricing.DoubleCliqueGramAnswer
import Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialSupport

/-! Turn an exact nonnegative solution of an integer equality system
into integer numerators with a graph-controlled common denominator. Only
the Gram matrix is inverted; the right-hand side enters by integer
matrix-vector multiplication. -/
namespace Multiflow.DoubleClique.CompactBasisWeights
open Matrix Finset Multiflow.AlgorithmArithmetic.InitialBox Multiflow.AlgorithmArithmetic.InitialBox.Physical
open AlgorithmArithmeticCG (Work BoundedWork coordinates)
variable {E d : ℕ}
private abbrev Mat := Matrix (Fin E) (Fin d) ℤ
private def row (C : Mat (E:=E) (d:=d)) (e : Fin E) : Vec d := fun i => (C e i : ℚ)
private def rows (C : Mat (E:=E) (d:=d)) := (List.finRange E).map (row C)

private def sys (C : Mat (E:=E) (d:=d)) (b : Fin E → ℕ) : SupportReduction.System d where
  feasible x := ∀ e, x ⬝ᵥ row C e = b e
  null w := ∀ a ∈ rows C, w ⬝ᵥ a = 0
  move x w t hx hw e := by
    have hz := hw _ (List.mem_map.mpr ⟨e,List.mem_finRange _,rfl⟩)
    change (x-t • w) ⬝ᵥ row C e = _
    simp [sub_dotProduct,smul_dotProduct,hz,hx]
  neg w hw a ha := by change (-w) ⬝ᵥ a = 0; simp [neg_dotProduct,hw a ha]
  find := SupportElimination.findDependency (rows C)
  some_spec := SupportElimination.findDependency_some
  none_spec := SupportElimination.findDependency_none

private theorem independent_on (C : Mat (E:=E) (d:=d)) (b : Fin E → ℕ) (x : Vec d)
    (ind : ∀ w, (sys C b).null w → Included w x → ¬Nonzero w) :
    LinearIndependent ℚ (fun i : activeColumns x => fun e => (C e i.val : ℚ)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c eq i
  let w : Vec d := fun j => if h : j ∈ activeColumns x then c ⟨j,h⟩ else 0
  have inc : Included w x := by intro j hj; simp [w,activeColumns,hj]
  have ker : (sys C b).null w := by
    intro a ha
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha
    let term (j : activeColumns x) := c j * row C e j.val
    have restrict : w ⬝ᵥ row C e =
        ∑ j, if h : j ∈ activeColumns x then term ⟨j,h⟩ else 0 := by
      apply sum_congr rfl
      intro j _
      by_cases hj : j ∈ activeColumns x <;> simp [w,hj,term]
    rw [restrict,←sum_attach_eq_sum_dite,←univ_eq_attach]
    simpa only [term,row,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun eq e
  by_contra hi
  exact ind w ker inc ⟨i.val,by simpa only [w,dif_pos i.property] using hi⟩

private theorem active_sum {d : ℕ} (x z : Vec d) :
    (∑ i : Fin (activeColumns x).card, x ((activeColumns x).orderEmbOfFin rfl i) *
      z ((activeColumns x).orderEmbOfFin rfl i)) = x ⬝ᵥ z := by
  let s := activeColumns x
  let f := fun j => x j * z j
  calc
    _ = ∑ i : s, f i := (s.orderIsoOfFin rfl).toEquiv.sum_comp (fun i : s => f i)
    _ = ∑ i ∈ s, f i := (Finset.sum_subtype s (by simp) f).symm
    _ = _ := by
      apply sum_subset (subset_univ _)
      intro i _ hi
      have h : x i = 0 := by simpa [s,activeColumns] using hi
      simp [f,h]

structure Basis (C : Mat (E:=E) (d:=d)) (b : Fin E → ℕ) where
  rank : ℕ
  col : Fin rank ↪ Fin d
  independent : LinearIndependent ℚ (fun j e => (C e (col j):ℚ))
  den : ℕ
  positive : 0 < den
  units : Vector ℕ rank
  equations : ∀ e, ∑ j : Fin rank, (C e (col j):ℚ) * (units[j]:ℚ) = (b e:ℚ)*den

/-- Start from any exact feasible point; its numerical denominators are
never inspected by the support reducer or by the integer serializer. -/
def encode (C : Mat (E:=E) (d:=d)) (b : Fin E → ℕ) (x : Vec d)
    (ok : (C.map (Int.castRingHom ℚ)).mulVec x = fun e => (b e : ℚ)) (nn : ∀ i, 0≤x i) :
    {out : Work (Basis C b) // out.ops ≤ 64*(1+E+d)^4} := by
  let cap := d+(E+d)*(4*d^2+2*d+1)+d^2
  let find (z : Vec d) : BoundedWork (Option (Vec d)) cap :=
    let a := SupportElimination.findDependencyWork (rows C) z
    ⟨a.value,a.ops,by simpa [cap,rows] using SupportElimination.findDependencyWork_le (rows C) z⟩
  have start : (sys C b).feasible x := by
    intro e
    rw [dotProduct_comm]
    exact congrFun ok e
  let run := SupportReduction.reduceWithWork (sys C b) cap find (fun _ => rfl) x start nn
  let a := run.value
  let s := activeColumns a.point
  let ids := Vector.ofFn (s.orderEmbOfFin rfl)
  let ix : Fin s.card ↪ Fin d := ⟨fun j => ids[j],by
    simpa [ids] using (s.orderEmbOfFin rfl).injective⟩
  have atIx (i : Fin s.card) : ix i = (s.orderEmbOfFin rfl) i := by simp [ix,ids]
  have li := (independent_on C b a.point a.independent).comp _ (s.orderIsoOfFin rfl).injective
  have ind : LinearIndependent ℚ (fun j e => (C e (ix j):ℚ)) := by simpa only [atIx] using li
  let A : Matrix (Fin E) (Fin s.card) ℤ := fun e j => C e (ix j)
  let w := GramAnswer.weights A b
  have rep : (A.map (Int.castRingHom ℚ)).mulVec (fun j => a.point (ix j)) = fun e => (b e : ℚ) := by
    funext e
    change A.map (Int.castRingHom ℚ) e ⬝ᵥ _ = _
    rw [dotProduct_comm]
    simpa only [A,Matrix.map_apply,Int.coe_castRingHom,atIx,row] using
      (active_sum a.point (row C e)).trans (a.affine e)
  obtain ⟨pos,weight⟩ := GramAnswer.weights_spec A b (fun j => a.point (ix j)) ind (fun j => a.nonnegative _) rep
  refine ⟨⟨⟨s.card,ix,ind,w.value.den,pos,w.value.units,?_⟩,run.ops+w.ops+d⟩,?_⟩
  · intro e
    rw [←congrFun rep e,Matrix.mulVec,dotProduct,sum_mul]
    apply sum_congr rfl; intro j _
    rw [weight j]; change (C e (ix j):ℚ) * (a.point (ix j)*w.value.den) = ((C e (ix j):ℚ)*a.point (ix j))*w.value.den; ring
  · have sd : s.card ≤ d := by simpa using card_le_card (subset_univ s)
    have dim : s.card ≤ E := by simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using ind.fintype_card_le_finrank
    have before : (activeColumns x).card ≤ d := by simpa using card_le_card (subset_univ (activeColumns x))
    have piv : a.pivots ≤ d := by have h := a.budget; omega
    have bill := run.ops_le
    have gram := GramAnswer.weights_work A b dim
    apply (Nat.add_le_add_right (Nat.add_le_add (bill.trans (Nat.add_le_add (Nat.mul_le_mul_right cap (Nat.add_le_add_right piv 1)) (Nat.mul_le_mul_right _ piv))) gram) d).trans
    dsimp only [cap]
    nlinarith only [Nat.zero_le E,Nat.zero_le d,Nat.zero_le (E*d),Nat.zero_le (E^2*d^2),
      Nat.zero_le (E^3*d),Nat.zero_le (E*d^3),Nat.zero_le (E^2*d),Nat.zero_le (E*d^2),
      Nat.zero_le (d^2),Nat.zero_le (d^3),Nat.zero_le (d^4),Nat.zero_le (E^2),Nat.zero_le (E^3),Nat.zero_le (E^4)]
end Multiflow.DoubleClique.CompactBasisWeights

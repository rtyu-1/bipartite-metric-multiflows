import Multiflow.Optimization.ConjugateGradient.AlgorithmArithmeticSparseDirection
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Dikin feasibility and contraction of the Newton decrement for an exact
full step in the concrete logarithmic barrier. All identities are rational. -/
namespace Multiflow.AlgorithmArithmeticSparse.Newton
open AlgorithmArithmeticCG (coordinates)

abbrev RowIndex (G : Instance) := Fin (constraints G).length
def row (G : Instance) (j : RowIndex G) := (constraints G)[j.val]
def relative (G : Instance) (x p : Vec (dimension G)) (j : RowIndex G) :=
  rowDot (row G j).terms p / slack (row G j) x

/-- Squared local Hessian norm, expressed using the actual sparse inequalities. -/
def energy (G : Instance) (x p : Vec (dimension G)) := ∑ j : RowIndex G,(relative G x p j)^2

def shift (x p : Vec d) : Vec d := Vector.ofFn fun i=>x[i.val]+p[i.val]

private theorem slack_shift (c : Constraint d) (x p : Vec d) :
    slack c (shift x p) = slack c x + rowDot c.terms p := by
  simp only [slack,rowDot_eq,shift,Vector.getElem_ofFn,mul_add,Finset.sum_add_distrib]
  ring

private theorem indexed (cs : List (Constraint d)) (f : Constraint d→ℚ) :
    (cs.map f).sum = ∑ i : Fin cs.length,f cs[i.val] := by
  rw [←List.ofFn_getElem_eq_map,Fin.sum_ofFn]

private theorem inter_row {G : Instance} {x : Vec (dimension G)} (inter : interior G x)
    (j : RowIndex G) : 0<slack (row G j) x := inter _ (List.getElem_mem _)

theorem pairing_local (G : Instance) (x p y : Vec (dimension G)) :
    pairing p (product (pricingRows G x) y).value =
      ∑ j : RowIndex G,relative G x p j * relative G x y j := by
  rw [pairing_product]
  simp only [pricingRows,List.map_map,indexed]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Function.comp_apply,weighted,contribution,relative,row]
  ring

theorem energy_eq (G : Instance) (x p : Vec (dimension G)) :
    energy G x p = pairing p (product (pricingRows G x) p).value := by
  rw [pairing_local];simp [energy,pow_two]

theorem shift_interior (G : Instance) {x : Vec (dimension G)} (inter : interior G x)
    {p : Vec (dimension G)} (small : energy G x p < 1) : interior G (shift x p) := by
  intro c hc
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hc
  let k : RowIndex G := ⟨j,hj⟩
  have old := inter_row inter k
  have h := Finset.single_le_sum (f:=fun i=> (relative G x p i)^2)
    (fun i _=>sq_nonneg _) (Finset.mem_univ k)
  have sm : (relative G x p k)^2 < 1 := lt_of_le_of_lt h small
  have one : -1 < relative G x p k := by nlinarith [sq_nonneg (relative G x p k + 1)]
  have bound := (lt_div_iff₀ old).mp one
  rw [slack_shift]
  change 0 < slack (row G k) x + rowDot (row G k).terms p
  linarith

/-- The full Newton equation tested against an arbitrary physical direction. -/
theorem tested (G : Instance) {x : Vec (dimension G)} (inter : interior G x)
    (q p : Vec (dimension G)) :
    (∑ j : RowIndex G,relative G x p j * relative G x (direction G x q).value j) =
      -(pairing p q) + ∑ j : RowIndex G,relative G x p j := by
  rw [←pairing_local]
  let y := (direction G x q).value
  have entry (i : Fin (dimension G)) : (product (pricingRows G x) y).value[i.val]=
      -q[i.val]+∑ j : RowIndex G, coefficient (row G j).terms i / slack (row G j) x := by
    calc
      _ = (operator (pricingRows G x) (coordinates y)) i := congrFun (realizes _ _) i
      _ = _ := by
        rw [direction_correct G inter q i]
        simp only [pricingRows,List.map_map,indexed,Function.comp_apply,weighted,row]
  change pairing p (product (pricingRows G x) y).value = _
  unfold pairing
  simp only [entry,mul_add,mul_neg,Finset.sum_add_distrib,Finset.sum_neg_distrib,Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [relative,rowDot_eq,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- For the same objective, taking an exact full Newton step squares the
decrement bound. The condition on the first decrement ensures strict
feasibility of the next point. -/
theorem full_step_contraction (G : Instance) {x : Vec (dimension G)} (inter : interior G x)
    (q : Vec (dimension G)) (small : energy G x (direction G x q).value < 1) :
    let y := (direction G x q).value
    let x' := shift x y
    interior G x' ∧ energy G x' (direction G x' q).value ≤ (energy G x y)^2 := by
  let y := (direction G x q).value
  let x' := shift x y
  let z := (direction G x' q).value
  have next : interior G x' := shift_interior G inter small
  refine ⟨next,?_⟩
  let a := relative G x' z
  let b := relative G x y
  have expand (j : RowIndex G) :
      a j - relative G x z j + relative G x z j*b j = a j*(b j)^2 := by
    have s := (inter_row inter j).ne'
    have t := (inter_row next j).ne'
    change slack (row G j) (shift x y) ≠ 0 at t
    rw [slack_shift] at t
    dsimp only [a,b,relative,x']
    rw [slack_shift]
    field_simp [s,t]
    ring
  have now := tested G inter q z
  have later := tested G next q z
  change (∑ j : RowIndex G, relative G x z j * b j) = _ at now
  change (∑ j : RowIndex G, a j * a j) = -(pairing z q) + ∑ j : RowIndex G,a j at later
  have station : (∑ j : RowIndex G,(a j)^2) = ∑ j : RowIndex G,a j*(b j)^2 := by
    simp_rw [←expand,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    simp only [sq]
    linarith
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (fun j=>(b j)^2)
  have fourth := Finset.sum_sq_le_sq_sum_of_nonneg (s:=Finset.univ) (f:=fun j : RowIndex G=>(b j)^2)
    (fun j _=>sq_nonneg _)
  rw [←station] at cs
  let A := ∑ j : RowIndex G,(a j)^2
  let B := ∑ j : RowIndex G,(b j)^2
  have nonneg : 0≤A := Finset.sum_nonneg fun j _=>sq_nonneg _
  have h : A^2 ≤ A*B^2 := cs.trans (mul_le_mul_of_nonneg_left fourth nonneg)
  change A≤B^2
  by_cases pos : A=0
  · rw [pos];exact sq_nonneg _
  · have hp := lt_of_le_of_ne nonneg (Ne.symm pos)
    rw [pow_two] at h
    exact le_of_mul_le_mul_left h hp

end Multiflow.AlgorithmArithmeticSparse.Newton

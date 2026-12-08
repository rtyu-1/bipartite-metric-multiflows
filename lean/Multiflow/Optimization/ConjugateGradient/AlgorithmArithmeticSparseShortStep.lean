import Multiflow.Optimization.ConjugateGradient.AlgorithmArithmeticSparseStep

/-! Multiplicative path-parameter updates and recentering for the physical
constraint system, using the squared decrement from the exact Newton solve. -/
namespace Multiflow.AlgorithmArithmeticSparse.Newton

def scale (r : ℚ) (q : Vec d) : Vec d := Vector.ofFn fun i=>r*q[i.val]

private theorem pairing_scale (p q : Vec d) (r : ℚ) : pairing p (scale r q) = r*pairing p q := by
  simp only [pairing,scale,Vector.getElem_ofFn,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The new relative Newton steps are the orthogonal projection of the
old relative steps after the parameter change. -/
theorem parameter_bound (G : Instance) {x : Vec (dimension G)} (inter : interior G x)
    (q : Vec (dimension G)) (t : ℚ) :
    energy G x (direction G x (scale (1+t) q)).value ≤
      2*(1+t)^2 * energy G x (direction G x q).value + 2*t^2*(constraints G).length := by
  let y := (direction G x q).value
  let z := (direction G x (scale (1+t) q)).value
  let a := relative G x z
  let b := relative G x y
  let u (j : RowIndex G) := (1+t)*b j-t
  let A := ∑ j : RowIndex G,(a j)^2
  have old := tested G inter q z
  have nex := tested G inter (scale (1+t) q) z
  change (∑ j : RowIndex G,a j*b j)=_ at old
  change (∑ j : RowIndex G,a j*a j)= -(pairing z (scale (1+t) q)) + ∑ j : RowIndex G,a j at nex
  rw [pairing_scale] at nex
  have ident : A = ∑ j : RowIndex G, a j*u j := by
    have term (j : RowIndex G) : a j*u j=(1+t)*(a j*b j)-t*a j := by dsimp [u];ring
    simp only [term,Finset.sum_sub_distrib,←Finset.mul_sum]
    dsimp only [A]
    simp only [sq]
    rw [nex,old]
    ring
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a u
  rw [←ident] at cs
  change A^2≤A*_ at cs
  have project : A ≤ ∑ j : RowIndex G,(u j)^2 := by
    have nn : 0≤A := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
    by_cases zero : A=0
    · rw [zero];exact Finset.sum_nonneg fun _ _=>sq_nonneg _
    · rw [pow_two] at cs
      exact le_of_mul_le_mul_left cs (lt_of_le_of_ne nn (Ne.symm zero))
  apply project.trans
  have term (j : RowIndex G) : (u j)^2 ≤ 2*(1+t)^2*(b j)^2+2*t^2 := by
    dsimp only [u]
    nlinarith [sq_nonneg ((1+t)*b j+t)]
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _=>term j)
  simpa [Finset.sum_add_distrib,←Finset.mul_sum,energy,b,y,RowIndex,mul_comm (2*t^2)]
    using h

/-- Increasing the objective from q to (1+t)q and taking one full Newton
step restores the invariant E ≤ 1/64. The row-count condition allows
t of order 1/√m, where m counts the sparse inequalities. -/
theorem short_step (G : Instance) {x : Vec (dimension G)} (inter : interior G x)
    (q : Vec (dimension G)) (center : energy G x (direction G x q).value ≤ 1/64)
    (t : ℚ) (t0 : -(1/8)≤t) (t8 : t≤1/8) (rows : t^2*(constraints G).length ≤ 1/64) :
    let q' := scale (1+t) q
    let x' := shift x (direction G x q').value
    interior G x' ∧ energy G x' (direction G x' q').value ≤ 1/64 := by
  let q' := scale (1+t) q
  let y := (direction G x q').value
  have old := parameter_bound G inter q t
  have eqn : 2*(1+t)^2*energy G x (direction G x q).value ≤ 2*(9/8)^2*(1/64:ℚ) := by
    apply mul_le_mul _ center
    · exact Finset.sum_nonneg fun j _=>sq_nonneg _
    · positivity
    · nlinarith [mul_nonneg (show 0≤1/8-t by linarith) (show 0≤1/8+t+2 by linarith)]
  have temp : energy G x y ≤ 1/8 := by
    dsimp only [y,q']
    linarith [eqn,old,rows]
  have contract := full_step_contraction G inter q' (lt_of_le_of_lt temp (by norm_num))
  refine ⟨contract.1,contract.2.trans ?_⟩
  have nn : 0≤energy G x y := Finset.sum_nonneg fun _ _=>sq_nonneg _
  nlinarith [mul_nonneg (show 0≤1/8-energy G x y by linarith) (show 0≤1/8+energy G x y by linarith)]

end Multiflow.AlgorithmArithmeticSparse.Newton

import Multiflow.Optimization.ConjugateGradient.AlgorithmArithmeticSparseShortStep
import Multiflow.Optimization.Pricing.AlgorithmArithmeticSparseOptimum

/-! The centrality certificate bounds the true price gap and the slacks
of the compact length LP, using arbitrary points in its closed box. -/
namespace Multiflow.AlgorithmArithmeticSparse.Newton
open AlgorithmPrice

def costVector (G : Instance) (c : Fin G.nE→ℚ) : Vec (dimension G) :=
  Vector.ofFn fun i=> match (coords G).symm i with
  | .inl e => c e
  | .inr _ => 0

theorem pairing_cost (G : Instance) (c : Fin G.nE→ℚ) (x : Vec (dimension G)) :
    pairing x (costVector G c) = objective G c x := by
  unfold pairing
  rw [←(coords G).sum_comp]
  simp [Fintype.sum_sum_type,costVector,objective,lenVar,mul_comm]

def difference (w x : Vec d) : Vec d := Vector.ofFn fun i=>w[i.val]-x[i.val]
def ratio (G : Instance) (w x : Vec (dimension G)) (i : RowIndex G) :=
  slack (row G i) w/slack (row G i) x

private theorem difference_relative (G : Instance) {x : Vec (dimension G)} (inter : interior G x)
    (w : Vec (dimension G)) (i : RowIndex G) :
    relative G x (difference w x) i = ratio G w x i - 1 := by
  have hn : slack (row G i) x ≠ 0 := (inter _ (List.getElem_mem _)).ne'
  unfold relative ratio
  have eqn : rowDot (row G i).terms (difference w x)=slack (row G i) w-slack (row G i) x := by
    simp only [slack,rowDot_eq,difference,Vector.getElem_ofFn,mul_sub,Finset.sum_sub_distrib]
    ring
  rw [eqn,sub_div,div_self hn]

theorem relative_abs_le (G : Instance) (x p : Vec (dimension G)) {b : ℚ} (nn : 0≤b)
    (bound : energy G x p≤b^2) (i : RowIndex G) : |relative G x p i| ≤ b := by
  have hi := Finset.single_le_sum (f:=fun j=>(relative G x p j)^2) (fun j _=>sq_nonneg _) (Finset.mem_univ i)
  have h := hi.trans bound
  exact (sq_le_sq₀ (abs_nonneg _) nn).mp (by simpa using h)

private theorem ratio_nonneg (G : Instance) {x w : Vec (dimension G)} (inter : interior G x)
    (feas : Feasible G w) (j : RowIndex G) : 0≤ratio G w x j :=
  div_nonneg (feas _ (List.getElem_mem _)) (inter _ (List.getElem_mem _)).le

/-- A rearrangement of the exact Newton equation tests the objective gap
against the row-wise ratios between a feasible reference and the iterate. -/
theorem gap_identity (G : Instance) {x : Vec (dimension G)} (inter : interior G x)
    (q w : Vec (dimension G)) :
    let b := relative G x (direction G x q).value
    let r := ratio G w x
    pairing x q - pairing w q = (∑ j : RowIndex G,(1-b j)) - ∑ j : RowIndex G,r j*(1-b j) := by
  let b := relative G x (direction G x q).value
  let r := ratio G w x
  have h := tested G inter q (difference w x)
  simp only [difference_relative G inter] at h
  change (∑ j : RowIndex G,(r j-1)*b j)= -(pairing (difference w x) q)+∑ j : RowIndex G,(r j-1) at h
  have p : pairing (difference w x) q=pairing w q-pairing x q := by
    simp only [pairing,difference,Vector.getElem_ofFn,sub_mul,Finset.sum_sub_distrib]
  rw [p] at h
  change _= (∑ j : RowIndex G,(1-b j))-∑ j : RowIndex G,r j*(1-b j)
  simp only [sub_mul,mul_sub,one_mul,mul_one,Finset.sum_sub_distrib] at h ⊢
  linarith

theorem gap_upper (G : Instance) {x : Vec (dimension G)} (inter : interior G x)
    (q : Vec (dimension G)) {w : Vec (dimension G)} (feas : Feasible G w)
    (center : energy G x (direction G x q).value≤1/64) :
    pairing x q - pairing w q ≤ (9/8)*(constraints G).length := by
  let b := relative G x (direction G x q).value
  let r := ratio G w x
  have bounds (j : RowIndex G) : -(1/8)≤b j ∧ b j≤1/8 :=
    abs_le.mp (relative_abs_le G _ _ (by norm_num : 0≤(1/8:ℚ)) (by norm_num at *;exact center) j)
  have lower : 0≤∑ j : RowIndex G,r j*(1-b j) := Finset.sum_nonneg fun j _=>
    mul_nonneg (ratio_nonneg G inter feas j) (by linarith [(bounds j).2])
  have upper := Finset.sum_le_sum (s:=Finset.univ) (g:=fun _ : RowIndex G=> (9/8:ℚ))
    (fun j _ => show 1-b j≤9/8 by linarith [(bounds j).1])
  rw [gap_identity G inter q w]
  change (∑ j : RowIndex G,(1-b j)) - ∑ j : RowIndex G,r j*(1-b j) ≤ _
  simpa [RowIndex,mul_comm] using (sub_le_self _ lower).trans upper

/-- At the stated stopping scale, the attainable compact LP optimum is
within a sixteenth of the feasible upper price. -/
theorem price_gap (L : FreeLP) (gamma : Gamma.CriterionSufficient) (G : Instance)
    (c : Fin G.nE→ℚ) (nn : ∀ e,0≤c e) (t : ℚ) (tlarge : 32*(constraints G).length≤t)
    {x : Vec (dimension G)} (inter : interior G x)
    (center : energy G x (direction G x (scale t (costVector G c))).value≤1/64) :
    0≤objective G c x-L.value G c ∧ objective G c x-L.value G c < 1/16 := by
  obtain ⟨⟨w,feas,price⟩,lower⟩ := compact_optimum L gamma G c nn
  let q := scale t (costVector G c)
  have upper := gap_upper G inter q feas center
  have fx : Feasible G x := fun c hc=>(inter c hc).le
  refine ⟨by linarith [lower x fx],?_⟩
  have ev (a : Vec (dimension G)) : pairing a q=t*objective G c a := by
    simp only [q,pairing,scale,Vector.getElem_ofFn,Finset.mul_sum,←pairing_cost G c a]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [ev,ev,price] at upper
  have k : 0<((constraints G).length:ℚ) := by rw [constraints_count];positivity
  by_contra! high
  have bad := mul_le_mul_of_nonneg_right tlarge (show 0≤objective G c x-L.value G c by linarith)
  have strict := mul_le_mul_of_nonneg_left high (show 0≤32*((constraints G).length:ℚ) by positivity)
  nlinarith

end Multiflow.AlgorithmArithmeticSparse.Newton

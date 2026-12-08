import Multiflow.Optimization.Pricing.AlgorithmArithmeticAuxiliary

/-! Switch from the cooled auxiliary objective to the true objective in
one physical Newton step. The coordinate-box constraints supply a uniform
bound on the dual Hessian norm of the perturbation. -/
namespace Multiflow.AlgorithmArithmeticSparse.Newton.Schedule

def squared (x : Vec d) := pairing x x

theorem squared_nonneg (x : Vec d) : 0≤squared x := by
  unfold squared pairing
  exact Finset.sum_nonneg fun _ _=>mul_self_nonneg _

private theorem cauchy (x y : Vec d) : (pairing x y)^2≤squared x*squared y := by
  simpa only [pairing,squared,pow_two] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin d => x[i.val]) (fun i : Fin d => y[i.val])

theorem squared_scale (r : ℚ) (x : Vec d) : squared (scale r x)=r^2*squared x := by
  simp only [squared,pairing,scale,Vector.getElem_ofFn,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _;ring

theorem squared_sub (a b : Vec d) : squared (difference a b) ≤ 2*squared a+2*squared b := by
  simp only [squared,pairing,difference,Vector.getElem_ofFn,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  nlinarith [sq_nonneg (a[i.val]+b[i.val])]

private theorem pairing_sub (p a b : Vec d) :
    pairing p (difference a b)=pairing p a - pairing p b := by
  simp only [pairing,difference,Vector.getElem_ofFn,mul_sub,Finset.sum_sub_distrib]

theorem change_bound (G : Instance) {x : Vec (dimension G)} (inter : interior G x)
    (q p : Vec (dimension G)) :
    energy G x (direction G x p).value ≤
      2*energy G x (direction G x q).value+128*squared (difference q p) := by
  let y := (direction G x q).value
  let z := (direction G x p).value
  let a := relative G x z
  let b := relative G x y
  let A := energy G x z
  let B := energy G x y
  let D := squared (difference q p)
  let h := ∑ j : RowIndex G,a j*b j
  let u := pairing z (difference q p)
  have old := tested G inter q z
  have newton := tested G inter p z
  have eqn : A=h+u := by
    change h=_ at old
    change (∑ j : RowIndex G,a j*a j)=_ at newton
    have au : u=pairing z q-pairing z p := pairing_sub ..
    change (∑ j : RowIndex G,(a j)^2)=h+u
    simp only [sq]
    linarith
  have oh : h^2≤A*B := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have hn : 0≤A := Finset.sum_nonneg fun _ _=>sq_nonneg _
  have nn : 0≤D := squared_nonneg _
  have norm : squared z≤64*A := by
    have hz := coercive G inter z
    rw [←energy_eq] at hz
    change squared z/64≤A at hz
    linarith
  have u2 : u^2≤64*A*D := (cauchy z (difference q p)).trans (mul_le_mul_of_nonneg_right norm nn)
  have total : A^2≤A*(2*B+128*D) := by
    calc
      A^2 = (h+u)^2 := congrArg (·^2) eqn
      _ ≤ 2*h^2+2*u^2 := by nlinarith [sq_nonneg (h-u)]
      _ ≤ _ := by nlinarith [oh,u2]
  by_cases zero : A=0
  · change A ≤ 2*B+128*D
    rw [zero]
    have bn : 0≤B := Finset.sum_nonneg fun _ _=>sq_nonneg _
    linarith
  · rw [pow_two] at total
    exact le_of_mul_le_mul_left total (lt_of_le_of_ne hn (Ne.symm zero))

def recenter (G : Instance) (x q : Vec (dimension G)) : Work (Vec (dimension G)) :=
  let y := direction G x q
  ⟨shift x y.value,y.ops+dimension G⟩

theorem switch_centered (G : Instance) {x q : Vec (dimension G)} (old : Centered G (x,q))
    (p : Vec (dimension G)) (close : squared (difference q p)≤1/16384) :
    let w := (recenter G x p).value
    interior G w ∧ energy G w (direction G w p).value ≤ 1/400 := by
  have bound := change_bound G old.1 q p
  have low : 0≤energy G x (direction G x p).value := Finset.sum_nonneg fun _ _=>sq_nonneg _
  have c := old.2
  change energy G x (direction G x q).value≤1/64 at c
  have small : energy G x (direction G x p).value≤1/20 := by linarith
  have fixed := full_step_contraction G old.1 p (lt_of_le_of_lt small (by norm_num))
  have cross := mul_nonneg (sub_nonneg.mpr small)
    (show 0≤1/20+energy G x (direction G x p).value by linarith)
  refine ⟨fixed.1,fixed.2.trans ?_⟩
  nlinarith only [cross]

/-- Scaling by 1/budget leaves Euclidean squared norm at most 1/65536. -/
def budget (q : Vec d) : ℚ := 256*(1+squared q)

theorem budget_pos (q : Vec d) : 0<budget q := by unfold budget;linarith [squared_nonneg q]

theorem small_scaled {a : ℚ} (q : Vec d) (lo : 0≤a) (hi : a≤1/budget q) :
    squared (scale a q) ≤ 1/65536 := by
  rw [squared_scale]
  have n := squared_nonneg q
  have comp := pow_le_pow_left₀ lo hi 2
  refine (mul_le_mul_of_nonneg_right comp n).trans ?_
  rw [div_pow,one_pow,div_mul_eq_mul_div,one_mul]
  apply (div_le_div_iff₀ (sq_pos_of_pos (budget_pos q)) (by norm_num : (0:ℚ)<65536)).mpr
  unfold budget
  nlinarith [sq_nonneg (squared q)]

def initializePrice (G : Instance) (s : State (dimension G)) (p : Vec (dimension G)) :
    Work (Vec (dimension G)) :=
  let k := (constraints G).length
  (run G (factor .decay k) s (steps k (budget s.2))).bind fun cold =>
      recenter G cold.1 (scale (1/budget p) p)

theorem initializePrice_centered (G : Instance) (s : State (dimension G)) (h : Centered G s)
    (p : Vec (dimension G)) :
    Centered G ((initializePrice G s p).value,scale (1/budget p) p) := by
  let k := (constraints G).length
  let r := factor .decay k
  let i := steps k (budget s.2)
  let cold := (run G r s i).value
  let target := scale (1/budget p) p
  have hc : Centered G cold := run_centered G .decay s h i
  have before : squared cold.2≤1/65536 := by
    have eqn : cold.2=scale (r^i) s.2 := run_objective G r s i
    rw [eqn]
    exact small_scaled _ (pow_nonneg (factor_pos .decay k).le i)
      (target_decay k (budget s.2) (budget_pos _))
  have after : squared target≤1/65536 := small_scaled p (one_div_pos.mpr (budget_pos _)).le le_rfl
  have close : squared (difference cold.2 target)≤1/16384 := by
    linarith [squared_sub cold.2 target]
  have update := switch_centered G hc target close
  exact ⟨update.1,update.2.trans (by norm_num)⟩

/-- All initial points, objectives and stopping times are computed from G
and its price vector. The returned point uses exact rational Newton updates. -/
def exactPricePoint (G : Instance) (c : Fin G.nE→ℚ) : Work (State (dimension G)) :=
  (auxiliaryWork G (start G)).bind fun q =>
    (initializePrice G (start G,q) (costVector G c)).bind fun x =>
      pricePhase G c x (1/budget (costVector G c))

theorem exact_price_gap (L : AlgorithmPrice.FreeLP) (gamma : Gamma.CriterionSufficient) (G : Instance)
    (c : Fin G.nE→ℚ) (nn : ∀ e,0≤c e) :
    let x := (exactPricePoint G c).value.1
    0≤objective G c x-L.value G c ∧ objective G c x-L.value G c<1/16 := by
  let s : State (dimension G) := (start G,auxiliary G (start G))
  let p := costVector G c
  let w := (initializePrice G s p).value
  have h : Centered G (w,scale (1/budget p) p) :=
    initializePrice_centered G s (auxiliary_centered G) p
  exact run_price L gamma G c nn w (1/budget p) (one_div_pos.mpr (budget_pos p)) h

theorem exact_price_ops (G : Instance) (c : Fin G.nE→ℚ) :
    let k := (constraints G).length
    let p := costVector G c
    let a := auxiliary G (start G)
    let C := 6400*(1+G.nV+G.nE)^2
    (exactPricePoint G c).ops ≤ 2*(45+124*G.nE+60*G.nV)+dimension G +
      (steps k (budget a)+steps k (32*k/(1/budget p)))*(2*dimension G+C) +
      C+dimension G := by
  let k := (constraints G).length
  let p := costVector G c
  let a := auxiliary G (start G)
  let s : State (dimension G) := (start G,a)
  let i := steps k (budget a)
  let j := steps k (32*k/(1/budget p))
  let cold := run G (factor .decay k) s i
  let sw := recenter G cold.value.1 (scale (1/budget p) p)
  let hot := pricePhase G c sw.value (1/budget p)
  let C := 6400*(1+G.nV+G.nE)^2
  change (auxiliaryWork G (start G)).ops+((cold.ops+sw.ops)+hot.ops) ≤
    2*(45+124*G.nE+60*G.nV)+dimension G+(i+j)*(2*dimension G+C)+C+dimension G
  have aOps : cold.ops ≤ i*(2*dimension G+C) := run_ops G _ _ _
  have sOps : sw.ops ≤ C+dimension G := Nat.add_le_add_right (direction_quadratic G _ _) _
  have pOps : hot.ops ≤ j*(2*dimension G+C) := pricePhase_ops G c _ _
  rw [auxiliary_ops,Nat.add_mul]
  omega

end Multiflow.AlgorithmArithmeticSparse.Newton.Schedule

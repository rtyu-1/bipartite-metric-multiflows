import Multiflow.Optimization.Pricing.AlgorithmArithmeticSparseGap
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.Ring.Pow

/-! Rational short-step prices. Each block at least doubles the growing
parameter, or at least halves the decreasing parameter. Both phases run
the same physical sparse Newton solve and maintain the squared decrement. -/
namespace Multiflow.AlgorithmArithmeticSparse.Newton.Schedule

def block (k : Nat) := 100*(k.sqrt+1)
def rate (k : Nat) : ℚ := 1/(block k : ℚ)

theorem block_pos (k : Nat) : 0<block k := by unfold block;omega

theorem rate_spec (k : Nat) : 0<rate k ∧ rate k ≤ 1/100 ∧ (rate k)^2*k ≤ 1/10000 := by
  have positive : 0<(block k : ℚ) := by exact_mod_cast block_pos k
  have hundred : (100 : ℚ)≤block k := by
    exact_mod_cast (show 100≤block k by unfold block;omega)
  have sqBound : (10000 : ℚ)*k ≤ (block k : ℚ)^2 := by
    exact_mod_cast (show 10000*k≤(block k)^2 by
      unfold block
      nlinarith only [Nat.lt_succ_sqrt' k])
  refine ⟨one_div_pos.mpr positive,(one_div_le_one_div_of_le (by norm_num) hundred),?_⟩
  unfold rate
  rw [div_pow,one_pow,div_mul_eq_mul_div,one_mul]
  apply (div_le_div_iff₀ (sq_pos_of_pos positive) (by norm_num : (0:ℚ)<10000)).mpr
  linarith

inductive Phase | grow | decay deriving DecidableEq, Repr

def change (phase : Phase) (k : Nat) : ℚ := match phase with
  | .grow => rate k
  | .decay => -(rate k)

def factor (phase : Phase) (k : Nat) : ℚ := 1+change phase k

theorem factor_pos (phase : Phase) (k : Nat) : 0<factor phase k := by
  have h := rate_spec k
  cases phase <;> simp only [factor,change] <;> linarith [h.1,h.2.1]

theorem double_block (k : Nat) : 2 ≤ (factor .grow k)^(block k) := by
  have pos : (block k : ℚ)≠0 := by exact_mod_cast (block_pos k).ne'
  have h := one_add_mul_le_pow (show (-2 : ℚ)≤rate k by linarith [(rate_spec k).1]) (block k)
  have eqn : (block k : ℚ)*rate k=1 := by unfold rate;field_simp
  simpa only [eqn,show (1:ℚ)+1=2 by norm_num,factor,change] using h

theorem halve_block (k : Nat) : (factor .decay k)^(block k) ≤ 1/2 := by
  have p := factor_pos .grow k
  have prod : factor .decay k*factor .grow k ≤ 1 := by
    change (1+-rate k)*(1+rate k) ≤ 1
    nlinarith [sq_nonneg (rate k)]
  have pp := pow_le_pow_left₀ (mul_nonneg (factor_pos .decay k).le p.le) prod (block k)
  rw [mul_pow,one_pow] at pp
  have bound := mul_le_mul_of_nonneg_left (double_block k) (pow_nonneg (factor_pos .decay k).le (block k))
  linarith

def steps (k : Nat) (ratio : ℚ) := block k*Nat.clog 2 ⌈ratio⌉₊

theorem target_grow (k : Nat) (ratio : ℚ) : ratio ≤ (factor .grow k)^(steps k ratio) := by
  let b := Nat.clog 2 ⌈ratio⌉₊
  have lg : (⌈ratio⌉₊ : ℚ)≤(2:ℚ)^b := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1<2) ⌈ratio⌉₊
  rw [steps,pow_mul]
  exact (Nat.le_ceil ratio).trans (lg.trans
    (pow_le_pow_left₀ (by norm_num : (0:ℚ)≤2) (double_block k) b))

theorem target_decay (k : Nat) (ratio : ℚ) (pos : 0<ratio) :
    (factor .decay k)^(steps k ratio) ≤ 1/ratio := by
  let b := Nat.clog 2 ⌈ratio⌉₊
  have lg : (⌈ratio⌉₊ : ℚ)≤(2:ℚ)^b := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1<2) ⌈ratio⌉₊
  rw [steps,pow_mul]
  refine (pow_le_pow_left₀ (pow_nonneg (factor_pos .decay k).le _) (halve_block k) b).trans ?_
  rw [div_pow,one_pow]
  exact one_div_le_one_div_of_le pos ((Nat.le_ceil ratio).trans lg)

/-- The ordered pair consists of the point and the scaled objective. -/
abbrev State (d : Nat) := Vec d × Vec d

def advance (G : Instance) (r : ℚ) (s : State (dimension G)) : Work (State (dimension G)) :=
  let q := scale r s.2
  let newton := direction G s.1 q
  ⟨(shift s.1 newton.value,q),dimension G+newton.ops+dimension G⟩

/-- The scalar factor is fixed over the entire phase. The charge includes
one scalar multiply and one scalar add per coordinate outside the solve. -/
def run (G : Instance) (r : ℚ) (s : State (dimension G)) : Nat → Work (State (dimension G))
  | 0 => ⟨s,0⟩
  | i+1 => (run G r s i).bind (advance G r)

/-- Carry the current Newton state and its cumulative charge forward.
Each iteration applies the same step as the defining equations of `run`. -/
private def runLoop (G : Instance) (r : ℚ) (current : Work (State (dimension G))) :
    Nat → Work (State (dimension G))
  | 0 => current
  | i+1 => runLoop G r (current.bind (advance G r)) i

private theorem runLoop_succ (G : Instance) (r : ℚ) (current : Work (State (dimension G))) (i : Nat) :
    runLoop G r current (i+1) = (runLoop G r current i).bind (advance G r) := by
  induction i generalizing current with
  | zero => rfl
  | succ i ih => exact ih (current.bind (advance G r))

private def runTail (G : Instance) (r : ℚ) (s : State (dimension G)) (i : Nat) :=
  runLoop G r ⟨s,0⟩ i

@[csimp] private theorem run_eq_runTail : run = runTail := by
  funext G r s i
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [run,ih]
    exact (runLoop_succ G r ⟨s,0⟩ i).symm

def Centered (G : Instance) (s : State (dimension G)) : Prop :=
  interior G s.1 ∧ energy G s.1 (direction G s.1 s.2).value ≤ 1/64

theorem run_centered (G : Instance) (phase : Phase) (s : State (dimension G)) (start : Centered G s) (i : Nat) :
    Centered G (run G (factor phase (constraints G).length) s i).value := by
  induction i with
  | zero => exact start
  | succ i ih =>
    let k := (constraints G).length
    let a := change phase k
    have h := rate_spec k
    have lo : -(1/8:ℚ)≤a := by cases phase <;> dsimp [a,change] <;> linarith [h.1,h.2.1]
    have hi : a≤(1/8:ℚ) := by cases phase <;> dsimp [a,change] <;> linarith [h.1,h.2.1]
    have rows : a^2*k ≤ (1/64:ℚ) := by
      have hs : a^2=(rate k)^2 := by cases phase <;> simp [a,change]
      rw [hs];linarith [h.2.2]
    exact short_step G ih.1 _ ih.2 a lo hi rows

theorem scale_scale (a b : ℚ) (v : Vec d) : scale a (scale b v)=scale (a*b) v := by
  ext i hi
  simp [scale,mul_assoc]

theorem run_objective (G : Instance) (r : ℚ) (s : State (dimension G)) (i : Nat) :
    (run G r s i).value.2=scale (r^i) s.2 := by
  induction i with
  | zero =>
    change s.2=scale (r^0) s.2
    ext j hj
    simp [scale]
  | succ i ih =>
    change scale r (run G r s i).value.2=_
    rw [ih,scale_scale,pow_succ']

theorem run_ops (G : Instance) (r : ℚ) (s : State (dimension G)) (i : Nat) :
    (run G r s i).ops ≤ i*(2*dimension G+6400*(1+G.nV+G.nE)^2) := by
  induction i with
  | zero => simp [run]
  | succ i ih =>
    change (run G r s i).ops+(dimension G+_+dimension G)≤_
    have h := direction_quadratic G (run G r s i).value.1 (scale r (run G r s i).value.2)
    rw [Nat.succ_mul]
    omega

/-- Run the growing price phase up to at least 32k; the incoming parameter
t₀ measures the initial objective scale at its supplied centered point. -/
def pricePhase (G : Instance) (c : Fin G.nE → ℚ) (x : Vec (dimension G)) (t₀ : ℚ) :
    Work (State (dimension G)) :=
  let k := (constraints G).length
  run G (factor .grow k) (x,scale t₀ (costVector G c)) (steps k (32*k/t₀))

theorem run_price (L : AlgorithmPrice.FreeLP) (gamma : Gamma.CriterionSufficient) (G : Instance)
    (c : Fin G.nE → ℚ) (nn : ∀ e,0≤c e) (x : Vec (dimension G)) (t₀ : ℚ)
    (pos : 0<t₀) (start : Centered G (x,scale t₀ (costVector G c))) :
    let y := (pricePhase G c x t₀).value.1
    0≤objective G c y-L.value G c ∧ objective G c y-L.value G c<1/16 := by
  let k := (constraints G).length
  let r := factor .grow k
  let s : State (dimension G) := (x,scale t₀ (costVector G c))
  let i := steps k (32*k/t₀)
  let z := (run G r s i).value
  have h : Centered G z := run_centered G .grow s start i
  have objective_id : z.2=scale (r^i*t₀) (costVector G c) :=
    (run_objective G r s i).trans (scale_scale _ _ _)
  have high : 32*(k:ℚ) ≤ r^i*t₀ := (div_le_iff₀ pos).mp (target_grow k (32*k/t₀))
  apply price_gap L gamma G c nn (r^i*t₀) high h.1
  rw [←objective_id]
  exact h.2

theorem pricePhase_ops (G : Instance) (c : Fin G.nE → ℚ) (x : Vec (dimension G)) (t₀ : ℚ) :
    let k := (constraints G).length
    (pricePhase G c x t₀).ops ≤ (100*(k.sqrt+1)*Nat.clog 2 ⌈32*(k:ℚ)/t₀⌉₊)*
      (2*dimension G+6400*(1+G.nV+G.nE)^2) := run_ops G _ _ _

end Multiflow.AlgorithmArithmeticSparse.Newton.Schedule

import Multiflow.Optimization.Pricing.DoubleCliqueSparseNewton
import Multiflow.Optimization.Pricing.AlgorithmArithmeticSchedule

/-! Exact path-following and a dual certificate for the bounded binary-coordinate
LP on an arbitrary double-clique network. The Newton equations use the same
metered sparse Hessian solve as the physical LP. -/
namespace Multiflow.DoubleClique.OptimizedPricing.SparseNewton.Barrier

open Multiflow.AlgorithmArithmeticSparse
open Multiflow.AlgorithmArithmeticCG (coordinates)
variable {n m : ℕ}

abbrev interior (G : Network n m) (x : Vec (dim G)) :=
  ∀ r ∈ rows G, 0 < slack r x

private abbrev barrierRows (G : Network n m) (x : Vec (dim G)) := (rows G).map (weighted x)

/-- Prepare the slacks once for both the barrier gradient and exact CG solve. -/
def direction (G : Network n m) (x q : Vec (dim G)) : Work (Vec (dim G)) :=
  (prepare x (rows G)).bind fun rs =>
    (Newton.rhs rs q).bind fun b =>
      let out := Multiflow.AlgorithmArithmeticCG.solve (Newton.realize rs) b
      ⟨out.value, out.ops⟩

theorem direction_correct (G : Network n m) {x : Vec (dim G)} (inter : interior G x)
    (q : Vec (dim G)) (i : Fin (dim G)) :
    Newton.operator (barrierRows G x) (coordinates (direction G x q).value) i =
      -q[i.val] + ((barrierRows G x).map (fun r => coefficient r.terms i / r.slack)).sum := by
  have eqn := congrFun (solve_exact G x (Newton.rhs (barrierRows G x) q).value inter) i
  simp only [direction, solve, Work.bind, (prepare_spec x (rows G)).1] at eqn ⊢
  exact eqn.trans (Newton.rhs_value _ _ _)

abbrev RowIndex (G : Network n m) := Fin (rows G).length
def row (G : Network n m) (j : RowIndex G) := (rows G)[j.val]
def relative (G : Network n m) (x p : Vec (dim G)) (j : RowIndex G) :=
  rowDot (row G j).terms p / slack (row G j) x

/-- Squared local Hessian norm, expressed using the actual sparse inequalities. -/
def energy (G : Network n m) (x p : Vec (dim G)) := ∑ j : RowIndex G,(relative G x p j)^2

private theorem slack_shift (c : Constraint d) (x p : Vec d) :
    slack c (Newton.shift x p) = slack c x + rowDot c.terms p := by
  simp only [slack,rowDot_eq,Newton.shift,Vector.getElem_ofFn,mul_add,Finset.sum_add_distrib]
  ring

private theorem indexed (cs : List (Constraint d)) (f : Constraint d→ℚ) :
    (cs.map f).sum = ∑ i : Fin cs.length,f cs[i.val] := by
  rw [←List.ofFn_getElem_eq_map,Fin.sum_ofFn]

private theorem inter_row {G : Network n m} {x : Vec (dim G)} (inter : interior G x)
    (j : RowIndex G) : 0<slack (row G j) x := inter _ (List.getElem_mem _)

theorem pairing_local (G : Network n m) (x p y : Vec (dim G)) :
    pairing p (product (barrierRows G x) y).value =
      ∑ j : RowIndex G,relative G x p j * relative G x y j := by
  rw [pairing_product]
  simp only [barrierRows,List.map_map,indexed]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Function.comp_apply,weighted,contribution,relative,row]
  ring

theorem energy_eq (G : Network n m) (x p : Vec (dim G)) :
    energy G x p = pairing p (product (barrierRows G x) p).value := by
  rw [pairing_local];simp [energy,pow_two]

theorem shift_interior (G : Network n m) {x : Vec (dim G)} (inter : interior G x)
    {p : Vec (dim G)} (small : energy G x p < 1) : interior G (Newton.shift x p) := by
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
theorem tested (G : Network n m) {x : Vec (dim G)} (inter : interior G x)
    (q p : Vec (dim G)) :
    (∑ j : RowIndex G,relative G x p j * relative G x (direction G x q).value j) =
      -(pairing p q) + ∑ j : RowIndex G,relative G x p j := by
  rw [←pairing_local]
  let y := (direction G x q).value
  have entry (i : Fin (dim G)) : (product (barrierRows G x) y).value[i.val]=
      -q[i.val]+∑ j : RowIndex G, coefficient (row G j).terms i / slack (row G j) x := by
    calc
      _ = (Newton.operator (barrierRows G x) (coordinates y)) i := congrFun (Newton.realizes _ _) i
      _ = _ := by
        rw [direction_correct G inter q i]
        simp only [barrierRows,List.map_map,indexed,Function.comp_apply,weighted,row]
  change pairing p (product (barrierRows G x) y).value = _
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
theorem full_step_contraction (G : Network n m) {x : Vec (dim G)} (inter : interior G x)
    (q : Vec (dim G)) (small : energy G x (direction G x q).value < 1) :
    let y := (direction G x q).value
    let x' := Newton.shift x y
    interior G x' ∧ energy G x' (direction G x' q).value ≤ (energy G x y)^2 := by
  let y := (direction G x q).value
  let x' := Newton.shift x y
  let z := (direction G x' q).value
  have next : interior G x' := shift_interior G inter small
  refine ⟨next,?_⟩
  let a := relative G x' z
  let b := relative G x y
  have expand (j : RowIndex G) :
      a j - relative G x z j + relative G x z j*b j = a j*(b j)^2 := by
    have s := (inter_row inter j).ne'
    have t := (inter_row next j).ne'
    change slack (row G j) (Newton.shift x y) ≠ 0 at t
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

private theorem pairing_scale (p q : Vec d) (r : ℚ) : pairing p (Newton.scale r q) = r*pairing p q := by
  simp only [pairing,Newton.scale,Vector.getElem_ofFn,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The new relative Newton steps are the orthogonal projection of the
old relative steps after the parameter change. -/
theorem parameter_bound (G : Network n m) {x : Vec (dim G)} (inter : interior G x)
    (q : Vec (dim G)) (t : ℚ) :
    energy G x (direction G x (Newton.scale (1+t) q)).value ≤
      2*(1+t)^2 * energy G x (direction G x q).value + 2*t^2*(rows G).length := by
  let y := (direction G x q).value
  let z := (direction G x (Newton.scale (1+t) q)).value
  let a := relative G x z
  let b := relative G x y
  let u (j : RowIndex G) := (1+t)*b j-t
  let A := ∑ j : RowIndex G,(a j)^2
  have old := tested G inter q z
  have nex := tested G inter (Newton.scale (1+t) q) z
  change (∑ j : RowIndex G,a j*b j)=_ at old
  change (∑ j : RowIndex G,a j*a j)= -(pairing z (Newton.scale (1+t) q)) + ∑ j : RowIndex G,a j at nex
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
theorem short_step (G : Network n m) {x : Vec (dim G)} (inter : interior G x)
    (q : Vec (dim G)) (center : energy G x (direction G x q).value ≤ 1/64)
    (t : ℚ) (t0 : -(1/8)≤t) (t8 : t≤1/8) (rows : t^2*(rows G).length ≤ 1/64) :
    let q' := Newton.scale (1+t) q
    let x' := Newton.shift x (direction G x q').value
    interior G x' ∧ energy G x' (direction G x' q').value ≤ 1/64 := by
  let q' := Newton.scale (1+t) q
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


/-- Newton residual correction of the barrier reciprocal. These rational
multipliers represent the exact objective, including away from the center. -/
def multiplier (G : Network n m) (x q : Vec (dim G)) (j : RowIndex G) : ℚ :=
  (1 - relative G x (direction G x q).value j) / slack (row G j) x

theorem stationarity (G : Network n m) {x : Vec (dim G)} (inter : interior G x)
    (q p : Vec (dim G)) :
    pairing p q = ∑ j : RowIndex G, rowDot (row G j).terms p * multiplier G x q j := by
  have h := tested G inter q p
  calc
    _ = (∑ j : RowIndex G, relative G x p j) -
        ∑ j : RowIndex G, relative G x p j * relative G x (direction G x q).value j := by linarith
    _ = _ := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      unfold multiplier relative
      ring

def dualValue (G : Network n m) (x q : Vec (dim G)) : ℚ :=
  ∑ j : RowIndex G, (row G j).rhs * multiplier G x q j

/-- Exact complementary slackness accounting at any comparison point. -/
theorem gap_identity (G : Network n m) {x : Vec (dim G)} (inter : interior G x)
    (q w : Vec (dim G)) :
    pairing w q - dualValue G x q = ∑ j : RowIndex G, slack (row G j) w * multiplier G x q j := by
  rw [stationarity G inter q w, dualValue, ← Finset.sum_sub_distrib]
  simp only [slack, sub_mul]

private theorem relative_abs_le (G : Network n m) (x p : Vec (dim G))
    {δ : ℚ} (pos : 0 ≤ δ) (h : energy G x p ≤ δ^2) (j : RowIndex G) :
    |relative G x p j| ≤ δ := by
  have one := Finset.single_le_sum (f := fun j => (relative G x p j)^2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  exact (sq_le_sq₀ (abs_nonneg _) pos).mp (by simpa using one.trans h)

/-- A computable rational dual lower bound and a scale-sensitive upper gap;
the comparison point may lie on the boundary of the compact polytope. -/
theorem gap_certificate (G : Network n m) {x : Vec (dim G)} (inter : interior G x)
    (q : Vec (dim G)) {δ : ℚ} (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1)
    (central : energy G x (direction G x q).value ≤ δ^2) :
    (∀ j, 0 ≤ multiplier G x q j) ∧
    (∀ w, (∀ r ∈ rows G, 0 ≤ slack r w) → dualValue G x q ≤ pairing w q) ∧
    pairing x q - dualValue G x q ≤ (1+δ) * (rows G).length := by
  have bound j := abs_le.mp (relative_abs_le G _ _ δ0 central j)
  have positive (j : RowIndex G) : 0 ≤ multiplier G x q j :=
    div_nonneg (by linarith [(bound j).2]) (inter_row inter j).le
  refine ⟨positive, ?_, ?_⟩
  · intro w hw
    have h := gap_identity G inter q w
    have nn : 0 ≤ ∑ j : RowIndex G, slack (row G j) w * multiplier G x q j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hw _ (List.getElem_mem _)) (positive j)
    linarith
  · rw [gap_identity G inter q x]
    have term (j : RowIndex G) : slack (row G j) x * multiplier G x q j ≤ 1+δ := by
      unfold multiplier
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ (inter_row inter j).ne']
      linarith [(bound j).1]
    simpa [RowIndex, add_mul, mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun j _ => term j)

/-- Apply the certificate to any unscaled objective. A barrier parameter
larger than twice the row count suffices for error strictly below one when
the squared decrement is at most 1/64. -/
theorem scaled_gap_lt_one (G : Network n m) {x : Vec (dim G)} (inter : interior G x)
    (c w : Vec (dim G)) (feas : ∀ r ∈ rows G, 0 ≤ slack r w)
    (t : ℚ) (large : 2 * ((rows G).length : ℚ) < t)
    (central : energy G x (direction G x (Newton.scale t c)).value ≤ 1/64) :
    pairing x c - pairing w c < 1 := by
  have h := gap_certificate G inter (Newton.scale t c) (δ := 1/8) (by norm_num) (by norm_num)
    (by norm_num at *; exact central)
  have weak := h.2.1 w feas
  have comp := h.2.2
  rw [pairing_scale] at weak comp
  have nonneg : 0 ≤ ((rows G).length : ℚ) := by positivity
  by_contra! high
  have bad := mul_le_mul_of_nonneg_left high (show 0 ≤ t by linarith)
  linarith


theorem scaled_gap_lt_half (G : Network n m) {x : Vec (dim G)} (inter : interior G x)
    (c w : Vec (dim G)) (feas : ∀ r ∈ rows G, 0 ≤ slack r w)
    (t : ℚ) (large : 3 * ((rows G).length : ℚ) < t)
    (central : energy G x (direction G x (Newton.scale t c)).value ≤ 1/64) :
    pairing x c - pairing w c < 1/2 := by
  have h := gap_certificate G inter (Newton.scale t c) (δ := 1/8) (by norm_num) (by norm_num)
    (by norm_num at *; exact central)
  have weak := h.2.1 w feas
  have comp := h.2.2
  rw [pairing_scale] at weak comp
  have nonneg : 0 ≤ ((rows G).length : ℚ) := by positivity
  by_contra! high
  have bad := mul_le_mul_of_nonneg_left high (show 0 ≤ t by linarith)
  linarith

/-- The extra metered step beyond the physical CG solve is its sparse gradient. -/
theorem direction_quadratic (G : Network n m) (x q : Vec (dim G)) :
    (direction G x q).ops ≤ 81*((1+k n m)*(1+G.nV+G.nE))^2 := by
  let b := (1+k n m)*(1+G.nV+G.nE)
  let rs := barrierRows G x
  have cost := solve_quadratic G x (Newton.rhs rs q).value
  have width : entries rs ≤ 3*(rows G).length := by
    simpa only [rs,barrierRows,entries,List.map_map,Function.comp_def,weighted] using widths G
  have dim_bound : dim G ≤ b := by dsimp [b,dim]; nlinarith
  have edge_bound : k n m * G.nE ≤ b := by dsimp [b]; nlinarith
  have row_bound : (rows G).length ≤ 4*b := by rw [row_count]; nlinarith only [dim_bound,edge_bound]
  have h₁ : 1 ≤ b := by dsimp [b]; nlinarith
  have square : b ≤ b^2 := by simpa [pow_two] using Nat.mul_le_mul_left b h₁
  have grad := Newton.rhs_ops rs q
  have count : rs.length = (rows G).length := by simp [rs, barrierRows]
  have eqn : (direction G x q).ops = (Newton.rhs rs q).ops + (solve G x (Newton.rhs rs q).value).ops := by
    simp only [direction,solve,Work.bind,(prepare_spec x (rows G)).1,rs,barrierRows]
    omega
  rw [eqn]
  change _ ≤ 81*b^2
  change _ ≤ 64*b^2 at cost
  omega

namespace Schedule

open Newton.Schedule (State Phase factor change rate rate_spec steps block target_grow scale_scale)
def advance (G : Network n m) (r : ℚ) (s : State (dim G)) : Work (State (dim G)) :=
  let q := Newton.scale r s.2
  let newton := direction G s.1 q
  ⟨(Newton.shift s.1 newton.value,q),dim G+newton.ops+dim G⟩

/-- The scalar factor is fixed over the entire phase. The charge includes
one scalar multiply and one scalar add per coordinate outside the solve. -/
def run (G : Network n m) (r : ℚ) (s : State (dim G)) : Nat → Work (State (dim G))
  | 0 => ⟨s,0⟩
  | i+1 => (run G r s i).bind (advance G r)

/-- Carry the current Newton state and its cumulative charge forward.
Each iteration applies the same step as the defining equations of `run`. -/
private def runLoop (G : Network n m) (r : ℚ) (current : Work (State (dim G))) :
    Nat → Work (State (dim G))
  | 0 => current
  | i+1 => runLoop G r (current.bind (advance G r)) i

private theorem runLoop_succ (G : Network n m) (r : ℚ) (current : Work (State (dim G))) (i : Nat) :
    runLoop G r current (i+1) = (runLoop G r current i).bind (advance G r) := by
  induction i generalizing current with
  | zero => rfl
  | succ i ih => exact ih (current.bind (advance G r))

private def runTail (G : Network n m) (r : ℚ) (s : State (dim G)) (i : Nat) :=
  runLoop G r ⟨s,0⟩ i

@[csimp] private theorem run_eq_runTail : @run = @runTail := by
  funext n m G r s i
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [run,ih]
    exact (runLoop_succ G r ⟨s,0⟩ i).symm

def Centered (G : Network n m) (s : State (dim G)) : Prop :=
  interior G s.1 ∧ energy G s.1 (direction G s.1 s.2).value ≤ 1/64

theorem run_centered (G : Network n m) (phase : Phase) (s : State (dim G)) (start : Centered G s) (i : Nat) :
    Centered G (run G (factor phase (rows G).length) s i).value := by
  induction i with
  | zero => exact start
  | succ i ih =>
    let k := (rows G).length
    let a := change phase k
    have h := rate_spec k
    have lo : -(1/8:ℚ)≤a := by cases phase <;> dsimp [a,change] <;> linarith [h.1,h.2.1]
    have hi : a≤(1/8:ℚ) := by cases phase <;> dsimp [a,change] <;> linarith [h.1,h.2.1]
    have rows : a^2*k ≤ (1/64:ℚ) := by
      have hs : a^2=(rate k)^2 := by cases phase <;> simp [a,change]
      rw [hs];linarith [h.2.2]
    exact short_step G ih.1 _ ih.2 a lo hi rows

theorem run_objective (G : Network n m) (r : ℚ) (s : State (dim G)) (i : Nat) :
    (run G r s i).value.2=Newton.scale (r^i) s.2 := by
  induction i with
  | zero =>
    change s.2=Newton.scale (r^0) s.2
    ext j hj
    simp [Newton.scale]
  | succ i ih =>
    change Newton.scale r (run G r s i).value.2=_
    rw [ih,scale_scale,pow_succ']

theorem run_ops (G : Network n m) (r : ℚ) (s : State (dim G)) (i : Nat) :
    (run G r s i).ops ≤ i*(2*dim G+81*((1+k n m)*(1+G.nV+G.nE))^2) := by
  induction i with
  | zero => simp [run]
  | succ i ih =>
    change (run G r s i).ops+(dim G+_+dim G)≤_
    have h := direction_quadratic G (run G r s i).value.1 (Newton.scale r (run G r s i).value.2)
    rw [Nat.succ_mul]
    omega


/-- Amplify any centered positive multiple of the target. The returned state
includes both the iterate and its final scaled objective. -/
def pricePhase (G : Network n m) (c x : Vec (dim G)) (t₀ : ℚ) :=
  let r := (rows G).length
  run G (factor .grow r) (x, Newton.scale t₀ c) (steps r (4*((r:ℚ)+1)/t₀))

theorem run_price (G : Network n m) (c x : Vec (dim G)) (t₀ : ℚ)
    (pos : 0 < t₀) (start : Centered G (x, Newton.scale t₀ c)) :
    let y := (pricePhase G c x t₀).value.1
    interior G y ∧ ∀ w, (∀ r ∈ rows G, 0 ≤ slack r w) → pairing y c - pairing w c < 1/2 := by
  let r := (rows G).length
  let a := factor .grow r
  let s : State (dim G) := (x, Newton.scale t₀ c)
  let i := steps r (4*((r:ℚ)+1)/t₀)
  let z := (run G a s i).value
  have h : Centered G z := run_centered G .grow s start i
  have objective_id : z.2 = Newton.scale (a^i*t₀) c :=
    (run_objective G a s i).trans (scale_scale _ _ _)
  have high : 4*((r:ℚ)+1) ≤ a^i*t₀ := (div_le_iff₀ pos).mp (target_grow r _)
  refine ⟨h.1, fun w feas => ?_⟩
  apply scaled_gap_lt_half G h.1 c w feas (a^i*t₀) (by change 3*(r:ℚ) < _; linarith)
  rw [← objective_id]
  exact h.2

/-- Exactly the indicated number of physical barrier steps, each with a
quadratic scalar-operation bound in the lifted graph size. -/
theorem pricePhase_ops (G : Network n m) (c x : Vec (dim G)) (t₀ : ℚ) :
    let r := (rows G).length
    (pricePhase G c x t₀).ops ≤
      100*(r.sqrt+1)*Nat.clog 2 ⌈4*((r:ℚ)+1)/t₀⌉₊ *
        (2*dim G + 81*((1+k n m)*(1+G.nV+G.nE))^2) := run_ops G _ _ _

end Schedule
end Multiflow.DoubleClique.OptimizedPricing.SparseNewton.Barrier

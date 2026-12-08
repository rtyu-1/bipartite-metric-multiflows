import Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialSchedule
import Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialNewton
import Multiflow.Optimization.Pricing.AlgorithmArithmeticSchedule

/-! Repeated exact rational primal-dual steps from a supplied strictly
feasible central pair. The field-operation estimate does not presuppose
a bound on the bit length of these unrounded iterates. -/
namespace Multiflow.AlgorithmArithmetic.InitialCentral
open Matrix Finset AlgorithmArithmeticCG
open AlgorithmArithmetic.InitialBox.Projection (Columns independent rank_le)
open AlgorithmArithmeticSparse.Newton.Schedule (rate rate_spec steps target_decay factor)
variable {m r : Nat}

structure Point (m : Nat) where
  x : Vec m
  s : Vec m
  μ : ℚ

def Near (z : Point m) : Prop :=
  0<z.μ ∧ (∀ i : Fin m,0<z.x[i.val] ∧ 0<z.s[i.val]) ∧
  ∑ i : Fin m,((z.x[i.val]*z.s[i.val]-z.μ)/z.μ)^2 ≤ 1/64

private theorem next_center (f : Fin m→ℚ) (μ : ℚ) (pos : 0<μ) (error : (∑ i,|f i|)≤μ/64) :
    (∑ i,(f i/μ)^2)≤1/64 := by
  have sumAbs : (∑ i,|f i/μ|)≤1/64 := by
    simp_rw [abs_div,abs_of_pos pos,div_eq_mul_inv]
    rw [←sum_mul,←div_eq_mul_inv]
    apply (div_le_iff₀ pos).mpr
    linarith
  have sqAbs := sum_sq_le_sq_sum_of_nonneg (s:=univ) (f:=fun i=>|f i/μ|) (fun i _=>abs_nonneg _)
  simp only [sq_abs] at sqAbs
  have npos : 0≤∑ i,|f i/μ| := sum_nonneg fun _ _=>abs_nonneg _
  have sq := (sq_le_sq₀ npos (by norm_num : 0≤(1/64:ℚ))).mpr sumAbs
  linarith

private def advanceAt (h : ℚ) (C : Columns (Fin m) r) (z : Point m) : Work (Point m) :=
  let move := newton C (coordinates z.x) (coordinates z.s) z.μ h
  ⟨⟨Vector.ofFn (fun i : Fin m=>z.x[i.val]+move.dx[i.val]),
    Vector.ofFn (fun i : Fin m=>z.s[i.val]+move.ds[i.val]),(1-h)*z.μ⟩,move.ops+2*m+2⟩

def advance (C : Columns (Fin m) r) (z : Point m) : Work (Point m) :=
  advanceAt (rate m) C z

theorem advance_near (C : Columns (Fin m) r) (full : independent C) (z : Point m) (near : Near z) :
    Near (advance C z).value := by
  obtain ⟨pos,coords,cent⟩ := near
  have h := rate_spec m
  have move := newton_centered C full (coordinates z.x) (coordinates z.s) z.μ (rate m) pos h.2.1
    (by simpa only [mul_comm] using h.2.2) (fun i=>(coords i).1) (fun i=>(coords i).2) cent
  have mp := mul_pos (show 0<1-rate m by linarith [h.2.1]) pos
  refine ⟨mp,?_,?_⟩
  · simpa only [advance,advanceAt,coordinates,Vector.getElem_ofFn] using move.1
  · simpa only [advance,advanceAt,coordinates,Vector.getElem_ofFn] using next_center _ _ mp move.2

theorem advance_affine (C : Columns (Fin m) r) (full : independent C) (z : Point m) (near : Near z) :
    let q := (advance C z).value
    C.transpose *ᵥ coordinates q.x = C.transpose *ᵥ coordinates z.x ∧
    ∃ v,coordinates q.s = coordinates z.s+C *ᵥ v := by
  let move := newton C (coordinates z.x) (coordinates z.s) z.μ (rate m)
  obtain ⟨zero,⟨v,dual⟩,_,_⟩ := newton_equations C full _ _ z.μ (rate m)
    (fun i=>(near.2.1 i).1) (fun i=>(near.2.1 i).2)
  have xeq : coordinates (advance C z).value.x=coordinates z.x+coordinates move.dx := by
    funext i
    change (Vector.ofFn _)[i.val]=_
    rw [Vector.getElem_ofFn];rfl
  have seq : coordinates (advance C z).value.s=coordinates z.s+coordinates move.ds := by
    funext i
    change (Vector.ofFn _)[i.val]=_
    rw [Vector.getElem_ofFn];rfl
  constructor
  · rw [xeq,mulVec_add,show C.transpose *ᵥ coordinates move.dx=0 from zero,add_zero]
  · exact ⟨v,seq.trans (congrArg (coordinates z.s+·) dual.symm)⟩

theorem advance_ops (C : Columns (Fin m) r) (full : independent C) (z : Point m) :
    (advance C z).ops≤24*(m+1)^3 := by
  have rr := rank_le full
  have bound := newton_ops C (coordinates z.x) (coordinates z.s) z.μ (rate m)
  change (newton C _ _ _ _).ops+2*m+2 ≤ _
  apply (Nat.add_le_add_right (Nat.add_le_add_right bound _) _).trans
  calc
    _ ≤ 2+6*m+5*m*m+2*m*m*m+2*m+m*(2*m*m+10*m+3)+2*m+2 := by gcongr
    _ ≤ _ := by nlinarith [Nat.zero_le (m^2),Nat.zero_le (m^3)]

def run (C : Columns (Fin m) r) (z : Point m) : Nat → Work (Point m)
  | 0 => ⟨z,0⟩
  | i+1 =>
    let previous := run C z i
    let next := advance C previous.value
    ⟨next.value,previous.ops+next.ops⟩

/-- Store the rate once and carry the current point and its charge forward.
Lean compiles `Nat.repeat` to its tail-recursive implementation. -/
private def runAt (h : ℚ) (C : Columns (Fin m) r) (z : Point m) (i : Nat) : Work (Point m) :=
  Nat.repeat (fun (previous : Work (Point m)) =>
    let next := advanceAt h C previous.value
    ⟨next.value,previous.ops+next.ops⟩) i ⟨z,0⟩

private def runFixedRate (C : Columns (Fin m) r) (z : Point m) (i : Nat) : Work (Point m) :=
  runAt (rate m) C z i

@[csimp] private theorem run_fixed_rate : @run = @runFixedRate := by
  funext m r C z i
  unfold runFixedRate
  induction i with
  | zero => rfl
  | succ i ih => simp only [run,runAt,Nat.repeat,advance,ih]

theorem run_near (C : Columns (Fin m) r) (full : independent C) (z : Point m) (near : Near z) (i : Nat) :
    Near (run C z i).value := by
  induction i with
  | zero => exact near
  | succ i ih => exact advance_near C full _ ih

theorem run_affine (C : Columns (Fin m) r) (full : independent C) (z : Point m) (near : Near z) (i : Nat) :
    let q := (run C z i).value
    C.transpose *ᵥ coordinates q.x=C.transpose *ᵥ coordinates z.x ∧
    ∃ v,coordinates q.s=coordinates z.s+C *ᵥ v := by
  induction i with
  | zero => exact ⟨rfl,0,by simp [run]⟩
  | succ i ih =>
    obtain ⟨prim,⟨v,dual⟩⟩ := ih
    obtain ⟨prim',⟨v',dual'⟩⟩ := advance_affine C full _ (run_near C full z near i)
    refine ⟨prim'.trans prim,v+v',dual'.trans ?_⟩
    rw [dual,mulVec_add,add_assoc]

theorem run_ops (C : Columns (Fin m) r) (full : independent C) (z : Point m) (i : Nat) :
    (run C z i).ops ≤ i*(24*(m+1)^3) := by
  induction i with
  | zero => simp [run]
  | succ i ih =>
    simpa only [run,Nat.succ_mul] using Nat.add_le_add ih (advance_ops C full (run C z i).value)

theorem run_parameter (C : Columns (Fin m) r) (z : Point m) (i : Nat) :
    (run C z i).value.μ=(factor .decay m)^i*z.μ := by
  induction i with
  | zero => simp [run]
  | succ i ih =>
    change (1-rate m)*(run C z i).value.μ=_
    rw [ih,pow_succ',mul_assoc]
    simp [factor,AlgorithmArithmeticSparse.Newton.Schedule.change,sub_eq_add_neg]

/-- Target the average complementarity parameter η by O(√m log(μ₀/η))
rational short steps. All primitive scalar operations in those steps are
counted by run_ops. -/
def toTolerance (C : Columns (Fin m) r) (z : Point m) (η : ℚ) : Work (Point m) :=
  run C z (steps m (z.μ/η))

/-- The executable schedule uses only rational comparison and division on
its ratio. The short-step rate and block length depend on the dimension. -/
private def toToleranceByComparison (C : Columns (Fin m) r) (z : Point m) (η : ℚ) :
    Work (Point m) :=
  let count := countBlocks (z.μ/η)
  run C z (AlgorithmArithmeticSparse.Newton.Schedule.block m * count.blocks)

@[csimp] private theorem toTolerance_by_comparison : @toTolerance = @toToleranceByComparison := by
  funext m r C z η
  simp only [toTolerance, toToleranceByComparison, steps, BlockCount.correct]

theorem parameter_le (C : Columns (Fin m) r) (z : Point m) (near : Near z) (η : ℚ) (pos : 0<η) :
    (toTolerance C z η).value.μ≤η := by
  have h := target_decay m (z.μ/η) (div_pos near.1 pos)
  rw [one_div_div] at h
  simpa only [toTolerance,run_parameter] using (le_div_iff₀ near.1).mp h

theorem gap_le (C : Columns (Fin m) r) (full : independent C) (z : Point m) (near : Near z)
    (η : ℚ) (pos : 0<η) :
    let q := (toTolerance C z η).value
    dotProduct (coordinates q.x) (coordinates q.s) ≤ (9/8)*m*η := by
  let q := (toTolerance C z η).value
  have nq : Near q := run_near C full z near _
  have p : q.μ≤η := parameter_le C z near η pos
  have one (i : Fin m) : coordinates q.x i * coordinates q.s i ≤ (9/8)*η := by
    let e := (q.x[i.val]*q.s[i.val]-q.μ)/q.μ
    have sq : e^2 ≤ 1/64 := (single_le_sum (f:=fun j : Fin m=>((q.x[j.val]*q.s[j.val]-q.μ)/q.μ)^2)
      (fun _ _=>sq_nonneg _) (mem_univ i)).trans nq.2.2
    have ub : e≤1/8 := by by_contra! hi;nlinarith [sq_nonneg (e-1/8)]
    have diff : q.x[i.val]*q.s[i.val]-q.μ≤(1/8)*q.μ := (div_le_iff₀ nq.1).mp ub
    change q.x[i.val]*q.s[i.val]≤_
    linarith
  have sum := sum_le_sum (s:=univ) fun i _=>one i
  simpa [q,dotProduct,mul_comm,mul_assoc,mul_left_comm] using sum

end Multiflow.AlgorithmArithmetic.InitialCentral

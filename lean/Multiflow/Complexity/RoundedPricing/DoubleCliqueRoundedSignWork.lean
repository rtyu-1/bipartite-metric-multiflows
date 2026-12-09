import Multiflow.Complexity.Rounding.DoubleCliqueRepairExecutionWork
import Multiflow.Complexity.Rounding.DoubleCliqueSignDriveErasure

/-! Meter the rounded auxiliary answer at the sign-repair call site. -/
namespace Multiflow.DoubleClique.RoundedSignWork
open Matrix KernelSnap SignProtection
open Multiflow.AlgorithmArithmetic InitialCentral
open AlgorithmArithmeticCG (BoundedWork coordinates)
open InitialBox (mass l1)
open private Multiflow.DoubleClique.RepairWithAuxiliary.sparseTrial from Multiflow.Optimization.FlowRecovery.DoubleCliqueRepairWithAuxiliary
variable {E d : ℕ}

def perPhase (E d nz M : ℕ) :=
  let S := RepairSchedule.width E d nz
  30000000000*S^3*(S.sqrt+1)*(RepairSchedule.logarithm E d M)^2

private def rawPhase (A : SparseNewton.Entries m r) (K δ : ℚ) :=
  let M := symDim m
  let R := r+m
  let nz := 2*A.length+3*m
  let ratio := (4/9)/PhaseOne.tolerance m K δ
  let k := RepairRounding.gridBits M ratio
  R*(2*nz+4*M*M+4*M)+(RepairComparisonGrid.width M+k+(k+RepairComparisonGrid.width M+1))+
    AlgorithmArithmeticSparse.Newton.Schedule.steps M ratio*(36*(1+M+R+nz)^2+RepairComparisonGrid.resetBudget M k)

private def phaseBound (cells : SparseNewton.Entries E d) (M Q : ℕ) :=
  if Q=RepairSchedule.precision E d M then perPhase E d cells.length M else
    rawPhase (RepairTrial.inequalities cells) 16 (RepairWithAuxiliary.tolerance E d Q)

private theorem phase_bound (cells : SparseNewton.Entries E d) (q : Vec d) (M Q : ℕ) (pos hr hf) :
    (RepairExecutionWork.auxiliaryWork cells q Q pos hr hf).ops ≤ phaseBound cells M Q := by
  unfold RepairExecutionWork.auxiliaryWork
  dsimp only
  split
  · exact Nat.zero_le _
  · by_cases eq : Q=RepairSchedule.precision E d M
    · subst Q; rw [phaseBound,if_pos rfl]; exact CachedRepairBudget.sign_phase cells q M
    · rw [phaseBound,if_neg eq]
      apply RepairComparisonGrid.phase_work

private def trialBudget (cells : SparseNewton.Entries E d) (M Q : ℕ) :=
  RepairTrial.sparseBudget E d cells.length Q + phaseBound cells M Q

/-- One trial on the same sparse rows. The charge includes the mass test,
readout and outer normalization in addition to the actual entered phase. -/
def trial (cells : SparseNewton.Entries E d) (M : ℕ) (q : Vec d) (Q : ℕ) (pos : 0<Q)
    (hr : ∀ i, |q i|≤1)
    (hf : ∃ v, (SparseNewton.matrix cells).mulVec v=0 ∧ (∀ i, |v i|≤1) ∧ ∀ i, -v i≤q i) :
    {r : RepairTrial.Trial (SparseNewton.matrix cells) q Q // r.ops ≤ trialBudget cells M Q} := by
  let aux := RepairExecutionWork.auxiliaryWork cells q Q pos hr hf
  let t := RepairWithAuxiliary.trialFrom _ q Q pos hr hf ((RepairTrial.inequalities_matrix cells) ▸ aux.value)
  let n := RepairTrial.count E d
  let p := RepairWithAuxiliary.base E q
  let pre := if mass p≤RepairWithAuxiliary.tolerance E d Q*l1 p then PhaseOne.testOps n
    else PhaseOne.setupBudget n d
  have small : pre ≤ PhaseOne.setupBudget n d := by
    unfold pre
    split
    · exact Nat.le_add_right .. 
    · exact le_rfl
  let outside := pre+8+d*6+n*(d+3)+cells.length
  have upper : outside≤RepairTrial.sparseBudget E d cells.length Q := by
    unfold outside RepairTrial.sparseBudget
    dsimp only [n] at small ⊢
    omega
  exact ⟨⟨t.point,t.box,t.sign,t.residual,outside+aux.ops⟩,Nat.add_le_add upper (phase_bound cells q M Q pos hr hf)⟩

private def integerTrial (C : ZMatrix E d) (cells : SparseNewton.Entries E d)
    (same : rational C=SparseNewton.matrix cells) (M : ℕ) (q : Vec d) (Q : ℕ) (pos : 0<Q) (hr : ∀ i, |q i|≤1)
    (hf : ∃ v, (rational C).mulVec v=0 ∧ (∀ i, |v i|≤1) ∧ ∀ i, -v i≤q i) :
    {r : RepairTrial.Trial (rational C) q Q // r.ops ≤ trialBudget cells M Q} := by
  rw [same] at hf ⊢
  exact trial cells M q Q pos hr hf

open private trial_cast_point from Multiflow.Complexity.Rounding.DoubleCliqueRepairStateBits

private theorem integer_cast_point {A B : Matrix (Fin E) (Fin d) ℚ} {q : Vec d} {Q budget : ℕ}
    (same : A=B) (eq : {r : RepairTrial.Trial A q Q // r.ops≤budget} = {r : RepairTrial.Trial B q Q // r.ops≤budget})
    (r : {r : RepairTrial.Trial B q Q // r.ops≤budget}) : (eq.mpr r).val.point=r.val.point := by cases same; rfl

private theorem integerTrial_point (C : ZMatrix E d) (cells : SparseNewton.Entries E d)
    (same : rational C=SparseNewton.matrix cells) (M : ℕ) (q : Vec d) (Q : ℕ) (pos hr hf) :
    (integerTrial C cells same M q Q pos hr hf).val.point =
      (Multiflow.DoubleClique.RepairWithAuxiliary.sparseTrial C cells same
        (RepairComparisonGrid.repairAuxiliary cells) q Q pos hr hf).point := by
  unfold integerTrial Multiflow.DoubleClique.RepairWithAuxiliary.sparseTrial
  rw [integer_cast_point same,trial_cast_point same]
  dsimp only [trial]
  rw [RepairExecutionWork.auxiliaryWork_value]

private theorem repair_ext {C : Matrix (Fin E) (Fin d) ℚ} {I a K L}
    {x y : Repair C I a K L} (h : x.point=y.point) : x=y := by
  cases x; cases y; congr

private def round (C : ZMatrix E d) (cells : SparseNewton.Entries E d)
    (same : rational C=SparseNewton.matrix cells) (M K : ℕ) (one : 1≤M)
    (small : ∀ e j, |C e j|≤M) (pos : 0<K)
    (hoff : d*((E+1).factorial*((E+1)*M^2+1)^(E+1))≤K)
    (snap : KernelSnap.factor E M≤K) (I : Finset (Fin d)) (a : Vec d) (hp : 0<error I a)
    (hf : ∃ z, (rational C).mulVec a=(rational C).mulVec z ∧ ∀ i∈I, 0≤z i) :=
  RepairRound.runWith C (trialBudget cells M) (integerTrial C cells same M)
    M K one small pos hoff snap I a hp hf

private theorem round_value (C : ZMatrix E d) (cells : SparseNewton.Entries E d)
    (same : rational C=SparseNewton.matrix cells) (M K : ℕ) (one small pos hoff snap I a hp hf) :
    (round C cells same M K one small pos hoff snap I a hp hf).val.value =
    RepairWithAuxiliary.runWith C cells same (RepairComparisonGrid.repairAuxiliary cells)
      M K one small pos hoff snap I a hp hf := by
  apply repair_ext
  unfold round RepairRound.runWith RepairWithAuxiliary.runWith
  dsimp only
  rw [integerTrial_point]

private theorem round_bound (E d : ℕ) (cells : SparseNewton.Entries E d) (M : ℕ) :
    RepairRound.budgetWith E d (RepairSchedule.scale E d (M+1)) (trialBudget cells (M+1)) ≤
      StrongFeasibility.correctionBudget E d cells.length M + perPhase E d cells.length (M+1) := by
  have base := RepairSchedule.sparse_round E d cells.length (M+1)
  change RepairRound.budgetWith E d (RepairSchedule.scale E d (M+1)) (RepairTrial.sparseBudget E d cells.length) ≤
    StrongFeasibility.correctionBudget E d cells.length M at base
  unfold RepairRound.budgetWith at base ⊢
  simp only [trialBudget,phaseBound,show RepairRound.grid d (RepairSchedule.scale E d (M+1)) =
    RepairSchedule.precision E d (M+1) from rfl,if_true] at base ⊢
  omega

open private Multiflow.DoubleClique.StrongFeasibility.timedReader from Multiflow.Algorithm.Certificates.DoubleCliqueStrongSparseFeasibility

private def allowance (E d nz M : ℕ) :=
  StrongFeasibility.correctionBudget E d nz M + perPhase E d nz (M+1)

private def driveAt (C : ZMatrix E d) (cells : SparseNewton.Entries E d)
    (same : rational C=SparseNewton.matrix cells) (M : ℕ) (small : ∀ e j, |C e j| ≤ M)
    (x : Vec d) (feasible : ∃ z, (rational C).mulVec x=(rational C).mulVec z ∧ ∀ i, 0≤z i)
    (K : ℕ) (keq : K=RepairSchedule.scale E d (M+1)) :
    {r : BoundedWork (Answer (rational C) ((rational C).mulVec x) d)
        (2*d+1+d*Work.perRound E d (StrongFeasibility.readBudget E d) (allowance E d cells.length M)) //
      r.value=RepairWithAuxiliary.solve C cells same M small x feasible (RepairComparisonGrid.repairAuxiliary cells)} := by
  let B := M+1
  let H := SignReader.height E d B
  have raw : K=StrongFeasibility.scale E d M := keq
  have bounded (e j) : |C e j|≤B := (small e j).trans (by exact_mod_cast Nat.le_succ M)
  have pos : 0<K := keq.symm ▸ RepairSchedule.scale_pos E d B
  have rebase : 1+d*H≤K := by rw [raw]; dsimp [StrongFeasibility.scale,H,B]; omega
  have hoff : d*((E+1).factorial*((E+1)*B^2+1)^(E+1))≤K := by rw [raw]; dsimp [StrongFeasibility.scale,B]; omega
  have snap : KernelSnap.factor E B≤K := by rw [raw]; dsimp [StrongFeasibility.scale,B]; omega
  let query (I : Finset (Fin d)) (a : Vec d) (aff : (rational C).mulVec a=(rational C).mulVec x)
      (hp : 0<error I a) : BoundedWork (Repair (rational C) I a K (margin d K)) (allowance E d cells.length M) := by
    let r := round C cells same B K (by dsimp [B]; omega) bounded pos hoff snap I a hp (by
      obtain ⟨z,h,nn⟩ := feasible
      exact ⟨z,aff.trans h,fun i _ => nn i⟩)
    refine ⟨r.val.value,r.val.ops,r.property.trans ?_⟩
    rw [keq]
    exact round_bound E d cells M
  let p := Work.solveWithLimits (rational C) K (fun _ => (H:ℚ)) (Nat.cast_nonneg _)
    (by change (1:ℚ)+(d:ℚ)*(H:ℚ)≤(K:ℚ); exact_mod_cast rebase)
    (fun _ => StrongFeasibility.readBudget E d) (fun _ => allowance E d cells.length M)
    (fun I => Multiflow.DoubleClique.StrongFeasibility.timedReader C I B bounded) x query
  refine ⟨p,?_⟩
  dsimp only [p]
  rw [Work.solveWithLimits_value]
  dsimp only [query,Multiflow.DoubleClique.StrongFeasibility.timedReader]
  simp only [round_value]
  subst K
  rfl

def rhsBudget (E d nz M : ℕ) :=
  StrongFeasibility.sparseRhsBudget E d nz M + d*perPhase E d nz (M+1)

/-- Start at the signed preimage of the actual right hand side. The
observed arithmetic includes the signed anchor, scale, stopping scans,
basis reads, rounded trials and exact kernel corrections. -/
def solveRhs (C : ZMatrix E d) (cells : SparseNewton.Entries E d)
    (same : rational C=SparseNewton.matrix cells) (M : ℕ) (small : ∀ e j, |C e j|≤M) (b : Vec E)
    (feasible : ∃ z, (rational C).mulVec z=b ∧ ∀ i, 0≤z i) :
    {r : BoundedWork (Answer (rational C) b d) (rhsBudget E d cells.length M) //
      r.value=RepairWithAuxiliary.solveRhs C cells same M small b feasible (RepairComparisonGrid.repairAuxiliary cells)} := by
  let input := Vector.ofFn b
  let anchor := SignReader.signedAnchor C (coordinates input)
  let x := coordinates anchor.value
  have read : coordinates input=b := funext fun i => Vector.getElem_ofFn i.isLt
  have image : ∃ z, (rational C).mulVec z=coordinates input := by
    obtain ⟨z,h,_⟩ := feasible
    exact ⟨z,h.trans read.symm⟩
  have exactX : (rational C).mulVec x=b := (SignReader.signedAnchor_spec C M small _ image).trans read
  have possible : ∃ z, (rational C).mulVec x=(rational C).mulVec z ∧ ∀ i, 0≤z i := by
    obtain ⟨z,h,nn⟩ := feasible
    exact ⟨z,exactX.trans h.symm,nn⟩
  let init := RepairSchedule.scaleWork E d (M+1)
  let out := driveAt C cells same M small x possible init.value (RepairSchedule.scaleWork_value ..)
  let a := out.val.value
  let ans : Answer (rational C) b d := ⟨a.point,a.affine.trans exactX,a.nonnegative,a.rounds,a.rounds_le⟩
  refine ⟨⟨ans,anchor.ops+(init.ops+1)+out.val.ops,?_⟩,?_⟩
  · have sc : init.ops+1≤4*E+25 := by rw [RepairSchedule.scaleWork_ops]
    have sa := SignReader.signedAnchor_work C (coordinates input)
    have so := out.val.ops_le
    change anchor.ops ≤ 40*(1+E+d)^3 at sa
    apply (Nat.add_le_add (Nat.add_le_add sa sc) so).trans_eq
    unfold rhsBudget StrongFeasibility.sparseRhsBudget StrongFeasibility.sparseBudget Work.perRound allowance
    ring
  · change ans = _
    dsimp only [ans,a]
    let lift (z : Answer (rational C) ((rational C).mulVec x) d) : Answer (rational C) b d :=
      ⟨z.point,z.affine.trans exactX,z.nonnegative,z.rounds,z.rounds_le⟩
    exact congrArg lift out.property

/-- Specialization to the sparse table built on the chosen physical price. -/
theorem physical (G : Network n m) (hn : 0<n) (f : Island.Pinned G) :
    let E := CompactTightSystem.rowCount G
    let d := CompactTightSystem.colCount G
    let cells := (SparseCoefficients.compact hn f).cells
    let s := 1+G.nV+G.nE
    rhsBudget E d cells.length 1 ≤ 3160000000000000000000*s^4*(s.sqrt+1)*(1+Nat.clog 2 s)^7 := by
  let E := CompactTightSystem.rowCount G
  let d := CompactTightSystem.colCount G
  let cells := (SparseCoefficients.compact hn f).cells
  let s := 1+G.nV+G.nE
  let l := 1+Nat.clog 2 s
  let S := RepairSchedule.width E d cells.length
  let L := RepairSchedule.logarithm E d 2
  have base := CompactRepairBudget.compact_rhs G cells.length (SparseCoefficients.compact_length hn f)
  change StrongFeasibility.sparseRhsBudget E d cells.length 1 ≤ 160000000000000000000*s^4*(s.sqrt+1)*l^6 at base
  have lg : l^6≤l^7 := Nat.pow_le_pow_right (by dsimp [l]; omega : 0<l) (by decide)
  have lift := base.trans (Nat.mul_le_mul_left _ lg)
  have ds : d≤S := by dsimp [S,RepairSchedule.width,RepairSchedule.size]; omega
  obtain ⟨w,root,log⟩ := CompactRepairBudget.shape G cells.length 2
    (SparseCoefficients.compact_length hn f) (by decide)
  have fee : d*perPhase E d cells.length 2 ≤ 3000000000000000000000*s^4*(s.sqrt+1)*l^7 := by
    apply (Nat.mul_le_mul_right _ ds).trans
    change S*(30000000000*S^3*(S.sqrt+1)*L^2) ≤ _
    rw [show S*(30000000000*S^3*(S.sqrt+1)*L^2) = 30000000000*S^4*(S.sqrt+1)*L^2 by ring]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left w 4)) root)
      (Nat.pow_le_pow_left log 2)).trans_eq (by dsimp only [s,l]; ring)
  change StrongFeasibility.sparseRhsBudget E d cells.length 1 + d*perPhase E d cells.length 2 ≤ _
  exact (Nat.add_le_add lift fee).trans_eq (by ring)

end Multiflow.DoubleClique.RoundedSignWork


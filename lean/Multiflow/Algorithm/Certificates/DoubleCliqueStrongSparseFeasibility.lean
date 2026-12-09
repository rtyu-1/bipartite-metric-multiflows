import Multiflow.Algorithm.Certificates.DoubleCliqueStrongFeasibility
import Multiflow.Optimization.FlowRecovery.DoubleCliqueSignProtectionWork
import Multiflow.Optimization.FlowRecovery.DoubleCliqueRepairSparseBudget
import Multiflow.Complexity.Rounding.DoubleCliqueRepairScaleWork

/-! A capacity-independent arithmetic bill for recovery of nonnegative
coordinates. Each actual sign-repair query uses its sparse Newton system. -/
namespace Multiflow.DoubleClique.StrongFeasibility
open Matrix KernelSnap SignProtection
open AlgorithmArithmetic.InitialCentral
open AlgorithmArithmeticCG (BoundedWork coordinates)
variable {E d : ℕ}

def readBudget (E d : ℕ) := 84*(1+E+d)^3
def correctionBudget (E d nz M : ℕ) := 15000010000*RepairSchedule.weight E d nz (M+1)
def sparseBudget (E d nz M : ℕ) := (4*E+25) +
  (2*d+1+d*SignProtection.Work.perRound E d (readBudget E d) (correctionBudget E d nz M))
def sparseRhsBudget (E d nz M : ℕ) := 40*(1+E+d)^3 + sparseBudget E d nz M

private def timedReader (C : ZMatrix E d) (I : Finset (Fin d)) (M : ℕ)
    (small : ∀ e j, |C e j| ≤ M) :
    SignProtection.Work.Reader (rational C) I (SignReader.height E d M : ℚ) (readBudget E d) :=
  ⟨SignReader.build C I M small,fun y =>
    let out := SignReader.readWork C I y
    ⟨out.value,out.ops,SignReader.readWork_le C I y⟩,fun _ => rfl⟩

private def sparseTrial (C : ZMatrix E d) (cells : SparseNewton.Entries E d)
    (eq : rational C = SparseNewton.matrix cells) (q : Fin d → ℚ) (Q : ℕ) (pos : 0<Q)
    (hr : ∀ i, |q i| ≤ 1)
    (feasible : ∃ v, (rational C).mulVec v=0 ∧ (∀ i, |v i|≤1) ∧ ∀ i, -v i≤q i) :
    {t : RepairTrial.Trial (rational C) q Q // t.ops ≤ RepairTrial.sparseBudget E d cells.length Q} := by
  rw [eq] at feasible ⊢
  exact RepairTrial.sparse cells q Q pos hr feasible

/-- All numerical work from the signed anchor, including setup, visited
stopping tests, rebase calls and sparse repair reports. The supplied sparse
table describes the integer equations and may contain repeated entries. -/
def sparse (C : ZMatrix E d) (cells : SparseNewton.Entries E d) (eq : rational C = SparseNewton.matrix cells)
    (M : ℕ) (small : ∀ e j, |C e j| ≤ M) (x : Fin d → ℚ)
    (feasible : ∃ z, (rational C).mulVec x = (rational C).mulVec z ∧ ∀ i, 0 ≤ z i) :
    BoundedWork (Answer (rational C) ((rational C).mulVec x) d) (sparseBudget E d cells.length M) := by
  let B := M+1
  let init := RepairSchedule.scaleWork E d B
  let K := init.value
  let H := SignReader.height E d B
  have keq : K = RepairSchedule.scale E d B := RepairSchedule.scaleWork_value ..
  have raw : K = scale E d M := keq
  have bounded (e j) : |C e j| ≤ B := (small e j).trans (by exact_mod_cast Nat.le_succ M)
  have positive : 0<K := keq.symm ▸ RepairSchedule.scale_pos E d B
  have rebase : 1+d*H ≤ K := by rw [raw]; dsimp [scale,H,B]; omega
  have hoff : d*((E+1).factorial*((E+1)*B^2+1)^(E+1)) ≤ K := by rw [raw]; dsimp [scale,B]; omega
  have snap : KernelSnap.factor E B ≤ K := by rw [raw]; dsimp [scale,B]; omega
  let PC := fun _ : Unit => correctionBudget E d cells.length M
  let query (I : Finset (Fin d)) (a : Fin d → ℚ) (aff : (rational C).mulVec a=(rational C).mulVec x)
      (hp : 0 < error I a) : BoundedWork (Repair (rational C) I a K (margin d K)) (PC ()) := by
    let out := RepairRound.runWith C (RepairTrial.sparseBudget E d cells.length)
      (sparseTrial C cells eq) B K (by dsimp [B]; omega) bounded positive hoff snap I a hp (by
        obtain ⟨z,same,nn⟩ := feasible
        exact ⟨z,aff.trans same,fun i _ => nn i⟩)
    refine ⟨out.val.value,out.val.ops,out.property.trans ?_⟩
    change RepairRound.budgetWith E d K (RepairTrial.sparseBudget E d cells.length) ≤ _
    rw [keq]
    exact RepairSchedule.sparse_round E d cells.length B
  let result := SignProtection.Work.solveWithLimits (rational C) K (fun _ => (SignReader.height E d B : ℚ)) (Nat.cast_nonneg H)
    (by change (1:ℚ)+(d:ℚ)*(H:ℚ) ≤ (K:ℚ); exact_mod_cast rebase) (fun _ => readBudget E d) PC (fun I => timedReader C I B bounded) x query
  exact ⟨result.value,(init.ops+1)+result.ops,Nat.add_le_add
    (by rw [RepairSchedule.scaleWork_ops] : init.ops+1 ≤ 4*E+25) result.ops_le⟩

/-- Start from the sparse equality system and its right-hand side. The
initial signed preimage and all subsequent feasibility steps are included. -/
def sparseRhs (C : ZMatrix E d) (cells : SparseNewton.Entries E d) (eq : rational C = SparseNewton.matrix cells)
    (M : ℕ) (small : ∀ e j, |C e j| ≤ M) (b : Fin E → ℚ)
    (feasible : ∃ z, (rational C).mulVec z = b ∧ ∀ i, 0 ≤ z i) :
    BoundedWork (Answer (rational C) b d) (sparseRhsBudget E d cells.length M) := by
  let input := Vector.ofFn b
  let anchor := SignReader.signedAnchor C (coordinates input)
  let x := coordinates anchor.value
  have read : coordinates input = b := funext fun i => Vector.getElem_ofFn i.isLt
  have image : ∃ z, (rational C).mulVec z = coordinates input := by
    obtain ⟨z,h,_⟩ := feasible
    exact ⟨z,h.trans read.symm⟩
  have exactX : (rational C).mulVec x = b := (SignReader.signedAnchor_spec C M small _ image).trans read
  let out := sparse C cells eq M small x (by
    obtain ⟨z,h,nn⟩ := feasible
    exact ⟨z,exactX.trans h.symm,nn⟩)
  let result := out.value
  exact ⟨⟨result.point,result.affine.trans exactX,result.nonnegative,result.rounds,result.rounds_le⟩,
    anchor.ops+out.ops,Nat.add_le_add (SignReader.signedAnchor_work ..) out.ops_le⟩

open private absorb from Multiflow.Optimization.FlowRecovery.DoubleCliqueRepairSparseBudget

/-- The total size parameter counts rows, columns and supplied nonzeros.
The logarithm involves only the coefficient height and the dimensions. -/
theorem sparseRhsBudget_le (E d nz M : ℕ) :
    let s := RepairSchedule.width E d nz
    sparseRhsBudget E d nz M ≤
      15000010500*s^4*(s.sqrt+1)*RepairSchedule.logarithm E d (M+1) := by
  let s := RepairSchedule.width E d nz
  let L := RepairSchedule.logarithm E d (M+1)
  let T := RepairSchedule.weight E d nz (M+1)
  let p := SignProtection.Work.perRound E d (readBudget E d) (correctionBudget E d nz M)
  have abs := absorb E d nz (M+1)
  have cube : s^3 ≤ T := abs.1
  have base : s ≤ T := abs.2.2.1
  have one : 1 ≤ T := abs.2.2.2.2
  have n : 1+E+d ≤ s := by dsimp [s,RepairSchedule.width,RepairSchedule.size]; omega
  have s0 : 0<s := by omega
  have nc : (1+E+d)^3 ≤ T := (Nat.pow_le_pow_left n 3).trans cube
  have ds : d ≤ s := by omega
  have es : E ≤ s := by omega
  have ed : E*d ≤ T := (Nat.mul_le_mul es ds).trans (by
    rw [←pow_two]
    exact (Nat.pow_le_pow_right s0 (by decide : 2≤3)).trans cube)
  have pc : p ≤ 15000010200*T := by
    change 84*(1+E+d)^3+2*E*d+2*d+15000010000*T+12*(d+1)+(2*d+1) ≤ _
    rw [Nat.mul_assoc 2 E d]
    omega
  have calls := Nat.mul_le_mul ds pc
  have scale : T ≤ s*T := Nat.le_mul_of_pos_left _ s0
  change 40*(1+E+d)^3 + ((4*E+25)+(2*d+1+d*p)) ≤ 15000010500*s^4*(s.sqrt+1)*L
  calc
    _ ≤ 15000010500*(s*T) := by nlinarith only [nc,calls,scale,es,ds,base,one]
    _ = _ := by change _*(s*(s^3*(s.sqrt+1)*L)) = _; ring

theorem sparseRhs_work (C : ZMatrix E d) (cells : SparseNewton.Entries E d)
    (eq : rational C = SparseNewton.matrix cells) (M : ℕ) (small : ∀ e j, |C e j| ≤ M)
    (b : Fin E → ℚ) (feasible : ∃ z, (rational C).mulVec z=b ∧ ∀ i, 0≤z i) :
    let s := RepairSchedule.width E d cells.length
    (sparseRhs C cells eq M small b feasible).ops ≤
      15000010500*s^4*(s.sqrt+1)*RepairSchedule.logarithm E d (M+1) :=
  (sparseRhs C cells eq M small b feasible).ops_le.trans (sparseRhsBudget_le ..)

end Multiflow.DoubleClique.StrongFeasibility

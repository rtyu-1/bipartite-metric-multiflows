import Multiflow.Optimization.Rounding.DoubleCliqueRepairComparisonGrid
import Multiflow.Optimization.FlowRecovery.DoubleCliqueCompactRepairBudget
import Multiflow.Optimization.SupportReduction.DoubleCliqueSparseCoefficients

/-! The sparse sign phase prepares its own projector and performs two cached
products after every Newton solve. This bounds that implementation on the
actual precision requested by sign repair, including its comparison searches. -/

namespace Multiflow.DoubleClique.CachedRepairBudget

open Multiflow.AlgorithmArithmetic InitialCentral
open Multiflow.AlgorithmArithmeticSparse.Newton.Schedule (steps)
open CompactTightSystem
variable {E d : ℕ}

/-- One scheduled phase on the sign/box/equality rows of the supplied
sparse system. The clipped query may vary between calls. -/
def signPhase (cells : SparseNewton.Entries E d) (q : Fin d → ℚ) (M : ℕ) :=
  RepairComparisonGrid.phase (RepairTrial.inequalities cells) (RepairWithAuxiliary.base E q) 16
    (RepairWithAuxiliary.tolerance E d (RepairSchedule.precision E d M))

/-- Single-phase bound including projector setup and every scalar comparison
in the signed rounding step. S counts rows, columns and stored coefficients. -/
theorem sign_phase (cells : SparseNewton.Entries E d) (q : Fin d → ℚ) (M : ℕ) :
    let S := RepairSchedule.width E d cells.length
    let L := RepairSchedule.logarithm E d M
    (signPhase cells q M).ops ≤ 30000000000*S^3*(S.sqrt+1)*L^2 := by
  let S := RepairSchedule.width E d cells.length
  let s := RepairSchedule.size E d
  let L := RepairSchedule.logarithm E d M
  let v := RepairTrial.count E d
  let m := symDim v
  let R := d+v
  let nz := 2*(3*d+2*cells.length)+3*v
  let Q := RepairSchedule.precision E d M
  let ratio := (4/9)/PhaseOne.tolerance v 16 (RepairWithAuxiliary.tolerance E d Q)
  let k := RepairRounding.gridBits m ratio
  let w := RepairComparisonGrid.width m
  have shape : 1≤S ∧ s≤S ∧ m≤9*S ∧ R≤4*S ∧ nz≤15*S := by
    dsimp [S,s,m,v,R,nz,symDim,RepairSchedule.width,RepairSchedule.size,RepairTrial.count]
    omega
  obtain ⟨sp,ss,mm,rr,zz⟩ := shape
  have lp : 1≤L := by dsimp [L,RepairSchedule.logarithm]; omega
  have sl : S≤S*L := Nat.le_mul_of_pos_right _ lp
  have sz (x : ℕ) : x.size≤x := Nat.size_le.mpr Nat.lt_two_pow_self
  have grid := RepairSchedule.schedule_log E d M
  change Nat.clog 2 ⌈ratio⌉₊ ≤ 420*s*L at grid
  have log : Nat.clog 2 ⌈ratio⌉₊ ≤ 420*(S*L) :=
    grid.trans (by rw [←Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ss))
  have wk : w ≤ 56*S := by
    have h := sz (6*m+2)
    dsimp only [w,RepairComparisonGrid.width]; omega
  have mesh : k≤900*(S*L) := by
    change 12+3*(m+1).size+2*Nat.clog 2 ⌈ratio⌉₊ ≤ _
    have h := sz (m+1); omega
  have sl1 : 1≤S*L := sp.trans sl
  have jj : 3*(k+w+1)+4 ≤ 3000*(S*L) := by omega
  have cost := RepairComparisonGrid.phase_work (RepairTrial.inequalities cells)
    (RepairWithAuxiliary.base E q) 16 (RepairWithAuxiliary.tolerance E d Q)
  simp only [RepairTrial.inequalities_length] at cost
  change (signPhase cells q M).ops ≤ R*(2*nz+4*m*m+4*m)+(w+k+(k+w+1))+
    steps m ratio*(36*(1+m+R+nz)^2+RepairComparisonGrid.resetBudget m k) at cost
  have m2 := Nat.mul_le_mul mm mm
  have grow : S ≤ S^2 := Nat.le_self_pow (by decide) _
  have growL : S^2 ≤ S^2*L := Nat.le_mul_of_pos_right _ lp
  have pre : 2*nz+4*m*m+4*m ≤ 400*S^2 := by nlinarith only [m2,mm,zz,grow]
  have start : R*(2*nz+4*m*m+4*m) ≤ 1600*S^3 :=
    (Nat.mul_le_mul rr pre).trans_eq (by ring)
  have overhead : w+k+(k+w+1) ≤ 2000*(S*L) := by omega
  have dw : 2*m*(3*(k+w+1)+4) ≤ 54000*(S^2*L) :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 mm) jj).trans_eq (by ring)
  have resets : RepairComparisonGrid.resetBudget m k ≤ 55000*(S^2*L) := by
    change 4*m*m+5*m+2*m*(3*(k+w+1)+4)≤_
    nlinarith only [dw,m2,mm,grow,growL]
  have len : 1+m+R+nz ≤ 30*S := by omega
  have per : 36*(1+m+R+nz)^2+RepairComparisonGrid.resetBudget m k ≤ 90000*(S^2*L) := by
    nlinarith only [Nat.pow_le_pow_left len 2,resets,growL]
  have iter := RepairSchedule.steps_bound E d M
  change steps m ratio ≤ 126000*s*(s.sqrt+1)*L at iter
  have iterations : steps m ratio ≤ 126000*S*(S.sqrt+1)*L := iter.trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ ss)
      (Nat.add_le_add_right (Nat.sqrt_le_sqrt ss) 1)))
  let T := S^3*(S.sqrt+1)*L^2
  have loop : steps m ratio*(36*(1+m+R+nz)^2+RepairComparisonGrid.resetBudget m k) ≤
      11340000000*T := (Nat.mul_le_mul iterations per).trans_eq (by dsimp only [T]; ring)
  have cube : S^3 ≤ T := (Nat.le_mul_of_pos_right _ (Nat.succ_pos S.sqrt)).trans
    (Nat.le_mul_of_pos_right _ (pow_pos lp 2))
  have small : S*L ≤ T := by
    apply Nat.mul_le_mul ?_ (Nat.le_self_pow (by decide : 2≠0) _)
    exact (Nat.le_self_pow (by decide : 3≠0) _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have result : (signPhase cells q M).ops ≤ 30000000000*T := by omega
  simpa only [T,mul_assoc] using result

/-- Sum over the actual queries supplied to the phase, including any repeated
query. An immediate-acceptance branch incurs no phase work. -/
theorem sign_phase_sum (cells : SparseNewton.Entries E d) (qs : List (Fin d → ℚ)) (M : ℕ)
    (calls : qs.length≤d) :
    let S := RepairSchedule.width E d cells.length
    let L := RepairSchedule.logarithm E d M
    (qs.map (fun q => (signPhase cells q M).ops)).sum ≤ 30000000000*S^4*(S.sqrt+1)*L^2 := by
  let S := RepairSchedule.width E d cells.length
  let L := RepairSchedule.logarithm E d M
  let per := 30000000000*S^3*(S.sqrt+1)*L^2
  have sum (xs : List (Fin d → ℚ)) :
      (xs.map (fun q => (signPhase cells q M).ops)).sum ≤ xs.length*per := by
    induction xs with
    | nil => simp
    | cons q xs ih =>
      change (signPhase cells q M).ops+(xs.map (fun v => (signPhase cells v M).ops)).sum ≤ (xs.length+1)*per
      rw [Nat.succ_mul xs.length per,add_comm (xs.length*per) per]
      exact Nat.add_le_add (sign_phase cells q M) ih
  have ds : d≤S := by dsimp only [S,RepairSchedule.width,RepairSchedule.size];omega
  exact (sum qs).trans ((Nat.mul_le_mul_right per (calls.trans ds)).trans_eq (by dsimp only [per];ring))

/-- For the actual minimizing label, the compact coefficient table has at
most three stored entries per column. Scale two is the precision bound used
by the signed system after its augmentation. -/
theorem physical_phase {n t : ℕ} {G : Network n t} (hn : 0<n) (f : Island.Pinned G)
    (q : Fin (colCount G) → ℚ) :
    let s := 1+G.nV+G.nE
    let l := 1+Nat.clog 2 s
    (signPhase (SparseCoefficients.compact hn f).cells q 2).ops ≤
        30000000000000000000*s^3*(s.sqrt+1)*l^6 := by
  let cells := (SparseCoefficients.compact hn f).cells
  let bound := sign_phase cells q 2
  obtain ⟨w,root,log⟩ := CompactRepairBudget.shape G cells.length 2
    (SparseCoefficients.compact_length hn f) (by decide)
  exact bound.trans ((Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left w 3)) root) (Nat.pow_le_pow_left log 2)).trans_eq (by ring))

theorem physical_phase_sum {n t : ℕ} {G : Network n t} (hn : 0<n) (f : Island.Pinned G)
    (qs : List (Fin (colCount G) → ℚ)) (calls : qs.length≤colCount G) :
    let s := 1+G.nV+G.nE
    let l := 1+Nat.clog 2 s
    (qs.map (fun q => (signPhase (SparseCoefficients.compact hn f).cells q 2).ops)).sum ≤
        3000000000000000000000*s^4*(s.sqrt+1)*l^7 := by
  let cells := (SparseCoefficients.compact hn f).cells
  let bound := sign_phase_sum cells qs 2 calls
  obtain ⟨w,root,log⟩ := CompactRepairBudget.shape G cells.length 2
    (SparseCoefficients.compact_length hn f) (by decide)
  exact bound.trans ((Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left w 4)) root) (Nat.pow_le_pow_left log 2)).trans_eq (by ring))

end Multiflow.DoubleClique.CachedRepairBudget

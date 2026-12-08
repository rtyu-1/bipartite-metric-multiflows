import Multiflow.Complexity.Rounding.DoubleCliqueRepairPhaseTrace
import Multiflow.Complexity.Rounding.DoubleCliqueRepairStateBits

/-! Returned coordinate heights for the actual compact sign-repair oracle.
The initial acceptance returns the bounded query itself. After a rounded
phase the answer is decoded from two coordinates of the final dual point
and the original, fixed query scale. -/

namespace Multiflow.DoubleClique.RepairNewtonBits

open Matrix
open Multiflow.AlgorithmArithmetic.InitialCentral
open Multiflow.AlgorithmArithmetic.InitialCentral.SparseNewton
open Multiflow.AlgorithmArithmetic.InitialBox (AuxiliaryAnswer l1)
open Multiflow.AlgorithmArithmetic.InitialBox.Projection (independent)
open Multiflow.AlgorithmArithmeticCG (Fits coordinates)
open Multiflow.AlgorithmArithmeticSparse.Newton.Schedule (block steps)
open private signAnchor_fits signBase_bits from Multiflow.Complexity.Rounding.DoubleCliqueRepairPhaseTrace
open private Multiflow.AlgorithmArithmetic.InitialCentral.PhaseOne.swapped
  Multiflow.AlgorithmArithmetic.InitialCentral.PhaseOne.swapped_near
  Multiflow.AlgorithmArithmetic.InitialCentral.PhaseOne.extended_independent
  Multiflow.AlgorithmArithmetic.InitialCentral.PhaseOne.recovered
  Multiflow.AlgorithmArithmetic.InitialCentral.PhaseOne.scale
  Multiflow.AlgorithmArithmetic.InitialCentral.PhaseOne.left
  Multiflow.AlgorithmArithmetic.InitialCentral.PhaseOne.mid
  from Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialPhaseOne
open private Multiflow.DoubleClique.RepairTrial.independent
  Multiflow.DoubleClique.RepairTrial.tol Multiflow.DoubleClique.RepairTrial.base_l1 from Multiflow.Optimization.FlowRecovery.DoubleCliqueRepairTrial
open private sumFits from Multiflow.Complexity.Pricing.DoubleCliqueCGTraceBits

variable {E d : ℕ}

def answerBits (E d nz H P k N : ℕ) :=
  let m := RepairTrial.count E d
  let len := 2*(3*d+2*nz)+3*m
  let W := phaseInputBits (symDim m) (d+m) len (max 1 H) (signAnchorBits m P) k N
  P + (5+(P+1)*m+(W+W+1))

theorem phaseEnd_fits (cells : Entries E d) (q : Fin d → ℚ) (Q H P : ℕ)
    (mat : EntryFits cells H) (box : ∀ i, |q i| ≤ 1) (bits : ∀ i, Fits P (q i)) :
    let m := RepairTrial.count E d
    let k := RepairRounding.gridBits (symDim m) (signRatio E d Q)
    let N := steps (symDim m) (signRatio E d Q)
    let B := phaseInputBits (symDim m) (d+m) (2*(3*d+2*cells.length)+3*m)
      (max 1 H) (signAnchorBits m P) k N
    PointFits (RoundedRepairPhase.phase (RepairTrial.inequalities cells)
      (RepairWithAuxiliary.base E q) 16 (RepairWithAuxiliary.tolerance E d Q)) B := by
  let A := RepairTrial.inequalities cells
  let m := RepairTrial.count E d
  let p := RepairWithAuxiliary.base E q
  let ratio := signRatio E d Q
  have li : independent (matrix A) := by
    rw [show matrix A = _ from RepairTrial.inequalities_matrix cells]
    exact Multiflow.DoubleClique.RepairTrial.independent _
  have full : independent (matrix (extendEntries A)) := by
    rw [extend_matrix]; exact Multiflow.AlgorithmArithmetic.InitialCentral.PhaseOne.extended_independent _ li
  have nz : 0 < l1 p := lt_of_lt_of_le (by norm_num) (Multiflow.DoubleClique.RepairTrial.base_l1 (E:=E) q box).1
  have result := pointAt_fits (extendEntries A) full (signAnchor E q)
    (Multiflow.AlgorithmArithmetic.InitialCentral.PhaseOne.swapped_near p 16 (by norm_num) nz)
    (RepairRounding.swapped_box p 16 (by norm_num) nz) rfl _ _
    (extended_entries (inequality_entries mat)) (signAnchor_fits E q P bits)
    ratio (steps (symDim m) ratio) le_rfl
  simpa only [A,SparseNewton.extend_length,RepairTrial.inequalities_length] using result

private theorem aux_origin {u v : ℕ} (A : Entries u v) (full : independent (matrix A))
    (p : Fin u → ℚ) (K δ : ℚ) (large : 16≤K) (pos : 0<δ) (bounded)
    (y : Fin u → ℚ) (af er) (eq :
      RoundedRepairPhase.auxiliary A full p K δ large pos bounded = .point y af er) :
    y = p ∨ y = Multiflow.AlgorithmArithmetic.InitialCentral.PhaseOne.recovered p K
      (RoundedRepairPhase.phase A p K δ) := by
  unfold RoundedRepairPhase.auxiliary at eq
  dsimp only at eq
  split at eq
  · cases eq; exact Or.inl rfl
  · rename_i nonaccepted
    have nonzero : 0 < l1 p := by
      by_contra! z
      have nn : 0 ≤ l1 p := Finset.sum_nonneg (fun i _ => abs_nonneg (p i))
      have h : Multiflow.AlgorithmArithmetic.InitialBox.mass p ≤ l1 p :=
        Finset.sum_le_sum (fun i _ => max_le (neg_le_abs _) (abs_nonneg _))
      exact nonaccepted (by nlinarith only [h, nn,z,mul_nonneg pos.le nn])
    generalize (RoundedRepairPhase.phase_spec A full p K δ large pos nonzero) = cert at eq
    rcases cert with ⟨aff, near, small, gap⟩
    dsimp only at eq
    split at eq
    · cases eq; exact Or.inr rfl
    · cases eq

/-- The two coordinates in the difference, the factor multiplying the
difference, and the decoded vector all use polynomial-size rationals. -/
theorem repairAuxiliary_y_fits (cells : Entries E d) (q : Fin d → ℚ) (Q H P : ℕ)
    (pos : 0<Q) (hr : ∀ i, |q i|≤1) (feasible)
    (mat : EntryFits cells H) (bits : ∀ i, Fits P (q i))
    (y : Fin (RepairTrial.count E d) → ℚ) (aff err)
    (eq : RoundedRepairPhase.repairAuxiliary cells q Q pos hr feasible = .point y aff err) :
    let m := RepairTrial.count E d
    let k := RepairRounding.gridBits (symDim m) (signRatio E d Q)
    let N := steps (symDim m) (signRatio E d Q)
    ∀ i, Fits (answerBits E d cells.length H P k N) (y i) := by
  let A := RepairTrial.inequalities cells
  let m := RepairTrial.count E d
  let p := RepairWithAuxiliary.base E q
  let k := RepairRounding.gridBits (symDim m) (signRatio E d Q)
  let N := steps (symDim m) (signRatio E d Q)
  let W := phaseInputBits (symDim m) (d+m) (2*(3*d+2*cells.length)+3*m) (max 1 H) (signAnchorBits m P) k N
  have full : independent (matrix A) := by
    rw [show matrix A = _ from RepairTrial.inequalities_matrix cells]
    exact Multiflow.DoubleClique.RepairTrial.independent _
  have ep : 0 < RepairWithAuxiliary.tolerance E d Q := by
    unfold RepairWithAuxiliary.tolerance Multiflow.DoubleClique.RepairTrial.tol
    positivity
  have avail : (∃ z, ∀ i, 0 ≤ (p+matrix A *ᵥ z) i) →
      ∃ z, ∀ i, 0 ≤ (p+matrix A *ᵥ z) i ∧ (p+matrix A *ᵥ z) i ≤ 2*16*l1 p := by
    intro _
    rw [show matrix A = _ from RepairTrial.inequalities_matrix cells]
    exact RepairWithAuxiliary.bounded_base _ q hr feasible
  have choice := aux_origin A full p 16 (RepairWithAuxiliary.tolerance E d Q)
    (by norm_num) ep avail y aff err eq
  have hp : ∀ i, Fits P (p i) := signBase_bits q bits
  change ∀ i, Fits (answerBits E d cells.length H P k N) (y i)
  intro i
  rcases choice with rfl|rfl
  · exact (hp i).widen (Nat.le_add_right ..)
  · have point := phaseEnd_fits cells q Q H P mat hr bits
    have mass : Fits ((P+1)*m) (l1 p) := by
      apply sumFits
      intro j
      by_cases hj : 0 ≤ p j
      · simpa only [abs_of_nonneg hj] using hp j
      · simpa only [abs_of_neg (lt_of_not_ge hj)] using (hp j).opposite
    have pair := Fits.addends (point.dual (Multiflow.AlgorithmArithmetic.InitialCentral.PhaseOne.left i))
      (point.dual (Multiflow.AlgorithmArithmetic.InitialCentral.PhaseOne.mid i)).opposite
    have factor := Fits.product (show Fits 5 (2*(16:ℚ)) by norm_num [Fits]) mass
    change Fits _ ((2*16*l1 p) * (_-_))
    rw [sub_eq_add_neg]
    exact (Fits.product factor pair).widen (Nat.le_add_left ..)


open private Multiflow.DoubleClique.RepairWithAuxiliary.sparseTrial from Multiflow.Optimization.FlowRecovery.DoubleCliqueRepairWithAuxiliary

/-- Graph-only reply bound. In the compact physical system the input
coefficients fit H=0. The physical drive adds one to their magnitude
bound of one before selecting its grid, so the actual precision uses M=2. The original capacities
and all previously accumulated repair coordinates are absent. -/
def graphTrialBits (E d nz H M : ℕ) :=
  let S := RepairSchedule.size E d
  let T := RepairSchedule.logarithm E d M
  let P := 400*S*T+1
  let m := symDim (RepairTrial.count E d)
  let k := 12+3*(m+1).size+840*S*T
  let N := 126000*S*(S.sqrt+1)*T
  answerBits E d nz H P k N + P + 4

private theorem answer_mono (E d nz H P : ℕ) {k l n t : ℕ} (kl : k ≤ l) (nt : n ≤ t) :
    answerBits E d nz H P k n ≤ answerBits E d nz H P l t := by
  dsimp only [answerBits,phaseInputBits,RepairAffineRounding.resetBits,
    RepairAffineRounding.coefficientBits,RepairAffineRounding.gramBits,Multiflow.AlgorithmArithmeticCG.TraceBits.solutionBits]
  gcongr

/-- The actual normalized repair candidate, for every protected sign query
with its certified common denominator Q, has uniform graph-polynomial
coordinate height. This includes both branches returning a feasible point. -/
theorem graph_trial_fits (C : KernelSnap.ZMatrix E d) (cells : Entries E d)
    (same : KernelSnap.rational C = matrix cells) (H : ℕ) (mat : EntryFits cells H)
    (M : ℕ) (q : Fin d → ℚ) (pos : 0 < RepairSchedule.precision E d M)
    (hr : ∀ i, |q i|≤1) (feasible)
    (qden : ∀ i, (q i).den ∣ RepairSchedule.precision E d M) (j : Fin d) :
    Fits (graphTrialBits E d cells.length H M)
      (Multiflow.DoubleClique.RepairWithAuxiliary.sparseTrial C cells same (RoundedRepairPhase.repairAuxiliary cells)
        q (RepairSchedule.precision E d M) pos hr feasible).point[j] := by
  let Q := RepairSchedule.precision E d M
  let S := RepairSchedule.size E d
  let T := RepairSchedule.logarithm E d M
  let P := 400*S*T+1
  let m := symDim (RepairTrial.count E d)
  let ratio := signRatio E d Q
  let k := RepairRounding.gridBits m ratio
  let N := steps m ratio
  let A := answerBits E d cells.length H P k N
  obtain ⟨qle, kle, nle⟩ := compact_sign_parameters E d M
  change Q.size ≤ P at qle
  change k ≤ 12+3*(m+1).size+840*S*T at kle
  change N ≤ 126000*S*(S.sqrt+1)*T at nle
  have qb (i) : Fits P (q i) := by
    have fd : (q i).den ≤ 2^Q.size := (Nat.le_of_dvd pos (qden i)).trans (Nat.lt_size_self Q).le
    have mag : |q i| ≤ (2:ℚ)^0 := by simpa only [pow_zero] using hr i
    exact (RepairStateBits.fits_of_height fd mag).widen (by omega)
  have real := RepairStateBits.sparseTrial_fits C cells same (RoundedRepairPhase.repairAuxiliary cells)
    q Q pos hr feasible A (fun hf y aff err eq =>
      repairAuxiliary_y_fits cells q Q H P pos hr hf mat qb y aff err eq) j
  apply real.widen
  change A+Q.size+4 ≤ answerBits E d cells.length H P _ _ + P+4
  exact Nat.add_le_add_right (Nat.add_le_add (answer_mono _ _ _ _ _ kle nle) qle) 4

/-- In the graph-built compact system the only free complexity parameters
are its row/column counts, stored sparsity, and the graph-determined precision. -/
theorem physical_trial_fits {n k : ℕ} {G : Network n k} (hn : 0<n) (f : Island.Pinned G)
    (q : Fin (CompactTightSystem.colCount G) → ℚ)
    (pos : 0 < RepairSchedule.precision (CompactTightSystem.rowCount G) (CompactTightSystem.colCount G) 2)
    (hr : ∀ i, |q i|≤1) (feasible)
    (qden : ∀ i, (q i).den ∣ RepairSchedule.precision (CompactTightSystem.rowCount G)
      (CompactTightSystem.colCount G) 2) (j : Fin (CompactTightSystem.colCount G)) :
    let E := CompactTightSystem.rowCount G
    let d := CompactTightSystem.colCount G
    let tab := SparseCoefficients.compact hn f
    let C := CompactTightSystem.matrix hn f
    let eq := (SparseCoefficients.compact_matrix hn f).symm
    Fits (graphTrialBits E d tab.cells.length 0 2)
      (Multiflow.DoubleClique.RepairWithAuxiliary.sparseTrial C tab.cells eq (RoundedRepairPhase.repairAuxiliary tab.cells)
        q (RepairSchedule.precision E d 2) pos hr feasible).point[j] :=
  graph_trial_fits _ _ _ 0 (compact_entries hn f) 2 q pos hr feasible qden j

end Multiflow.DoubleClique.RepairNewtonBits

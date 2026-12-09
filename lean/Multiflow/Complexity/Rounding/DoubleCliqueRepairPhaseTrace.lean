import Multiflow.Complexity.Rounding.DoubleCliqueRepairNewtonBits
import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedRepairPhase

/-! One height bound for the incoming sparse Newton data across the whole
rounded sign-repair phase. The fixed mesh bounds positions independently of
their previous encoding; the scalar parameter contributes only one factor
per step. -/

namespace Multiflow.DoubleClique.RepairNewtonBits

open Multiflow.AlgorithmArithmetic.InitialCentral
open Multiflow.AlgorithmArithmetic.InitialCentral.SparseNewton
open Multiflow.AlgorithmArithmetic.InitialBox.Projection (independent)
open Multiflow.AlgorithmArithmeticCG (Fits coordinates)
open Multiflow.AlgorithmArithmeticSparse.Newton.Schedule (rate block steps)
open RoundedRepairPhase (pointAt point_parameter point_invariants)
open private step_eq parameter_small advance_from_anchor from Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedRepairPhase
open private Multiflow.AlgorithmArithmetic.InitialCentral.PhaseOne.swapped
  Multiflow.AlgorithmArithmetic.InitialCentral.PhaseOne.swapped_near
  Multiflow.AlgorithmArithmetic.InitialCentral.PhaseOne.extended_independent
  from Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialPhaseOne

variable {m r : ℕ}

private theorem fits_power {x : ℚ} {H : ℕ} (hx : Fits H x) (j : ℕ) : Fits (j*H) (x^j) := by
  induction j with
  | zero => simp [Fits]
  | succ j ih => simpa only [pow_succ,Nat.succ_mul] using Fits.product ih hx

/-- The length N of the phase is a number of steps, whereas k is the number
of binary digits in the shared mesh. No bound from a preceding iterate enters. -/
def phaseInputBits (m r entries A B k N : ℕ) :=
  A+B+(block m).size+2+
    RepairAffineRounding.resetBits m r ((A+1)*entries) B (6*m+1).size k +
    N*((block m).size+1)

theorem pointAt_fits (A : Entries m r) (full : independent (matrix A))
    (base : Point m) (near : Near base) (anchor : RepairRounding.AnchorBox base)
    (mu : base.μ=4/9) (a b : ℕ) (hs : EntryFits A a) (hb : PointFits base b)
    (ratio : ℚ) (j : ℕ) (within : j ≤ steps m ratio) :
    let k := RepairRounding.gridBits m ratio
    PointFits (pointAt A base k j) (phaseInputBits m r A.length a b k (steps m ratio)) := by
  let k := RepairRounding.gridBits m ratio
  let N := steps m ratio
  let W := phaseInputBits m r A.length a b k N
  have h0 : b ≤ W := by dsimp only [W,phaseInputBits]; omega
  have muFit : Fits W (pointAt A base k j).μ := by
    rw [point_parameter]
    have small := Fits.addends (show Fits 0 (1:ℚ) by norm_num [Fits]) (rate_fits m).opposite
    have fac : Fits ((block m).size+1) (1-rate m) := by simpa only [sub_eq_add_neg,zero_add] using small
    have cmp := Nat.mul_le_mul_right ((block m).size+1) within
    exact (Fits.product (fits_power fac j) hb.parameter).widen
      (by change j*((block m).size+1) ≤ N*((block m).size+1) at cmp; dsimp only [W,phaseInputBits]; omega)
  cases j with
  | zero => exact ⟨fun i => (hb.primal i).widen h0,fun i => (hb.dual i).widen h0,muFit⟩
  | succ j =>
    let z := pointAt A base k j
    let y := (advance (matrix A) z).value
    obtain ⟨aff,nz⟩ := point_invariants A full base near anchor mu ratio j (by omega)
    have ny := advance_near (matrix A) full z nz
    have ay := advance_from_anchor _ full base z aff nz
    have my : y.μ = (1-rate m)^(j+1)*(4/9) := by
      change (1-rate m)*(pointAt A base k j).μ = _
      rw [point_parameter,mu,pow_succ',mul_assoc]
    have result (i : Fin m) := RepairAffineRounding.reset_bits_of_near (matrix A) full
      base y anchor ny (my ▸ parameter_small m (j+1)) ay _ b k
      (RepairAffineRounding.sparse_matrix_fits A a hs) hb.primal hb.dual i
    have inside : RepairAffineRounding.resetBits m r ((a+1)*A.length) b (6*m+1).size k ≤ W := by
      dsimp only [W,phaseInputBits]
      omega
    change PointFits (pointAt A base k (j+1)) W
    refine ⟨?_,?_,muFit⟩
    · rw [step_eq]
      exact fun i => (result i).1.widen inside
    · rw [step_eq]
      exact fun i => (result i).2.widen inside

/-- Each actual pre-rounding sparse Newton solve, uniformly in its phase
index, satisfies the same register bounds from the initial data alone. -/
theorem pointAt_advance_trace (A : Entries m r) (full : independent (matrix A))
    (base : Point m) (near : Near base) (anchor : RepairRounding.AnchorBox base)
    (mu : base.μ=4/9) (a b : ℕ) (hs : EntryFits A a) (hb : PointFits base b)
    (ratio : ℚ) (j : ℕ) (live : j < steps m ratio) :
    let k := RepairRounding.gridBits m ratio
    let W := phaseInputBits m r A.length a b k (steps m ratio)
    AdvanceTrace A (pointAt A base k j) (rate m) W := by
  let k := RepairRounding.gridBits m ratio
  let W := phaseInputBits m r A.length a b k (steps m ratio)
  have na : a ≤ W := by dsimp only [W,phaseInputBits]; omega
  have nh : (block m).size ≤ W := by dsimp only [W,phaseInputBits]; omega
  exact advance_trace A _ _ (fun x hx => (hs x hx).widen na)
    (pointAt_fits A full base near anchor mu a b hs hb ratio j live.le) ((rate_fits m).widen nh)
    full (point_invariants A full base near anchor mu ratio j live.le).2


open private Multiflow.DoubleClique.RepairTrial.b Multiflow.DoubleClique.RepairTrial.base
  Multiflow.DoubleClique.RepairTrial.ord Multiflow.DoubleClique.RepairTrial.independent
  Multiflow.DoubleClique.RepairTrial.base_l1 from Multiflow.Optimization.FlowRecovery.DoubleCliqueRepairTrial
open private clipped from Multiflow.Optimization.Rounding.DoubleCliqueRepairMesh

/-- The table constructed by the sign-repair caller stores integer numerators
with the same positive denominator Q. The inactive coordinates are exactly one. -/
def signQuery {d : ℕ} (Q : ℕ) (s : ℚ) (I : Finset (Fin d)) (a : Fin d → ℚ) :=
  fun i : Fin d => if i ∈ I then (RepairMesh.prepare Q s a).bound Q i else 1

theorem signQuery_bits {d : ℕ} (Q : ℕ) (hp : 0<Q) (s : ℚ) (I : Finset (Fin d))
    (a : Fin d → ℚ) (i : Fin d) : |signQuery Q s I a i| ≤ 1 ∧ Fits (2*Q.size) (signQuery Q s I a i) := by
  unfold signQuery
  split
  · let t := RepairMesh.prepare Q s a
    have correct := RepairMesh.prepare_spec Q hp s a i
    have box : |t.bound Q i| ≤ 1 := abs_le.mpr ⟨(clipped _).1.trans correct.1,correct.2.2⟩
    have pos : (0:ℚ)<Q := by exact_mod_cast hp
    have eq : ((t.num[i]:ℤ):ℚ) = t.bound Q i*(Q:ℚ) :=
      ((div_eq_iff pos.ne').mp (show ((t.num[i]:ℤ):ℚ)/(Q:ℚ) = t.bound Q i from rfl))
    have absN : |((t.num[i]:ℤ):ℚ)| ≤ Q := by
      rw [eq,abs_mul,abs_of_pos pos]
      simpa using mul_le_mul_of_nonneg_right box pos.le
    have bound : |t.num[i]| ≤ (Q:ℤ) := by exact_mod_cast absN
    have qsize : (Q:ℤ) ≤ 2^Q.size := by exact_mod_cast (Nat.lt_size_self Q).le
    have num : Fits Q.size ((t.num[i]:ℤ):ℚ) := by
      simpa [Fits] using And.intro (bound.trans qsize) (Nat.one_le_two_pow (n := Q.size))
    have den : Fits Q.size (Q:ℚ) := by simpa [Fits] using And.intro qsize (Nat.one_le_two_pow (n := Q.size))
    exact ⟨box,by simpa only [two_mul] using Fits.quotient num den⟩
  · exact ⟨by norm_num,(show Fits 0 (1:ℚ) by norm_num [Fits]).widen (Nat.zero_le _)⟩

private theorem signBase_bits {d E : ℕ} (q : Fin d → ℚ) {P : ℕ} (hq : ∀ j, Fits P (q j)) :
    ∀ i, Fits P (RepairWithAuxiliary.base E q i) := by
  intro i
  have one := (show Fits 0 (1:ℚ) by norm_num [Fits]).widen (Nat.zero_le P)
  have zero := (show Fits 0 (0:ℚ) by norm_num [Fits]).widen (Nat.zero_le P)
  obtain ⟨v,rfl⟩ := (Multiflow.DoubleClique.RepairTrial.ord E d).surjective i
  simp only [RepairWithAuxiliary.base,Multiflow.DoubleClique.RepairTrial.b,Equiv.symm_apply_apply]
  rcases v with j|j|j|j|j|j <;> first | exact one | exact hq j | exact zero

abbrev signCells {E d : ℕ} (A : Entries E d) := extendEntries (RepairTrial.inequalities A)
abbrev signAnchor {d : ℕ} (E : ℕ) (q : Fin d → ℚ) :=
  Multiflow.AlgorithmArithmetic.InitialCentral.PhaseOne.swapped (RepairWithAuxiliary.base E q) 16

abbrev signRatio (E d Q : ℕ) : ℚ :=
  (4/9)/PhaseOne.tolerance (RepairTrial.count E d) 16 (RepairWithAuxiliary.tolerance E d Q)

def signAnchorBits (m P : ℕ) := 4 + RepairAffineRounding.anchorBits m P 4

private theorem signAnchor_fits {d : ℕ} (E : ℕ) (q : Fin d → ℚ) (P : ℕ) (hq : ∀ j, Fits P (q j)) :
    PointFits (signAnchor E q) (signAnchorBits (RepairTrial.count E d) P) := by
  have pair := RepairAffineRounding.anchor_bits (RepairWithAuxiliary.base E q) 16 P 4
    (signBase_bits q hq) (by norm_num [Fits])
  have w : RepairAffineRounding.anchorBits (RepairTrial.count E d) P 4 ≤ signAnchorBits (RepairTrial.count E d) P :=
    Nat.le_add_left .. 
  refine ⟨fun i => (pair i).1.widen w,fun i => (pair i).2.widen w,?_⟩
  change Fits _ (4/9:ℚ)
  have four : Fits 2 (4:ℚ) := by norm_num [Fits]
  have nine : Fits 4 (9:ℚ) := by norm_num [Fits]
  exact (Fits.quotient four nine).widen (by dsimp [signAnchorBits,RepairAffineRounding.anchorBits]; omega)

/-- Concrete compact sign query. The input vector to the clipping operation
may have arbitrary magnitude and denominators. Neither enters these Newton
bounds because the actual query numerators are bounded by Q. -/
theorem compact_sign_newton_trace {n k : ℕ} {G : Network n k} (hn : 0<n) (f : Island.Pinned G)
    (Q : ℕ) (pos : 0<Q) (s : ℚ) (I : Finset (Fin (CompactTightSystem.colCount G)))
    (a : Fin (CompactTightSystem.colCount G) → ℚ) (j : ℕ)
    (live : j < steps (symDim (RepairTrial.count (CompactTightSystem.rowCount G) (CompactTightSystem.colCount G)))
      (signRatio (CompactTightSystem.rowCount G) (CompactTightSystem.colCount G) Q)) :
    let E := CompactTightSystem.rowCount G
    let d := CompactTightSystem.colCount G
    let m := RepairTrial.count E d
    let A := signCells (SparseCoefficients.compact hn f).cells
    let q := signQuery Q s I a
    let base := signAnchor E q
    let ratio := signRatio E d Q
    let k := RepairRounding.gridBits (symDim m) ratio
    let N := steps (symDim m) ratio
    let W := phaseInputBits (symDim m) (d+m) A.length 1 (signAnchorBits m (2*Q.size)) k N
    AdvanceTrace A (pointAt A base k j) (rate (symDim m)) W := by
  let E := CompactTightSystem.rowCount G
  let d := CompactTightSystem.colCount G
  let m := RepairTrial.count E d
  let cells := (SparseCoefficients.compact hn f).cells
  let A := RepairTrial.inequalities cells
  let q := signQuery Q s I a
  let p := RepairWithAuxiliary.base E q
  have box (i) := (signQuery_bits Q pos s I a i).1
  have heights (i) := (signQuery_bits Q pos s I a i).2
  have linear : independent (matrix A) := by
    rw [show matrix A = _ from RepairTrial.inequalities_matrix cells]
    exact Multiflow.DoubleClique.RepairTrial.independent _
  have full : independent (matrix (extendEntries A)) := by
    rw [extend_matrix]; exact Multiflow.AlgorithmArithmetic.InitialCentral.PhaseOne.extended_independent _ linear
  have nz : 0 < Multiflow.AlgorithmArithmetic.InitialBox.l1 p :=
    lt_of_lt_of_le (by norm_num) (Multiflow.DoubleClique.RepairTrial.base_l1 (E:=E) q box).1
  exact pointAt_advance_trace (extendEntries A) full (signAnchor E q)
    (Multiflow.AlgorithmArithmetic.InitialCentral.PhaseOne.swapped_near p 16 (by norm_num) nz)
    (RepairRounding.swapped_box p 16 (by norm_num) nz) rfl 1 _
    (compact_phase_entries hn f) (signAnchor_fits E q _ heights) (signRatio E d Q) j live

/-- For the actual precision chosen by sign repair, all three varying
parameters of the preceding register theorem are polynomial in graph size
and the logarithm of the bound on the integer matrix coefficients. -/
theorem compact_sign_parameters (E d M : ℕ) :
    let Q := RepairSchedule.precision E d M
    let m := symDim (RepairTrial.count E d)
    let S := RepairSchedule.size E d
    let T := RepairSchedule.logarithm E d M
    let u := signRatio E d Q
    Q.size ≤ 400*S*T+1 ∧ RepairRounding.gridBits m u ≤ 12+3*(m+1).size+840*S*T ∧
      steps m u ≤ 126000*S*(S.sqrt+1)*T := by
  let Q := RepairSchedule.precision E d M
  let S := RepairSchedule.size E d
  let T := RepairSchedule.logarithm E d M
  have qh := Nat.le_pow_clog (by decide : 1<2) Q
  have s := Nat.size_le_size qh
  rw [Nat.size_pow] at s
  have lg := RepairSchedule.precision_log E d M
  change Nat.clog 2 Q ≤ 400*S*T at lg
  have L := RepairSchedule.schedule_log E d M
  change Nat.clog 2 ⌈signRatio E d Q⌉₊ ≤ 420*S*T at L
  refine ⟨s.trans (by change Nat.clog 2 Q+1 ≤ 400*S*T+1; omega),?_,RepairSchedule.steps_bound E d M⟩
  change 12+3*_+2*Nat.clog 2 ⌈signRatio E d Q⌉₊ ≤ 12+3*_+840*S*T
  nlinarith only [L]

end Multiflow.DoubleClique.RepairNewtonBits

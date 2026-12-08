import Multiflow.Complexity.Rounding.DoubleCliqueSignCorrectionTrace

/-! Exact rational fields read and written when a sparse auxiliary answer
is normalized into the trial fed to the kernel correction. -/
namespace Multiflow.DoubleClique.TrialNormalization
open KernelSnap SignProtection
open Multiflow.AlgorithmArithmetic.InitialBox (AuxiliaryAnswer)
open Multiflow.AlgorithmArithmetic.InitialCentral
open Multiflow.AlgorithmArithmeticSparse.Newton.Schedule (steps)
open Multiflow.AlgorithmArithmetic.InitialCentral.SparseNewton (Entries matrix)
open Multiflow.AlgorithmArithmeticCG (Fits)
open RepairNewtonBits
open private RepairTrial.ord from Multiflow.Optimization.FlowRecovery.DoubleCliqueRepairTrial
open private RepairWithAuxiliary.sparseTrial from Multiflow.Optimization.FlowRecovery.DoubleCliqueRepairWithAuxiliary
open private RepairStateBits.trial_cast_point from Multiflow.Complexity.Rounding.DoubleCliqueRepairStateBits
open private RepairNewtonBits.answer_mono from Multiflow.Complexity.Rounding.DoubleCliqueRepairTrialPointBits
variable {E d : ℕ}

structure Row where
  twice : ℚ
  half : ℚ
  denominator : ℚ
  input : ℚ
  numerator : ℚ
  value : ℚ

def row (Q : ℕ) (x : ℚ) : Row :=
  let twice := 2*(Q:ℚ)
  let half := 1/twice
  let den := 1+half
  let num := x-1
  ⟨twice,half,den,x,num,num/den⟩

def Row.Bounded (r : Row) (W : ℕ) : Prop :=
  Fits W r.twice ∧ Fits W r.half ∧ Fits W r.denominator ∧ Fits W r.input ∧ Fits W r.numerator ∧ Fits W r.value

private theorem row_bounds {x : ℚ} {A : ℕ} (Q : ℕ) (h : Fits A x) {W : ℕ} (room : A+Q.size+4≤W) :
    (row Q x).Bounded W := by
  have one : Fits 0 (1:ℚ) := by norm_num [Fits]
  have two : Fits 1 (2:ℚ) := by norm_num [Fits]
  have qf : Fits Q.size (Q:ℚ) := by
    constructor
    · simpa using (show (Q:ℤ) ≤ 2^Q.size by exact_mod_cast (Nat.lt_size_self Q).le)
    · simpa using Nat.one_le_two_pow (n:=Q.size)
  have twice := Fits.product two qf
  have half := Fits.quotient one twice
  have den := Fits.addends one half
  have num : Fits (A+0+1) (x-1) := by simpa only [sub_eq_add_neg] using Fits.addends h one.opposite
  exact ⟨twice.widen (by omega),half.widen (by omega),den.widen (by omega),h.widen (by omega),
    num.widen (by omega),(Fits.quotient num den).widen (by omega)⟩

private theorem transport_point {m r : ℕ} {A B : Matrix (Fin m) (Fin r) ℚ}
    {p : Fin m → ℚ} {δ : ℚ} (eq : A=B) (z : AuxiliaryAnswer A p δ) (y : Fin m → ℚ)
    {aff err} (h : z=.point y aff err) :
    ∃ aff' err', (eq ▸ z : AuxiliaryAnswer B p δ)=.point y aff' err' := by
  cases eq
  exact ⟨aff,err,h⟩

/-- The recorded normalized field is the actual argument returned by the
sparse trial even when its proof of affine identity transports the matrix. -/
theorem sparse_value (C : ZMatrix E d) (cells : Entries E d) (same : rational C=matrix cells)
    (oracle : RepairWithAuxiliary.Oracle cells) (q : Vec d) (Q : ℕ) (pos : 0<Q)
    (box : ∀ i, |q i|≤1) (can : ∃ v, (rational C).mulVec v=0 ∧ (∀ i, |v i|≤1) ∧ ∀ i,-v i≤q i)
    (hf) (y : Fin (RepairTrial.count E d)→ℚ) (aff err) (eq : oracle q Q pos box hf=.point y aff err)
    (j : Fin d) : (RepairWithAuxiliary.sparseTrial C cells same oracle q Q pos box can).point[j] =
      (row Q (y (RepairTrial.ord E d (.inr (.inl j))))).value := by
  unfold RepairWithAuxiliary.sparseTrial
  rw [RepairStateBits.trial_cast_point same]
  obtain ⟨_,_,fixed⟩ := transport_point (RepairTrial.inequalities_matrix cells) _ y eq
  dsimp only
  rw [fixed]
  simp only [RepairWithAuxiliary.trialFrom,Fin.getElem_fin,Vector.getElem_ofFn,row]

set_option maxRecDepth 4096 in
theorem returned (C : ZMatrix E d) (cells : Entries E d) (same : rational C=matrix cells)
    (H : ℕ) (mat : EntryFits cells H) (M : ℕ) (q : Vec d) (pos : 0<RepairSchedule.precision E d M)
    (box : ∀ i, |q i|≤1) (can : ∃ v, (rational C).mulVec v=0 ∧ (∀ i, |v i|≤1) ∧ ∀ i,-v i≤q i)
    (qden : ∀ i,(q i).den ∣ RepairSchedule.precision E d M) :
    let Q := RepairSchedule.precision E d M
    let oracle := RepairComparisonGrid.repairAuxiliary cells
    let hf := same ▸ can
    ∃ y aff err, oracle q Q pos box hf = .point y aff err ∧ ∀ j : Fin d,
      let r := row Q (y (RepairTrial.ord E d (.inr (.inl j))))
      r.Bounded (graphTrialBits E d cells.length H M) ∧
        (RepairWithAuxiliary.sparseTrial C cells same oracle q Q pos box can).point[j] = r.value := by
  let Q := RepairSchedule.precision E d M
  let S := RepairSchedule.size E d
  let T := RepairSchedule.logarithm E d M
  let P := 400*S*T+1
  let m := symDim (RepairTrial.count E d)
  let k := RepairRounding.gridBits m (signRatio E d Q)
  let N := steps m (signRatio E d Q)
  let A := answerBits E d cells.length H P k N
  obtain ⟨qle,kle,nle⟩ := compact_sign_parameters E d M
  change Q.size≤P at qle
  change k≤12+3*(m+1).size+840*S*T at kle
  change N≤126000*S*(S.sqrt+1)*T at nle
  have room : A+Q.size+4≤graphTrialBits E d cells.length H M :=
    Nat.add_le_add_right (Nat.add_le_add (RepairNewtonBits.answer_mono _ _ _ _ _ kle nle) qle) 4
  have qb (i) : Fits P (q i) := by
    have fd := (Nat.le_of_dvd pos (qden i)).trans (Nat.lt_size_self Q).le
    have mag : |q i|≤(2:ℚ)^0 := by simpa only [pow_zero] using box i
    exact (RepairStateBits.fits_of_height fd mag).widen (by omega)
  let hf : ∃ v, (matrix cells).mulVec v=0 ∧ (∀ i, |v i|≤1) ∧ ∀ i,-v i≤q i := same ▸ can
  cases eq : RepairComparisonGrid.repairAuxiliary cells q Q pos box hf with
  | infeasible no =>
    obtain ⟨v,hv⟩ := RepairWithAuxiliary.bounded_base (matrix cells) q box hf
    rw [RepairTrial.inequalities_matrix] at no
    exact (no ⟨v,fun i => (hv i).1⟩).elim
  | point y aff err =>
    refine ⟨y,aff,err,eq,fun j => ?_⟩
    have er := eq
    rw [RepairComparisonGrid.repairAuxiliary_eq] at er
    exact ⟨row_bounds Q (repairAuxiliary_y_fits cells q Q H P pos box hf mat qb y aff err er _) room,
      sparse_value C cells same _ q Q pos box can hf y aff err eq j⟩

end Multiflow.DoubleClique.TrialNormalization

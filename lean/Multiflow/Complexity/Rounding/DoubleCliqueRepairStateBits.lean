import Multiflow.Optimization.Rounding.DoubleCliqueRepairRound
import Multiflow.Complexity.Rounding.DoubleCliqueSignReader
import Multiflow.Complexity.Pricing.DoubleCliqueLinearBitSize
import Multiflow.Optimization.Rounding.DoubleCliqueRepairAffineRounding
import Multiflow.Optimization.FlowRecovery.DoubleCliqueRepairWithAuxiliary
import Multiflow.Complexity.Pricing.DoubleCliqueProjectionRoundBits

/-! A sign repair measures the error by selecting one current coordinate.
Consequently the old point and the error have the same common denominator.
Updating a coordinate with the bounded trial direction costs one additional
denominator factor per round. -/

namespace Multiflow.DoubleClique.RepairStateBits

open Finset SignProtection
open Multiflow.AlgorithmArithmeticCG (Fits)
open private clipped from Multiflow.Optimization.Rounding.DoubleCliqueRepairMesh
variable {E d : ℕ}

/-- A single actual denominator is shared by the vector. Magnitudes are
bounded separately, so every update can reuse the same old denominator. -/
structure Bound (D A : ℕ) (a : Vec d) : Prop where
  common : ∀ i, (a i).den ∣ D
  magnitude : ∀ i, |a i| ≤ (2:ℚ)^A

private theorem times {q r : ℚ} {D U : ℕ} (a : q.den ∣ D) (b : r.den ∣ U) :
    (q*r).den ∣ D*U := (Rat.mul_den_dvd q r).trans (Nat.mul_dvd_mul a b)

private theorem plus {q r : ℚ} {D : ℕ} (a : q.den ∣ D) (b : r.den ∣ D) :
    (q+r).den ∣ D := (Rat.add_den_dvd_lcm q r).trans (Nat.lcm_dvd a b)

private theorem intTimes (K : ℕ) {q : ℚ} {D : ℕ} (a : q.den ∣ D) :
    ((K:ℚ)*q).den ∣ D := by
  simpa using (Rat.mul_den_dvd (K:ℚ) q).trans
    (Nat.mul_dvd_mul (dvd_refl (K:ℚ).den) a)

theorem error_bound {D A : ℕ} {a : Vec d} (h : Bound D A a) (I : Finset (Fin d)) :
    (error I a).den ∣ D ∧ |error I a| ≤ (2:ℚ)^A := by
  rcases eq_or_lt_of_le (peak_nn I fun i=> -a i) with eq | pos
  · change 0 = error I a at eq
    simp only [←eq,Rat.den_zero,one_dvd,abs_zero,true_and]
    positivity
  · obtain ⟨i, _, hi⟩ := peak_at pos
    change -a i = error I a at hi
    simpa [←hi] using And.intro (h.common i) (h.magnitude i)

theorem peak_bound {D A : ℕ} {f : Vec d} (h : Bound D A f) (I : Finset (Fin d)) :
    (peak I f).den ∣ D ∧ |peak I f| ≤ (2:ℚ)^A := by
  rcases eq_or_lt_of_le (peak_nn I f) with eq | pos
  · simp [←eq]
  · obtain ⟨i, _, eq⟩ := peak_at pos
    simpa only [←eq] using And.intro (h.common i) (h.magnitude i)

def update (K : ℕ) (I : Finset (Fin d)) (a u : Vec d) : Vec d :=
  fun i => a i+((K:ℚ)*error I a)*u i

/-- Includes the scale, the product with the trial coordinate, and the
stored sum. Both terms use the same common denominator D*U. -/
theorem update_operands (K Q : ℕ) (hk : K ≤ 2^Q) (I : Finset (Fin d))
    {D A U L : ℕ} {a u : Vec d} (ha : Bound D A a) (hu : Bound U L u) :
    let s := (K:ℚ)*error I a
    s.den ∣ D ∧ |s| ≤ (2:ℚ)^(A+Q) ∧
    (∀ i, (s*u i).den ∣ D*U ∧ |s*u i| ≤ (2:ℚ)^(A+Q+L)) ∧
    Bound (D*U) (A+Q+L+1) (update K I a u) := by
  let s := (K:ℚ)*error I a
  have e := error_bound ha I
  have kq : (K:ℚ) ≤ (2:ℚ)^Q := by exact_mod_cast hk
  have sd : s.den ∣ D := intTimes K e.1
  have sa : |s| ≤ (2:ℚ)^(A+Q) := by
    rw [pow_add]
    dsimp only [s]
    rw [abs_mul,Nat.abs_cast,mul_comm]
    exact mul_le_mul e.2 kq (Nat.cast_nonneg _) (by positivity)
  have prod (i) : (s*u i).den ∣ D*U ∧ |s*u i| ≤ (2:ℚ)^(A+Q+L) := by
    refine ⟨times sd (hu.common i),?_⟩
    rw [abs_mul,pow_add]
    exact mul_le_mul sa (hu.magnitude i) (abs_nonneg _) (by positivity)
  refine ⟨sd,sa,prod,⟨fun i => plus ((ha.common i).trans (dvd_mul_right D U)) (prod i).1,?_⟩⟩
  intro i
  have av : |a i| ≤ (2:ℚ)^(A+Q+L) := (ha.magnitude i).trans
    (pow_le_pow_right₀ (by norm_num) (by omega))
  change |a i+s*u i| ≤ _
  rw [pow_succ]
  linarith only [abs_add_le (a i) (s*u i),av,(prod i).2]

theorem fits_of_height {q : ℚ} {B A : ℕ} (den : q.den ≤ 2^B)
    (mag : |q| ≤ (2:ℚ)^A) : Fits (A+B) q := by
  have de : 0 < (q.den:ℚ) := by exact_mod_cast q.den_pos
  have id : |(q.num:ℚ)| = |q| * (q.den:ℚ) := by
    have eq : (q.num:ℚ)=q*(q.den:ℚ) := (div_eq_iff de.ne').mp q.num_div_den
    rw [eq,abs_mul,abs_of_pos de]
  have dq : (q.den:ℚ) ≤ (2:ℚ)^B := by exact_mod_cast den
  have num : |(q.num:ℚ)| ≤ (2:ℚ)^(A+B) := by
    rw [id,pow_add]
    exact mul_le_mul mag dq de.le (by positivity)
  exact ⟨by exact_mod_cast num,den.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

theorem Bound.fits {D A B : ℕ} {a : Vec d} (h : Bound D A a) (d0 : 0 < D)
    (den : D ≤ 2^B) (i : Fin d) : Fits (A+B) (a i) :=
  fits_of_height ((Nat.le_of_dvd d0 (h.common i)).trans den) (h.magnitude i)

/-- Number of bits needed by a prefix of updates with possibly different
trial denominators in successive rounds. -/
theorem prefix_bound (a u : ℕ → Vec d) (I : ℕ → Finset (Fin d)) (V : ℕ → ℕ)
    (K Q B L : ℕ) (hk : K ≤ 2^Q) (hV : ∀ t, 0 < V t ∧ V t ≤ 2^B)
    (hu : ∀ t, Bound (V t) L (u t)) (step : ∀ t, a (t+1) = update K (I t) (a t) (u t))
    (D A F : ℕ) (d0 : 0 < D) (den : D ≤ 2^F) (init : Bound D A (a 0)) (t : ℕ) :
    ∃ T : ℕ, 0 < T ∧ T ≤ 2^(F+t*B) ∧ Bound T (A+t*(Q+L+1)) (a t) := by
  induction t with
  | zero => simpa using (show ∃ T : ℕ, 0<T ∧ T ≤ 2^F ∧ Bound T A (a 0) from ⟨D,d0,den,init⟩)
  | succ t ih =>
    obtain ⟨T,Tpos,TB,ht⟩ := ih
    refine ⟨T*V t,Nat.mul_pos Tpos (hV t).1,?_,?_⟩
    · have calcB := Nat.mul_le_mul TB (hV t).2
      convert calcB using 1
      rw [←pow_add,Nat.succ_mul]
      ring_nf
    · rw [step]
      convert (update_operands K Q hk (I t) ht (hu t)).2.2.2 using 1
      ring

/-- A common denominator may always be chosen with at most d times
the single-coordinate bit budget, independently of the old iterate. -/
theorem common_of_fits {L : ℕ} {u : Vec d} (h : ∀ i, Fits L (u i)) :
    ∃ U : ℕ, 0 < U ∧ U ≤ 2^(d*L) ∧ Bound U L u := by
  refine ⟨∏ i, (u i).den,Finset.prod_pos (fun i _ => (u i).den_pos),?_,?_,?_⟩
  · calc
      _ ≤ ∏ _i : Fin d, 2^L := Finset.prod_le_prod' (fun i _ => (h i).2)
      _ = _ := by simp only [prod_const,card_univ,Fintype.card_fin,←pow_mul]; rw [Nat.mul_comm L d]
  · exact fun i => Finset.dvd_prod_of_mem _ (mem_univ i)
  · intro i
    have q : |(u i).num| ≤ (2:ℤ)^L := (h i).1
    rw [←(u i).num_div_den,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℚ) (u i).den)]
    apply (div_le_iff₀ (by exact_mod_cast (u i).den_pos)).mpr
    have v : |((u i).num:ℚ)| ≤ (2:ℚ)^L := by exact_mod_cast q
    exact v.trans (le_mul_of_one_le_right (by positivity) (by exact_mod_cast (u i).den_pos))


abbrev Tester (C : KernelSnap.ZMatrix E d) (charge : ℕ → ℕ) :=
  ∀ (q : Vec d) (Q : ℕ), 0<Q → (∀ i, |q i| ≤ 1) →
    (∃ v : Vec d, (KernelSnap.rational C).mulVec v = 0 ∧
      (∀ i, |v i| ≤ 1) ∧ ∀ i, -v i ≤ q i) →
    {t : RepairTrial.Trial (KernelSnap.rational C) q Q // t.ops ≤ charge Q}

set_option maxRecDepth 4096 in
/-- Extract the actual queried trial and kernel correction from the
implementation. The integer grid is the one computed by this round. -/
theorem runWith_update (C : KernelSnap.ZMatrix E d) (charge : ℕ → ℕ) (test : Tester C charge)
    (M K : ℕ) (one : 1≤M) (small : ∀ e i, |C e i| ≤ M) (positive : 0<K)
    (hoff : d*((E+1).factorial*((E+1)*M^2+1)^(E+1)) ≤ K)
    (kernel : KernelSnap.factor E M ≤ K) (I : Finset (Fin d)) (a : Vec d) (hp : 0<error I a)
    (feasible : ∃ y : Vec d, (KernelSnap.rational C).mulVec a = (KernelSnap.rational C).mulVec y ∧
      ∀ i ∈ I, 0 ≤ y i) :
    let Q := RepairRound.grid d K
    ∃ (q : Vec d) (hQ : 0<Q) (qb : ∀ i, |q i| ≤ 1) (hf : ∃ v : Vec d,
        (KernelSnap.rational C).mulVec v = 0 ∧ (∀ i, |v i| ≤ 1) ∧ ∀ i, -v i ≤ q i),
      let v := fun j : Fin d => (test q Q hQ qb hf).val.point[j]
      (∀ i, (q i).den ∣ Q) ∧
      (RepairRound.runWith C charge test M K one small positive hoff kernel I a hp feasible).val.value.point =
        update K I a (fun i => (KernelSnap.solve C v).point[i]) := by
  let Q := RepairRound.grid d K
  let S := (K:ℚ)*error I a
  let bounds := RepairMesh.prepare Q S a
  let q (i : Fin d) := (Vector.ofFn fun j : Fin d => if j∈I then bounds.bound Q j else 1)[i.val]
  have hQ : 0<Q := by dsimp [Q,RepairRound.grid]; positivity
  have qb (i : Fin d) : |q i| ≤ 1 := by
    simp only [q,Vector.getElem_ofFn]
    split
    · have spec := RepairMesh.prepare_spec Q hQ S a i
      exact abs_le.mpr ⟨(clipped _).1.trans spec.1,spec.2.2⟩
    · norm_num
  obtain ⟨y,eq,nn⟩ := feasible
  have defect (i) (hi : i∈I) : -error I a ≤ a i := by
    have h := le_peak (fun i => -a i) hi
    change -a i ≤ error I a at h
    linarith
  have hcast : (d:ℚ)*((E+1).factorial*((E+1)*M^2+1)^(E+1) : ℕ) ≤ K := by exact_mod_cast hoff
  obtain ⟨w,ker,box,act⟩ := RepairMesh.zero_feasible C M one small (·∈I) a y eq nn (error I a) K hp
    (by exact_mod_cast positive) hcast defect Q hQ
  have hf : ∃ v : Vec d, (KernelSnap.rational C).mulVec v = 0 ∧
      (∀ i, |v i|≤1) ∧ ∀ i, -v i ≤ q i := by
    refine ⟨w,ker,box,fun i => ?_⟩
    simp only [q,Vector.getElem_ofFn]; split
    · exact act _ ‹_›
    · linarith [(abs_le.mp (box i)).1]
  refine ⟨q,hQ,qb,hf,?_,?_⟩
  · intro i
    simp only [q,Vector.getElem_ofFn]
    split
    · change ((bounds.num[i]:ℤ)/(Q:ℚ)).den ∣ Q
      have repr : (((bounds.num[i]:ℤ):ℚ)/(Q:ℚ)) = Rat.divInt (bounds.num[i]) Q := by
        rw [Rat.divInt_eq_div]; norm_cast
      rw [repr]
      exact Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)
    · simp
  funext i
  unfold RepairRound.runWith
  simp only [Vector.getElem_ofFn,Fin.getElem_fin]
  rfl


open Matrix
open KernelSnap
open Multiflow.AlgorithmArithmetic.InitialBox.Projection (coefficients)
open Multiflow.AlgorithmArithmetic.InitialBox.Physical.ProjectedBasis
open Multiflow.AlgorithmArithmeticCG (coordinates)
open private expand expand_at expand_off
  from Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialProjectedBasis
open private Multiflow.DoubleClique.RepairAffineRounding.coeff_fits
  from Multiflow.Optimization.Rounding.DoubleCliqueRepairAffineRounding
open private Multiflow.AlgorithmArithmeticCG.TraceBits.sumFits from Multiflow.Complexity.Pricing.DoubleCliqueCGTraceBits

/-- Coordinate budget for the direction returned by the actual kernel
correction. The trial height L and the integer matrix width M enter once. -/
def snapBits (E d M L : ℕ) :=
  L+RepairAffineRounding.coefficientBits E d M ((M+L+1)*d)+1

set_option maxHeartbeats 700000 in
theorem snap_fits (C : ZMatrix E d) (M : ℕ) (mat : ∀ e i, |C e i| ≤ (2:ℤ)^M)
    (v : Vec d) (L : ℕ) (trial : ∀ i, Fits L (v i)) (i : Fin d) :
    Fits (snapBits E d M L) (KernelSnap.solve C v).point[i] := by
  let A := rational C
  let keep := Function.Embedding.refl (Fin E)
  let data := (selectWork A keep).value
  let B := data.directions
  let z := Vector.ofFn (A.mulVec (coordinates (Vector.ofFn v)))
  let y := coordinates z
  let x := coordinates (coefficients B y).value
  have af (e j) : Fits M (A e j) := by
    constructor
    · change |((C e j:ℚ).num)| ≤ _
      simpa using mat e j
    · change (C e j : ℚ).den ≤ 2^M
      simpa using (Nat.one_le_two_pow (n:=M))
  have bf (e j) : Fits M (B e j) := by
    change Fits M (data.directions e j)
    rw [data.entry]
    exact af _ _
  have yy : y = A.mulVec v := by
    have ve : coordinates (Vector.ofFn v) = v := funext fun j => Vector.getElem_ofFn j.isLt
    funext e
    change (Vector.ofFn (A.mulVec (coordinates (Vector.ofFn v))))[e.val] = _
    rw [Vector.getElem_ofFn,ve]
  have yf (e) : Fits ((M+L+1)*d) (y e) := by
    rw [yy]
    exact Multiflow.AlgorithmArithmeticCG.TraceBits.sumFits _ _ (fun j => Fits.product (af e j) (trial j))
  have rank : data.rank ≤ d := (data.rank_le A keep).trans (min_le_right ..)
  have coef : RepairAffineRounding.coefficientBits E data.rank M ((M+L+1)*d) ≤
      RepairAffineRounding.coefficientBits E d M ((M+L+1)*d) := by
    unfold RepairAffineRounding.coefficientBits RepairAffineRounding.gramBits
      Multiflow.AlgorithmArithmeticCG.TraceBits.solutionBits
    gcongr
    exact Nat.size_le_size rank
  have xf (j) : Fits (RepairAffineRounding.coefficientBits E d M ((M+L+1)*d)) (x j) :=
    (Multiflow.DoubleClique.RepairAffineRounding.coeff_fits B data.independent y M _ bf yf j).widen coef
  have selected : Fits (RepairAffineRounding.coefficientBits E d M ((M+L+1)*d))
      (expand data.selected x i) := by
    by_cases mem : ∃ j, data.selected j = i
    · obtain ⟨j,rfl⟩ := mem
      rw [expand_at]
      exact xf j
    · rw [expand_off _ _ i (by simpa only [not_exists] using mem)]
      exact (show Fits 0 0 by norm_num [Fits]).widen (Nat.zero_le _)
  simp only [KernelSnap.solve,Fin.getElem_fin,Vector.getElem_ofFn]
  have vx : coordinates (Vector.ofFn v) = v := funext fun j => Vector.getElem_ofFn j.isLt
  have zy (f : Fin E → ℚ) : coordinates (Vector.ofFn f) = f :=
    funext fun j => Vector.getElem_ofFn j.isLt
  dsimp only [A,keep,data,B,z,y,x] at selected
  rw [sub_eq_add_neg]
  apply Fits.addends (trial i)
  apply Fits.opposite
  simpa only [vx,zy] using selected

theorem runWith_growth (C : KernelSnap.ZMatrix E d) (charge : ℕ → ℕ) (test : Tester C charge)
    (M K : ℕ) (one : 1≤M) (small : ∀ e i, |C e i| ≤ M) (positive : 0<K)
    (hoff : d*((E+1).factorial*((E+1)*M^2+1)^(E+1)) ≤ K)
    (kernel : KernelSnap.factor E M ≤ K) (I : Finset (Fin d)) (a : Vec d) (hp : 0<error I a)
    (feasible : ∃ y : Vec d, (KernelSnap.rational C).mulVec a = (KernelSnap.rational C).mulVec y ∧
      ∀ i ∈ I, 0 ≤ y i) (D A L : ℕ) (ha : Bound D A a)
    (testBits : ∀ q hQ qb hf, (∀ i, (q i).den ∣ RepairRound.grid d K) →
      ∀ j : Fin d, Fits L (test q (RepairRound.grid d K) hQ qb hf).val.point[j]) :
    let Z := snapBits E d M.size L
    ∃ T : ℕ, 0<T ∧ T ≤ 2^(d*Z) ∧ Bound (D*T) (A+K.size+Z+1)
      (RepairRound.runWith C charge test M K one small positive hoff kernel I a hp feasible).val.value.point := by
  obtain ⟨q,hQ,qb,hf,qden,eq⟩ := runWith_update C charge test M K one small positive hoff kernel I a hp feasible
  let v (j : Fin d) := (test q _ hQ qb hf).val.point[j]
  have mat (e i) : |C e i| ≤ (2:ℤ)^M.size := (small e i).trans (by exact_mod_cast (Nat.lt_size_self M).le)
  obtain ⟨T,tp,tb,u⟩ := common_of_fits (snap_fits C M.size mat v L (testBits q hQ qb hf qden))
  refine ⟨T,tp,tb,?_⟩
  rw [eq]
  exact (update_operands K K.size (Nat.lt_size_self K).le I ha u).2.2.2



open Multiflow.AlgorithmArithmetic.InitialCentral.SparseNewton (matrix)
open private Multiflow.DoubleClique.RepairWithAuxiliary.sparseTrial from Multiflow.Optimization.FlowRecovery.DoubleCliqueRepairWithAuxiliary

private def packTester (C : ZMatrix E d) (cells : Multiflow.AlgorithmArithmetic.InitialCentral.SparseNewton.Entries E d)
    (same : rational C = matrix cells) (oracle : RepairWithAuxiliary.Oracle cells) : Tester C (fun _ => 0) :=
  fun q Q hQ qb hf =>
    let a := Multiflow.DoubleClique.RepairWithAuxiliary.sparseTrial C cells same oracle q Q hQ qb hf
    ⟨⟨a.point,a.box,a.sign,a.residual,0⟩,le_refl _⟩

set_option maxRecDepth 4096 in
/-- The semantic repair implementation uses the same integer-grid query,
returned trial and exact kernel correction as the counted round. -/
theorem auxiliary_growth (C : ZMatrix E d) (cells : Multiflow.AlgorithmArithmetic.InitialCentral.SparseNewton.Entries E d)
    (same : rational C = matrix cells) (oracle : RepairWithAuxiliary.Oracle cells) (M K : ℕ)
    (one : 1≤M) (small : ∀ e i, |C e i| ≤ M) (positive : 0<K)
    (hoff : d*((E+1).factorial*((E+1)*M^2+1)^(E+1)) ≤ K)
    (kernel : KernelSnap.factor E M ≤ K) (I : Finset (Fin d)) (a : Vec d) (hp : 0<error I a)
    (feasible : ∃ y : Vec d, (rational C).mulVec a = (rational C).mulVec y ∧
      ∀ i ∈ I, 0 ≤ y i) (D A L : ℕ) (ha : Bound D A a)
    (testBits : ∀ q hQ qb hf, (∀ i, (q i).den ∣ RepairRound.grid d K) →
      ∀ j : Fin d, Fits L (Multiflow.DoubleClique.RepairWithAuxiliary.sparseTrial
        C cells same oracle q (RepairRound.grid d K) hQ qb hf).point[j]) :
    let Z := snapBits E d M.size L
    ∃ T : ℕ, 0<T ∧ T ≤ 2^(d*Z) ∧ Bound (D*T) (A+K.size+Z+1)
      (RepairWithAuxiliary.runWith C cells same oracle M K one small positive hoff kernel I a hp feasible).point := by
  exact runWith_growth C (fun _ => 0) (packTester C cells same oracle) M K one small positive hoff kernel
    I a hp feasible D A L ha testBits


open Multiflow.AlgorithmArithmetic.InitialBox (AuxiliaryAnswer)
open private Multiflow.DoubleClique.RepairTrial.A Multiflow.DoubleClique.RepairTrial.ord
  from Multiflow.Optimization.FlowRecovery.DoubleCliqueRepairTrial

/-- Normalizing a returned Phase I point uses an identity-block readout,
subtraction of one and division by 1+1/(2Q). These encoded lengths depend
only on the Phase I output and the grid width. -/
theorem trialFrom_fits (C : Matrix (Fin E) (Fin d) ℚ) (q : Vec d) (Q : ℕ) (pos : 0<Q)
    (hr : ∀ i, |q i|≤1)
    (feasible : ∃ v, C.mulVec v=0 ∧ (∀ i, |v i|≤1) ∧ ∀ i, -v i≤q i)
    (answer : AuxiliaryAnswer (Multiflow.DoubleClique.RepairTrial.A C)
      (RepairWithAuxiliary.base E q) (RepairWithAuxiliary.tolerance E d Q))
    (A : ℕ) (h : ∀ y aff err, answer = .point y aff err → ∀ i, Fits A (y i)) (j : Fin d) :
    Fits (A+Q.size+4) (RepairWithAuxiliary.trialFrom C q Q pos hr feasible answer).point[j] := by
  have one : Fits 0 (1:ℚ) := by norm_num [Fits]
  have two : Fits 1 (2:ℚ) := by norm_num [Fits]
  have qf : Fits Q.size (Q:ℚ) := by
    constructor
    · simpa using (show (Q:ℤ) ≤ 2^Q.size by exact_mod_cast (Nat.lt_size_self Q).le)
    · simpa using (Nat.one_le_two_pow (n:=Q.size))
  have denominator := Fits.addends one (Fits.quotient one (Fits.product two qf))
  cases answer with
  | infeasible no =>
    obtain ⟨v,hv⟩ := RepairWithAuxiliary.bounded_base C q hr feasible
    exact (no ⟨v,fun i => (hv i).1⟩).elim
  | point y aff err =>
    let i := Multiflow.DoubleClique.RepairTrial.ord E d (.inr (.inl j))
    have numerator : Fits (A+0+1) (y i-1) := by
      simpa only [sub_eq_add_neg] using Fits.addends (h y aff err rfl i) one.opposite
    have ht := Fits.quotient numerator denominator
    simp only [RepairWithAuxiliary.trialFrom,Fin.getElem_fin,Vector.getElem_ofFn]
    apply ht.widen
    omega


private def OutputFits {m r : ℕ} {C : Matrix (Fin m) (Fin r) ℚ}
    {p : Fin m → ℚ} {δ : ℚ} (B : ℕ) : AuxiliaryAnswer C p δ → Prop
  | .point y .. => ∀ i, Fits B (y i)
  | .infeasible .. => True

private theorem transport_outputFits {m r : ℕ} {A B : Matrix (Fin m) (Fin r) ℚ}
    {p : Fin m → ℚ} {δ : ℚ} (eq : A=B) (z : AuxiliaryAnswer A p δ) (H : ℕ) :
    OutputFits H (eq ▸ z : AuxiliaryAnswer B p δ) = OutputFits H z := by
  cases eq
  rfl

private theorem trial_cast_point {C X : Matrix (Fin E) (Fin d) ℚ} {q : Vec d} {Q : ℕ}
    (same : C=X) (eq : RepairWithAuxiliary.TrialPoint C q Q = RepairWithAuxiliary.TrialPoint X q Q)
    (out : RepairWithAuxiliary.TrialPoint X q Q) : (eq.mpr out).point=out.point := by
  cases same
  rfl

theorem sparseTrial_fits (C : ZMatrix E d) (cells : Multiflow.AlgorithmArithmetic.InitialCentral.SparseNewton.Entries E d)
    (same : rational C = matrix cells) (oracle : RepairWithAuxiliary.Oracle cells)
    (q : Vec d) (Q : ℕ) (pos : 0<Q) (hr : ∀ i, |q i|≤1)
    (feasible : ∃ v, (rational C).mulVec v=0 ∧ (∀ i, |v i|≤1) ∧ ∀ i, -v i≤q i)
    (A : ℕ) (h : ∀ hf y aff err, oracle q Q pos hr hf = .point y aff err → ∀ i, Fits A (y i))
    (j : Fin d) : Fits (A+Q.size+4)
      (Multiflow.DoubleClique.RepairWithAuxiliary.sparseTrial C cells same oracle q Q pos hr feasible).point[j] := by
  have raw (hf) : OutputFits A (oracle q Q pos hr hf) := by
    cases eq : oracle q Q pos hr hf with
    | infeasible _ => trivial
    | point y aff err => exact h hf y aff err eq
  unfold Multiflow.DoubleClique.RepairWithAuxiliary.sparseTrial
  rw [trial_cast_point same]
  let hf : ∃ v, (matrix cells).mulVec v=0 ∧ (∀ i, |v i|≤1) ∧ ∀ i, -v i≤q i := same ▸ feasible
  apply trialFrom_fits _ _ _ _ _ _ _ A
  intro y aff err eq
  have out := (transport_outputFits (RepairTrial.inequalities_matrix cells)
    (oracle q Q pos hr hf) A).symm ▸ raw hf
  rw [eq] at out
  exact out


open private Multiflow.DoubleClique.RepairMesh.clip Multiflow.DoubleClique.RepairMesh.cell from Multiflow.Optimization.Rounding.DoubleCliqueRepairMesh
open private logCost logCost_value from Multiflow.Optimization.Pricing.DoubleCliqueSparseSetup

private theorem clip_fit {A : ℕ} {x : ℚ} (hx : Fits A x) : Fits A (Multiflow.DoubleClique.RepairMesh.clip x) := by
  have o := (show Fits 0 (1:ℚ) by norm_num [Fits]).widen (Nat.zero_le A)
  unfold Multiflow.DoubleClique.RepairMesh.clip
  rcases le_total 1 x with hi|mid
  · rw [min_eq_left hi,max_eq_right (by norm_num : (-1:ℚ)≤1)]
    exact o
  · rw [min_eq_right mid]
    rcases le_total (-1) x with lo|no
    · rw [max_eq_right lo]
      exact hx
    · rw [max_eq_left no]
      exact o.opposite

/-- For the outward query construction this is the height of the argument
to the descending power-of-two table. It includes the scale and quotient. -/
def meshArgumentBits (A B K Q : ℕ) :=
  Q.size + (0 + ((A+B) + (K.size+(A+B))) + 1)

theorem prepare_trace (Q K : ℕ) (I : Finset (Fin d)) (a : Vec d) (A B D : ℕ)
    (h : Bound D A a) (d0 : 0<D) (den : D ≤ 2^B) (i : Fin d) :
    let s := (K:ℚ)*error I a
    let x := a i/s
    let y := Multiflow.DoubleClique.RepairMesh.clip x
    let t := (Q:ℚ)*(1-y)
    let k := Nat.clog 2 (2*Q+1)
    let w := meshArgumentBits A B K Q
    Fits (K.size+(A+B)) s ∧ Fits ((A+B)+(K.size+(A+B))) x ∧
    Fits ((A+B)+(K.size+(A+B))) y ∧ Fits w t ∧
    (∀ z ∈ (RawProjectionBits.descentTrace k t).2, Fits (w+(k+1)*k+k) z) ∧
    (RepairMesh.prepare Q s a).bound Q i =
      ((Q:ℚ)-((RawProjectionBits.descentTrace k t).1.1:ℚ))/Q := by
  have natFits (k : ℕ) : Fits k.size (k:ℚ) := by
    constructor
    · simpa using (show (k:ℤ) ≤ 2^k.size by exact_mod_cast (Nat.lt_size_self k).le)
    · simpa using (Nat.one_le_two_pow (n:=k.size))
  let s := (K:ℚ)*error I a
  let x := a i/s
  let y := Multiflow.DoubleClique.RepairMesh.clip x
  let t := (Q:ℚ)*(1-y)
  let k := Nat.clog 2 (2*Q+1)
  let w := meshArgumentBits A B K Q
  have e := error_bound h I
  have sf : Fits (K.size+(A+B)) s :=
    Fits.product (natFits K) (fits_of_height ((Nat.le_of_dvd d0 e.1).trans den) e.2)
  have xf : Fits ((A+B)+(K.size+(A+B))) x := Fits.quotient (h.fits d0 den i) sf
  have yf := clip_fit xf
  have arg : Fits w t := by
    apply Fits.product (natFits Q)
    simpa only [sub_eq_add_neg] using
      Fits.addends (show Fits 0 (1:ℚ) by norm_num [Fits]) (Fits.opposite yf)
  have trace := RawProjectionBits.descentTrace_spec k w t arg
  refine ⟨sf,xf,yf,arg,trace.2,?_⟩
  change (RepairMesh.prepare Q s a).bound Q i = ((Q:ℚ)-((RawProjectionBits.descentTrace k t).1.1:ℚ))/Q
  rw [trace.1]
  simp only [RepairMesh.Table.bound,RepairMesh.prepare,Multiflow.DoubleClique.RepairMesh.cell,
    Fin.getElem_fin,Vector.getElem_ofFn,Int.cast_sub,Int.cast_natCast,logCost_value]
  rfl


open private maximum Maximum.value Maximum.index Maximum.attained from Multiflow.Optimization.FlowRecovery.DoubleCliqueSignProtection

/-- Every partial maximum in a scan retains one candidate coordinate or
the initial zero. This includes all lists visited by the recursive worker. -/
theorem partial_peak (f : Vec d) (D A : ℕ) (h : Bound D A f) (xs : List (Fin d)) :
    (Maximum.value (maximum f xs)).den ∣ D ∧ |Maximum.value (maximum f xs)| ≤ (2:ℚ)^A := by
  let w := maximum f xs
  change (Maximum.value w).den ∣ D ∧ |Maximum.value w| ≤ (2:ℚ)^A
  have hit := Maximum.attained w
  cases pick : Maximum.index w with
  | none =>
    rw [pick] at hit
    change Maximum.value w=0 at hit
    rw [hit]; simp
  | some j =>
    rw [pick] at hit
    change j∈xs ∧ f j=Maximum.value w at hit
    rw [←hit.2]
    exact ⟨h.common j,h.magnitude j⟩

/-- The rounded error, its maximum-absolute-coordinate counterpart, and
the multiplication used by the initial wide/narrow branch test. -/
theorem selection_fits (I : Finset (Fin d)) (a : Vec d) (K D A B : ℕ) (h : Bound D A a)
    (d0 : 0<D) (den : D ≤ 2^B) :
    Fits (A+B) (error I a) ∧ Fits (A+B) (magnitude I a) ∧
      Fits (2+K.size+(A+B)) (4*(K:ℚ)*error I a) := by
  have e := error_bound h I
  have ea := fits_of_height ((Nat.le_of_dvd d0 e.1).trans den) e.2
  have absolute : Bound D A (fun i => |a i|) := by
    constructor
    · intro i
      rcases le_total 0 (a i) with pos | neg
      · simpa [abs_of_nonneg pos] using h.common i
      · simpa [abs_of_nonpos neg] using h.common i
    · intro i; simpa using h.magnitude i
  have m := peak_bound absolute I
  have kf : Fits K.size (K:ℚ) := by
    constructor
    · simpa using (show (K:ℤ) ≤ 2^K.size by exact_mod_cast (Nat.lt_size_self K).le)
    · simpa using (Nat.one_le_two_pow (n:=K.size))
  exact ⟨ea,fits_of_height ((Nat.le_of_dvd d0 m.1).trans den) m.2,
    Fits.product (Fits.product (show Fits 2 (4:ℚ) by norm_num [Fits]) kf) ea⟩

end Multiflow.DoubleClique.RepairStateBits

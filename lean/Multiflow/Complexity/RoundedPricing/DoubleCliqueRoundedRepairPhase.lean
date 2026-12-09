import Multiflow.Optimization.Rounding.DoubleCliqueRepairAffineRounding
import Multiflow.Optimization.FlowRecovery.DoubleCliqueRepairWithAuxiliary
import Multiflow.Optimization.Rounding.DoubleCliqueRepairCentralRounding

/-! A rounded short-step loop for the compact sign-repair problem. The two
affine projections always use the same starting point. A single dyadic mesh
works for every step up to the prescribed stopping time. -/

namespace Multiflow.DoubleClique.RoundedRepairPhase

open Matrix Finset
open Multiflow.AlgorithmArithmeticCG (coordinates)
open Multiflow.AlgorithmArithmetic
open InitialCentral
open InitialBox (l1 mass AuxiliaryAnswer)
open InitialBox.Projection (Columns independent)
open Multiflow.AlgorithmArithmeticSparse.Newton.Schedule (rate rate_spec steps factor)
open RepairAffineRounding (Affine reset error)
open private advanceSparse advance_value from Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialSparsePhaseOne
open private extended extended_independent swapped swapped_near recovered recovered_affine
  mass_le_middle benchmark middle_le_gap from Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialPhaseOne

variable {m r : ℕ}

/-- Every step runs the sparse Newton solve before projecting the two rounded
displacements from the original anchor. -/
def pointAt (A : SparseNewton.Entries m r) (base : Point m) (bits : ℕ) : ℕ → Point m
  | 0 => base
  | j+1 => reset (SparseNewton.matrix A) base
      (advanceSparse A (rate m) (pointAt A base bits j)).value bits

private theorem step_eq (A : SparseNewton.Entries m r) (base : Point m) (bits j : ℕ) :
    pointAt A base bits (j+1) = reset (SparseNewton.matrix A) base
      (advance (SparseNewton.matrix A) (pointAt A base bits j)).value bits := by
  change reset _ base (advanceSparse A (rate m) (pointAt A base bits j)).value bits = _
  rw [advance_value]
  rfl

theorem point_parameter (A : SparseNewton.Entries m r) (base : Point m) (bits j : ℕ) :
    (pointAt A base bits j).μ = (1-rate m)^j*base.μ := by
  induction j with
  | zero => simp [pointAt]
  | succ j ih =>
    change (1-rate m)*(pointAt A base bits j).μ=_
    rw [ih,pow_succ',mul_assoc]

private theorem advance_from_anchor (C : Columns (Fin m) r) (full : independent C)
    (base z : Point m) (aff : Affine C base z) (near : Near z) :
    Affine C base (advance C z).value := by
  obtain ⟨x,⟨v,hv⟩⟩ := advance_affine C full z near
  obtain ⟨w,hw⟩ := aff.dual
  refine ⟨x.trans aff.primal,w+v,?_⟩
  rw [hv,hw,Matrix.mulVec_add,add_assoc]

private theorem parameter_small (m j : ℕ) : (1-rate m)^j*(4/9) ≤ 1 := by
  have h := rate_spec m
  have high : (1-rate m)^j ≤ 1 := pow_le_one₀ (by linarith [h.2.1]) (by linarith [h.1])
  linarith

/-- Both affine equations and the central neighbourhood hold after every
prefix of the rounded sparse phase, with one fixed mesh and one fixed anchor. -/
theorem point_invariants (A : SparseNewton.Entries m r) (full : independent (SparseNewton.matrix A))
    (base : Point m) (near : Near base) (anchor : RepairRounding.AnchorBox base) (mu : base.μ=4/9)
    (ratio : ℚ) (j : ℕ) (jle : j≤steps m ratio) :
    let z := pointAt A base (RepairRounding.gridBits m ratio) j
    Affine (SparseNewton.matrix A) base z ∧ Near z := by
  induction j with
  | zero =>
    exact ⟨⟨rfl,0,by simp [pointAt]⟩,near⟩
  | succ j ih =>
    let C := SparseNewton.matrix A
    let k := RepairRounding.gridBits m ratio
    let z := pointAt A base k j
    let q := (advance C z).value
    obtain ⟨aff,central⟩ := ih (by omega)
    have aq : Affine C base q := advance_from_anchor C full base z aff central
    have nq := advance_near C full z central
    have param : q.μ = (1-rate m)^(j+1)*(4/9) := by
      change (1-rate m)*(pointAt A base k j).μ=_
      rw [point_parameter,mu,pow_succ',mul_assoc]
    have size := RepairRounding.affine_coordinate_bound C base q anchor nq
      (param ▸ parameter_small m (j+1)) aq.primal aq.dual
    have d0 : 0 ≤ error m k := by unfold error; positivity
    obtain ⟨d1,room⟩ := RepairRounding.gridBits_spec m ratio (j+1) jle
    have err : error m k = (m:ℚ)/(2:ℚ)^k := by simp [error,BitRounding.scale,div_eq_mul_inv]
    rw [←err] at d1 room
    have bound : 64*((m:ℚ)+1)*(2*(6*(m:ℚ))+1)*error m k ≤ q.μ := by
      rw [param]
      simpa only [factor,AlgorithmArithmeticSparse.Newton.Schedule.change,sub_eq_add_neg,
        show (2:ℚ)*(6*m)=12*m by ring] using room
    have stepNear := RepairRounding.advance_reset_near C full z (reset C base q k) central
      (6*(m:ℚ)) (error m k) (by positivity) d0 d1 rfl size
      (RepairAffineRounding.reset_error C full base q aq k) bound
    rw [step_eq]
    exact ⟨RepairAffineRounding.reset_affine C full base q k,stepNear⟩

private theorem point_gap (z : Point m) (near : Near z) (η : ℚ) (stop : z.μ≤η) :
    dotProduct (coordinates z.x) (coordinates z.s) ≤ (9/8)*m*η := by
  have one (i : Fin m) : coordinates z.x i * coordinates z.s i ≤ (9/8)*η := by
    let e := (z.x[i.val]*z.s[i.val]-z.μ)/z.μ
    have sq : e^2 ≤ 1/64 := (single_le_sum (f:=fun j : Fin m=>((z.x[j.val]*z.s[j.val]-z.μ)/z.μ)^2)
      (fun _ _=>sq_nonneg _) (mem_univ i)).trans near.2.2
    have ub : e≤1/8 := by by_contra! hi; nlinarith [sq_nonneg (e-1/8)]
    have diff := (div_le_iff₀ near.1).mp ub
    change z.x[i.val]*z.s[i.val]≤_
    linarith
  simpa [dotProduct,mul_comm,mul_assoc,mul_left_comm] using sum_le_sum (s:=univ) fun i _=>one i

/-- Keep the release's sparse coefficient list, symmetric extension, starting
point and stopping time. The Newton solve in each iteration is the release's
sparse solver. -/
def phase (A : SparseNewton.Entries m r) (p : Fin m → ℚ) (K δ : ℚ) : Point (symDim m) :=
  let base := swapped p K
  let L := steps (symDim m) (base.μ/PhaseOne.tolerance m K δ)
  pointAt (SparseNewton.extendEntries A) base
    (RepairRounding.gridBits (symDim m) (base.μ/PhaseOne.tolerance m K δ)) L

theorem phase_spec (A : SparseNewton.Entries m r) (full : independent (SparseNewton.matrix A))
    (p : Fin m → ℚ) (K δ : ℚ) (large : 16≤K) (tol : 0<δ) (nonzero : 0<l1 p) :
    let q := phase A p K δ
    let C := extended (SparseNewton.matrix A)
    let η := PhaseOne.tolerance m K δ
    Affine C (swapped p K) q ∧ Near q ∧ q.μ≤η ∧
      dotProduct (coordinates q.x) (coordinates q.s) ≤ (9/8)*(symDim m)*η := by
  let C := SparseNewton.extendEntries A
  let base := swapped p K
  let η := PhaseOne.tolerance m K δ
  let L := steps (symDim m) (base.μ/η)
  have mu : base.μ=4/9 := rfl
  have hi := swapped_near p K large nonzero
  have lin : independent (SparseNewton.matrix C) := by
    rw [show SparseNewton.matrix C = _ from SparseNewton.extend_matrix A]
    exact extended_independent _ full
  obtain ⟨aff,nq⟩ := point_invariants C lin base hi (RepairRounding.swapped_box p K large nonzero)
    mu (base.μ/η) L le_rfl
  have kp : 0<K := by linarith
  have ep : 0<η := by dsimp [η,PhaseOne.tolerance]; positivity
  have stop := parameter_le (SparseNewton.matrix C) base hi η ep
  simp only [toTolerance,run_parameter] at stop
  have qmu : (phase A p K δ).μ≤η := by
    unfold phase
    rw [point_parameter]
    simpa only [base,η,factor,AlgorithmArithmeticSparse.Newton.Schedule.change,sub_eq_add_neg] using stop
  refine ⟨?_,nq,qmu,point_gap _ nq η qmu⟩
  change Affine (SparseNewton.matrix C) base _ at aff
  rw [show SparseNewton.matrix C = _ from SparseNewton.extend_matrix A] at aff
  exact aff

/-- The gap at the computed stopping time is within the tolerance supplied
by the caller. -/
theorem phase_gap_le (A : SparseNewton.Entries m r) (full : independent (SparseNewton.matrix A))
    (p : Fin m → ℚ) (K δ : ℚ) (large : 16≤K) (tol : 0<δ) (nonzero : 0<l1 p) :
    let z := phase A p K δ
    dotProduct (coordinates z.x) (coordinates z.s) ≤ δ := by
  apply (phase_spec A full p K δ large tol nonzero).2.2.2.trans
  let t : ℚ := symDim m
  have dt : 0≤t := Nat.cast_nonneg _
  have kp : 0<K := by linarith
  calc
    (9/8:ℚ)*t*PhaseOne.tolerance m K δ = δ*((9/8:ℚ)*t/(4*K*(t+1))) := by
      unfold PhaseOne.tolerance
      dsimp only [t]
      ring
    _ ≤ δ*1 := by
      apply mul_le_mul_of_nonneg_left _ tol.le
      apply (div_le_one₀ (by positivity)).mpr
      nlinarith only [large,dt,mul_nonneg (sub_nonneg.mpr large) dt]
    _ = δ := mul_one _

/-- Decode the genuinely rounded endpoint. The same comparison triple used in
phase I bounds its artificial mass because it satisfies both affine equations
and the certified gap. The fast initial acceptance is retained. -/
def auxiliary (A : SparseNewton.Entries m r) (full : independent (SparseNewton.matrix A))
    (p : Fin m → ℚ) (K δ : ℚ) (large : 16≤K) (tol : 0<δ)
    (bounded : (∃ z, ∀ i, 0≤(p+(SparseNewton.matrix A) *ᵥ z) i) →
      ∃ z, ∀ i, 0≤(p+(SparseNewton.matrix A) *ᵥ z) i ∧
        (p+(SparseNewton.matrix A) *ᵥ z) i≤2*K*l1 p) :
    AuxiliaryAnswer (SparseNewton.matrix A) p δ := by
  let B := SparseNewton.matrix A
  if accept : mass p ≤ δ*l1 p then
    exact .point p ⟨0,by simp⟩ accept
  else
    have nonneg : 0 ≤ l1 p := sum_nonneg fun _ _ => abs_nonneg _
    have pos : 0 < l1 p := by
      by_contra! zero
      have h : mass p ≤ l1 p := sum_le_sum fun i _=>max_le (neg_le_abs (p i)) (abs_nonneg _)
      exact accept (h.trans (zero.trans (mul_nonneg tol.le nonneg)))
    have kp : 0<K := by linarith
    have sp : 0<2*K*l1 p := by positivity
    let q := phase A p K δ
    obtain ⟨aff,near,_,gap⟩ := phase_spec A full p K δ large tol pos
    let y := recovered p K q
    have ya := recovered_affine B p K sp q aff.dual
    if small : mass y≤δ*l1 p then
      exact .point y ya small
    else
      apply AuxiliaryAnswer.infeasible
      intro possible
      obtain ⟨w,hw⟩ := bounded possible
      obtain ⟨h,hn,h0,hu⟩ := benchmark B p K sp w hw
      have mid := (middle_le_gap B p K q near aff.primal aff.dual h hn h0 hu).trans gap
      have out := (mass_le_middle p K sp.le q near).trans (mul_le_mul_of_nonneg_left mid sp.le)
      apply small
      apply out.trans
      calc
        (2*K*l1 p) * ((9/8:ℚ)*(symDim m)*PhaseOne.tolerance m K δ) =
            (δ*l1 p) * ((9/16:ℚ)*(symDim m)/((symDim m:ℚ)+1)) := by
              unfold PhaseOne.tolerance
              field_simp [kp.ne',show (symDim m:ℚ)+1≠0 by positivity]
              ring
        _ ≤ (δ*l1 p)*1 := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg tol.le pos.le)
          apply (div_le_one₀ (by positivity)).mpr
          linarith [show 0 ≤ (symDim m:ℚ) by positivity]
        _ = _ := mul_one _

open private RepairTrial.tol RepairTrial.independent from Multiflow.Optimization.FlowRecovery.DoubleCliqueRepairTrial

/-- The executable auxiliary answer for the actual sparse sign/box/equality
system. The sign-repair caller supplies its existing feasibility witness. -/
def repairAuxiliary {E d : ℕ} (cells : SparseNewton.Entries E d) :
    RepairWithAuxiliary.Oracle cells := by
  intro q Q pos hr feasible
  let A := RepairTrial.inequalities cells
  have eq := RepairTrial.inequalities_matrix cells
  have full : independent (SparseNewton.matrix A) := by rw [eq]; exact RepairTrial.independent _
  have tol : 0<RepairWithAuxiliary.tolerance E d Q := by unfold RepairWithAuxiliary.tolerance RepairTrial.tol; positivity
  apply auxiliary A full (RepairWithAuxiliary.base E q) 16 _ (by norm_num) tol
  intro _
  rw [eq]
  exact RepairWithAuxiliary.bounded_base _ q hr feasible

end Multiflow.DoubleClique.RoundedRepairPhase

import Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialSparsePhaseOne
import Multiflow.Complexity.Pricing.DoubleCliqueCGTraceBits
import Multiflow.Optimization.Rounding.DoubleCliqueRepairSparseTrial
import Multiflow.Optimization.SupportReduction.DoubleCliqueSparseCoefficients

/-! Encoding sizes inside one sparse primal-dual Newton solve for compact
sign repair. CG receives the matrix-free normal product from the executable
solver. The only height assumptions concern the stored sparse coefficients,
the incoming point, and the scalar step size. -/

namespace Multiflow.DoubleClique.RepairNewtonBits

open Matrix
open Multiflow.AlgorithmArithmetic.InitialCentral
open Multiflow.AlgorithmArithmetic.InitialCentral.SparseNewton
open Multiflow.AlgorithmArithmetic.InitialBox.Projection (independent)
open Multiflow.AlgorithmArithmeticCG
open private normal scaled normal_spd ratio residual from Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialNewton
open private advanceSparse from Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialSparsePhaseOne
open private sumFits dotTrace from Multiflow.Complexity.Pricing.DoubleCliqueCGTraceBits

variable {m r : ℕ}

/-- Repeated sparse entries are allowed and are accumulated in storage order. -/
abbrev EntryFits (A : Entries m r) (H : ℕ) := ∀ a ∈ A, Fits H a.2.2
abbrev VectorFits {d : ℕ} (v : Vec d) (H : ℕ) := ∀ i, Fits H (coordinates v i)

structure PointFits (z : Point m) (H : ℕ) : Prop where
  primal : VectorFits z.x H
  dual : VectorFits z.s H
  parameter : Fits H z.μ

private theorem zeroFits (k : ℕ) : Fits k 0 :=
  (show Fits 0 0 by norm_num [Fits]).widen (Nat.zero_le _)
private theorem oneFits : Fits 0 1 := by norm_num [Fits]

private theorem subtract {a b : ℕ} {x y : ℚ} (hx : Fits a x) (hy : Fits b y) :
    Fits (a+b+1) (x-y) := by simpa only [sub_eq_add_neg] using Fits.addends hx hy.opposite

private theorem coeff (A : Entries m r) {L : ℕ} (H : EntryFits A L) (i j) :
    Fits ((L+1)*A.length) (matrix A i j) := by
  apply Fits.listSum
  intro a ha
  split
  · exact H a ha
  · exact zeroFits L

private theorem flip_fit {A : Entries m r} {L : ℕ} (H : EntryFits A L) : EntryFits (flip A) L := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact H b hb

/-- A deliberately uniform polynomial for both an individual sparse product
and every intermediate output cell, including all suffix scans. -/
def scanBits (cols entries a b : ℕ) := (a+b+1) + ((a+1)*entries+b+1)*cols

private theorem output_fit (A : Entries m r) (v : Vec r) {a b : ℕ}
    (hA : EntryFits A a) (hv : VectorFits v b) :
    VectorFits (multiply A v).value (scanBits r A.length a b) := by
  intro i
  rw [multiply_value]
  change Fits _ (∑ j, matrix A i j * coordinates v j)
  exact (sumFits _ _ (fun j => Fits.product (coeff A hA i j) (hv j))).widen
    (Nat.le_add_left ..)

structure ScanTrace (A : Entries m r) (v : Vec r) (W : ℕ) : Prop where
  term : ∀ e ∈ A, Fits W (e.2.2*v[e.2.1])
  suffix : ∀ first rest, A = first ++ rest → VectorFits (multiply rest v).value W

theorem scan_trace (A : Entries m r) (v : Vec r) {a b : ℕ}
    (hA : EntryFits A a) (hv : VectorFits v b) : ScanTrace A v (scanBits r A.length a b) := by
  constructor
  · intro e he
    apply (Fits.product (hA e he) (hv e.2.1)).widen
    unfold scanBits
    omega
  · rintro first rest rfl i
    have sub : EntryFits rest a := fun x hx => hA x (List.mem_append_right _ hx)
    apply (output_fit rest v sub hv i).widen
    unfold scanBits
    rw [List.length_append]
    gcongr
    omega

abbrev weights (z : Point m) := ratio (coordinates z.x) (coordinates z.s)
abbrev residualVector (z : Point m) (h : ℚ) :=
  residual (coordinates z.x) (coordinates z.s) ((1-h)*z.μ)
abbrev rhs (A : Entries m r) (z : Point m) (h : ℚ) :=
  (multiply (flip A) (residualVector z h)).value
abbrev oracle (A : Entries m r) (z : Point m) := product A (flip A) (weights z)
abbrev normalMatrix (A : Entries m r) (z : Point m) := normal (matrix A) (coordinates (weights z))

def preparationBits (H : ℕ) := 6*H+4
def systemBits (m r len H : ℕ) :=
  r+1 + ((H+1)*len + (2*H+(H+1)*len) + 1)*m + scanBits m len H (preparationBits H)

/-- Includes the intermediate products and differences before division by s. -/
structure Preparation (z : Point m) (h : ℚ) (W : ℕ) : Prop where
  factor : Fits W (1-h)
  target : Fits W ((1-h)*z.μ)
  ratio : VectorFits (weights z) W
  pair : ∀ i, Fits W (coordinates z.x i * coordinates z.s i)
  difference : ∀ i, Fits W ((1-h)*z.μ - coordinates z.x i * coordinates z.s i)
  residual : VectorFits (residualVector z h) W

private theorem prepare (z : Point m) (h : ℚ) {H : ℕ} (p : PointFits z H) (hh : Fits H h) :
    Preparation z h (preparationBits H) ∧ VectorFits (weights z) (2*H) := by
  have fac := subtract oneFits hh
  have target := Fits.product fac p.parameter
  have pair (i) := Fits.product (p.primal i) (p.dual i)
  have diff (i) := subtract target (pair i)
  have weight (i) : Fits (2*H) (coordinates (weights z) i) := by
    simpa only [weights,ratio,coordinates,Fin.getElem_fin,Vector.getElem_ofFn,two_mul] using
      Fits.quotient (p.primal i) (p.dual i)
  refine ⟨⟨fac.widen ?_, target.widen ?_, fun i => (weight i).widen ?_, fun i => (pair i).widen ?_,
    fun i => (diff i).widen ?_, ?_⟩, weight⟩
  all_goals try (unfold preparationBits; omega)
  intro i
  have res := Fits.quotient (diff i) (p.dual i)
  simpa only [residualVector, residual, coordinates, Fin.getElem_fin, Vector.getElem_ofFn] using
    res.widen (b := preparationBits H) (by unfold preparationBits; omega)

theorem cg_input (A : Entries m r) (z : Point m) (h : ℚ) {H : ℕ}
    (hA : EntryFits A H) (p : PointFits z H) (hh : Fits H h)
    (full : independent (matrix A)) (near : Near z) :
    TraceBits.Input (oracle A z) (normalMatrix A z).mulVecLin (normalMatrix A z)
      (rhs A z h) (systemBits m r A.length H) := by
  obtain ⟨prep,weight⟩ := prepare z h p hh
  refine ⟨product_value A (weights z), fun _ => rfl,
    normal_spd _ full _ (fun i => ?_), ?_, ?_, ?_⟩
  · simpa only [weights,ratio,coordinates,Fin.getElem_fin,Vector.getElem_ofFn] using
      div_pos (near.2.1 i).1 (near.2.1 i).2
  · apply (Nat.lt_two_pow_self (n := r)).le.trans
    exact Nat.pow_le_pow_right (by decide) (by unfold systemBits; omega)
  · intro i j
    change Fits _ (∑ k, matrix A k i * (coordinates (weights z) k * matrix A k j))
    apply (sumFits _ _ (fun k => Fits.product (coeff A hA k i)
      (Fits.product (weight k) (coeff A hA k j)))).widen
    unfold systemBits
    omega
  · intro i
    have out := output_fit (flip A) _ (flip_fit hA) prep.residual i
    simp only [SparseNewton.flip,List.length_map] at out
    exact out.widen (by unfold systemBits; omega)


abbrev weightedImage (A : Entries m r) (t : Vec m) (v : Vec r) :=
  Vector.ofFn fun i : Fin m => t[i]*(multiply A v).value[i]

/-- All sparse triples are visited twice during a matrix-free CG product.
The diagonal weighting between those two visits is stored separately. -/
structure ProductTrace (A : Entries m r) (t : Vec m) (v : Vec r) (F W B : ℕ) : Prop where
  forward : ScanTrace A v F
  weighted : VectorFits (weightedImage A t v) W
  backward : ScanTrace (flip A) (weightedImage A t v) B

private theorem product_trace (A : Entries m r) (t : Vec m) (v : Vec r) {a b c : ℕ}
    (ha : EntryFits A a) (ht : VectorFits t b) (hv : VectorFits v c) :
    let F := scanBits r A.length a c
    ProductTrace A t v F (b+F) (scanBits m A.length a (b+F)) := by
  have w (i : Fin m) : Fits (b+scanBits r A.length a c) (coordinates (weightedImage A t v) i) := by
    simpa only [weightedImage,coordinates,Fin.getElem_fin,Vector.getElem_ofFn] using
      Fits.product (ht i) (output_fit A v ha hv i)
  refine ⟨scan_trace A v ha hv, w, ?_⟩
  have back := scan_trace (flip A) (weightedImage A t v) (flip_fit ha) w
  simpa only [SparseNewton.flip,List.length_map] using back

abbrev solverState (A : Entries m r) (z : Point m) (h : ℚ) (k : ℕ) :=
  TraceBits.run (oracle A z) (rhs A z h) k

/-- Register bounds from the first subtraction all the way through the initial
squared-norm loop, every active CG recurrence, and both physical matrix scans
inside each CG step. Exponents are polynomials in m, r, list length and H. -/
structure SolveTrace (A : Entries m r) (z : Point m) (h : ℚ) (H : ℕ) : Prop where
  preparation : Preparation z h (preparationBits H)
  rhsScan : ScanTrace (flip A) (residualVector z h) (scanBits m A.length H (preparationBits H))
  initialNorm : let L := systemBits m r A.length H
    TraceBits.DotTrace (rhs A z h) (rhs A z h) ((3*L+1)*(r+1))
  states : ∀ k ≤ r, let L := systemBits m r A.length H
    let s := solverState A z h k
    VectorFits s.x (TraceBits.solutionBits r r L) ∧ VectorFits s.r (TraceBits.residualBits r r L) ∧
      VectorFits s.p (TraceBits.searchBits r r L) ∧ Fits (TraceBits.normBits r r L) s.rho
  active : ∀ k, k+1 ≤ r → (solverState A z h k).rho ≠ 0 →
    TraceBits.StepTrace (oracle A z) (solverState A z h k) (TraceBits.traceBits r r (systemBits m r A.length H))
  matvec : ∀ k ≤ r, let P := TraceBits.searchBits r r (systemBits m r A.length H)
    let F := scanBits r A.length H P
    ProductTrace A (weights z) (solverState A z h k).p F (2*H+F) (scanBits m A.length H (2*H+F))

theorem solve_trace (A : Entries m r) (z : Point m) (h : ℚ) {H : ℕ}
    (ha : EntryFits A H) (p : PointFits z H) (hh : Fits H h)
    (full : independent (matrix A)) (near : Near z) : SolveTrace A z h H := by
  obtain ⟨prep,weight⟩ := prepare z h p hh
  have I := cg_input A z h ha p hh full near
  refine ⟨prep, ?_, dotTrace _ _ I.rhsFits I.rhsFits, ?_, ?_, ?_⟩
  · simpa only [SparseNewton.flip, List.length_map] using
      scan_trace (flip A) (residualVector z h) (flip_fit ha) prep.residual
  · intro k hk
    exact ⟨TraceBits.solution_fits I hk,TraceBits.residual_fits I hk,
      TraceBits.search_fits I hk,TraceBits.norm_fits I hk⟩
  · intro k hk live
    exact TraceBits.active_step_trace I hk live
  · intro k hk
    exact product_trace A (weights z) _ ha weight (TraceBits.search_fits I hk)

abbrev solution (A : Entries m r) (z : Point m) (h : ℚ) := (solve (oracle A z) (rhs A z h)).value
abbrev movement (A : Entries m r) (z : Point m) (h : ℚ) :=
  SparseNewton.step A (coordinates z.x) (coordinates z.s) z.μ h
abbrev nextPoint (A : Entries m r) (z : Point m) (h : ℚ) := (advanceSparse A h z).value

def readoutBits (m r len H : ℕ) :=
  let U := TraceBits.solutionBits r r (systemBits m r len H)
  let S := scanBits r len H U
  H + (preparationBits H + (2*H+S)+1) + 1

/-- The last sparse scan forms ds; coordinatewise multiplication, subtraction,
and addition form dx and the two exact coordinates which are next rounded. -/
structure AdvanceTrace (A : Entries m r) (z : Point m) (h : ℚ) (H : ℕ) : Prop where
  cg : SolveTrace A z h H
  scatter : let U := TraceBits.solutionBits r r (systemBits m r A.length H)
    ScanTrace A (solution A z h) (scanBits r A.length H U)
  ds : VectorFits (movement A z h).ds (readoutBits m r A.length H)
  weightedDs : ∀ i, Fits (readoutBits m r A.length H)
    (coordinates (weights z) i * coordinates (movement A z h).ds i)
  dx : VectorFits (movement A z h).dx (readoutBits m r A.length H)
  next : PointFits (nextPoint A z h) (readoutBits m r A.length H)

theorem advance_trace (A : Entries m r) (z : Point m) (h : ℚ) {H : ℕ}
    (ha : EntryFits A H) (p : PointFits z H) (hh : Fits H h)
    (full : independent (matrix A)) (near : Near z) : AdvanceTrace A z h H := by
  let S := scanBits r A.length H (TraceBits.solutionBits r r (systemBits m r A.length H))
  let D := preparationBits H+(2*H+S)+1
  obtain ⟨prep,w⟩ := prepare z h p hh
  have I := cg_input A z h ha p hh full near
  have sol : VectorFits (solution A z h) (TraceBits.solutionBits r r (systemBits m r A.length H)) :=
    TraceBits.solution_fits I (k := r) le_rfl
  have ds : VectorFits (movement A z h).ds S := output_fit A _ ha sol
  have wd (i) := Fits.product (w i) (ds i)
  have dx (i : Fin m) : Fits D (coordinates (movement A z h).dx i) := by
    change Fits D ((Vector.ofFn (fun j : Fin m =>
      (residualVector z h)[j]-(weights z)[j]*(movement A z h).ds[j]))[i.val])
    rw [Vector.getElem_ofFn]
    exact subtract (prep.residual i) (wd i)
  change AdvanceTrace A z h H
  refine ⟨solve_trace A z h ha p hh full near,scan_trace A _ ha sol,?_,?_,?_,?_⟩
  · intro i; exact (ds i).widen (show S ≤ H+D+1 by dsimp only [D]; omega)
  · intro i; exact (wd i).widen (show 2*H+S ≤ H+D+1 by dsimp only [D]; omega)
  · intro i; exact (dx i).widen (show D ≤ H+D+1 by omega)
  · constructor
    · intro i
      change Fits (H+D+1) ((Vector.ofFn (fun j : Fin m => z.x[j]+(movement A z h).dx[j]))[i.val])
      rw [Vector.getElem_ofFn]
      exact Fits.addends (p.primal i) (dx i)
    · intro i
      change Fits (H+D+1) ((Vector.ofFn (fun j : Fin m => z.s[j]+(movement A z h).ds[j]))[i.val])
      rw [Vector.getElem_ofFn]
      exact (Fits.addends (p.dual i) (ds i)).widen (by dsimp only [D]; omega)
    · exact prep.target.widen (show preparationBits H ≤ H+D+1 by dsimp only [D]; omega)


open private leftEntries rightEntries diagEntries from Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialSparsePhaseOne
open private Multiflow.DoubleClique.RepairTrial.diag from Multiflow.Optimization.Rounding.DoubleCliqueRepairSparseTrial
open private compact_unfold fromColumns sample flatten tag pick from Multiflow.Optimization.SupportReduction.DoubleCliqueSparseCoefficients

theorem inequality_entries {A : Entries m r} {H : ℕ} (ha : EntryFits A H) :
    EntryFits (RepairTrial.inequalities A) H := by
  intro a ha'
  simp only [RepairTrial.inequalities,Multiflow.DoubleClique.RepairTrial.diag,List.mem_append,List.mem_ofFn,List.mem_map] at ha'
  rcases ha' with (((⟨i,rfl⟩|⟨i,rfl⟩)|⟨i,rfl⟩)|⟨a,ha',rfl⟩)|⟨a,ha',rfl⟩
  · exact oneFits.widen (Nat.zero_le H)
  · exact oneFits.opposite.widen (Nat.zero_le H)
  · exact oneFits.widen (Nat.zero_le H)
  · exact ha a ha'
  · exact (ha a ha').opposite

theorem extended_entries {A : Entries m r} {H : ℕ} (ha : EntryFits A H) :
    EntryFits (extendEntries A) (max 1 H) := by
  intro a ha'
  simp only [extendEntries,leftEntries,rightEntries,diagEntries,List.mem_append,List.mem_ofFn,List.mem_map] at ha'
  rcases ha' with (((⟨a,ha',rfl⟩|⟨a,ha',rfl⟩)|⟨i,rfl⟩)|⟨i,rfl⟩)|⟨i,rfl⟩
  · exact (ha a ha').widen (le_max_right ..)
  · exact (ha a ha').opposite.widen (le_max_right ..)
  · exact oneFits.widen (Nat.zero_le _)
  · exact oneFits.widen (Nat.zero_le _)
  · simpa only [one_div] using (Fits.opposite (Fits.inverse (show Fits 1 (2:ℚ) by norm_num [Fits]))).widen (le_max_left 1 H)

theorem compact_entries {n k : ℕ} {G : Network n k} (hn : 0<n) (f : Island.Pinned G) :
    EntryFits (SparseCoefficients.compact hn f).cells 0 := by
  intro a ha
  simp only [compact_unfold,fromColumns,flatten,List.mem_flatten,List.mem_ofFn] at ha
  obtain ⟨_,⟨j,rfl⟩,hin⟩ := ha
  simp only [tag,sample,Vector.getElem_ofFn,pick,List.mem_map] at hin
  obtain ⟨_,⟨i,_,rfl⟩,rfl⟩ := hin
  have small := CompactTightSystem.entry_bound hn f ((CompactTightSystem.rowNumber G).symm i)
    ((CompactTightSystem.colNumber G).symm j)
  change Fits 0 ((CompactTightSystem.matrix hn f i j : ℤ):ℚ)
  simpa [Fits,CompactTightSystem.matrix] using small

/-- All triples actually presented to compact sign-repair CG have unit
height exponent, including the negative half in the last symmetric block. -/
theorem compact_phase_entries {n k : ℕ} {G : Network n k} (hn : 0<n) (f : Island.Pinned G) :
    EntryFits (extendEntries (RepairTrial.inequalities (SparseCoefficients.compact hn f).cells)) 1 :=
  extended_entries (inequality_entries (compact_entries hn f))

theorem rate_fits (m : ℕ) : Fits (Multiflow.AlgorithmArithmeticSparse.Newton.Schedule.block m).size
    (Multiflow.AlgorithmArithmeticSparse.Newton.Schedule.rate m) := by
  let b := Multiflow.AlgorithmArithmeticSparse.Newton.Schedule.block m
  have n : Fits b.size (b:ℚ) := by
    refine ⟨?_,?_⟩
    · simpa using (show (b:ℤ) ≤ 2^b.size by exact_mod_cast (Nat.lt_size_self b).le)
    · simpa using (Nat.one_le_two_pow (n:=b.size))
  simpa only [Multiflow.AlgorithmArithmeticSparse.Newton.Schedule.rate,one_div] using n.inverse

end Multiflow.DoubleClique.RepairNewtonBits

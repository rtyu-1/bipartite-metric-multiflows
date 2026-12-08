import Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialSparsePhaseOne
import Multiflow.Optimization.SupportReduction.DoubleCliqueKernelSnap
import Multiflow.Complexity.Registers.DoubleCliqueBitRounding
import Multiflow.Complexity.Pricing.DoubleCliqueCGTraceBits
import Multiflow.Optimization.Rounding.DoubleCliqueRepairCentralRounding

/-! Dyadic rounding in the two affine spaces used by the compact sign-repair
phase-I solver. The starting point stays fixed while the two independently
rounded displacements are projected onto the original direction spaces. -/

namespace Multiflow.DoubleClique.RepairAffineRounding

open Matrix Finset Multiflow.AlgorithmArithmetic.InitialCentral
open Multiflow.AlgorithmArithmeticCG (coordinates Fits)
open Multiflow.AlgorithmArithmetic.InitialBox.Projection (Columns independent)
open Multiflow.AlgorithmArithmetic.InitialBox.Projection (foot coefficients normal_eq)
variable {m r : ℕ}

/-- Exact feasibility relative to the starting point of phase I. -/
structure Affine (C : Columns (Fin m) r) (base z : Point m) : Prop where
  primal : C.transpose *ᵥ coordinates z.x = C.transpose *ᵥ coordinates base.x
  dual : ∃ v, coordinates z.s = coordinates base.s + C *ᵥ v

private def dyadic (k : ℕ) (v : Fin m → ℚ) := fun i => BitRounding.roundDown k (v i)

private def image (C : Columns (Fin m) r) (a : Fin m → ℚ) :=
  C *ᵥ coordinates (coefficients C a).value

private theorem parts (C : Columns (Fin m) r) (a : Fin m → ℚ) : foot C a + image C a = a := by
  unfold foot image
  abel

/-- The anchor is fixed for the whole run. The scalar complementarity
parameter is carried forward exactly. -/
def reset (C : Columns (Fin m) r) (base z : Point m) (k : ℕ) : Point m :=
  let dx := dyadic k (coordinates z.x - coordinates base.x)
  let ds := dyadic k (coordinates z.s - coordinates base.s)
  ⟨Vector.ofFn (coordinates base.x + foot C dx),
   Vector.ofFn (coordinates base.s + image C ds), z.μ⟩

theorem reset_affine (C : Columns (Fin m) r) (full : independent C) (base z : Point m)
    (k : ℕ) : Affine C base (reset C base z k) := by
  have cx (v : Fin m → ℚ) : coordinates (Vector.ofFn v) = v :=
    funext (fun i => Vector.getElem_ofFn i.isLt)
  constructor
  · simp only [reset,cx,Matrix.mulVec_add,normal_eq C full,add_zero]
  · exact ⟨coordinates (coefficients C (dyadic k (coordinates z.s - coordinates base.s))).value,
      by simp only [reset,cx,image]⟩

private theorem dyadic_error (k : ℕ) (v : Fin m → ℚ) (i : Fin m) :
    |dyadic k v i - v i| ≤ 1 / (BitRounding.scale k : ℚ) := by
  have h := BitRounding.roundDown_error k (v i)
  simpa only [dyadic,abs_sub_comm (BitRounding.roundDown k (v i)),abs_of_nonneg h.1] using h.2.le

private theorem orthogonal_pair (C : Columns (Fin m) r) {a b : Fin m → ℚ}
    (ka : C.transpose *ᵥ a = 0) (im : ∃ t, b = C *ᵥ t) : dotProduct a b = 0 := by
  obtain ⟨t,rfl⟩ := im
  rw [dotProduct_mulVec,←mulVec_transpose,ka,zero_dotProduct]

/-- Neither orthogonal component of a vector has a coordinate larger than
its Euclidean norm. A rational bound m times its coordinate error suffices. -/
private theorem component_error {a b : Fin m → ℚ} {δ : ℚ} (positive : 0 ≤ δ)
    (orth : dotProduct a b = 0) (small : ∀ i, |a i + b i| ≤ δ) (i : Fin m) :
    |a i| ≤ m*δ ∧ |b i| ≤ m*δ := by
  change ∑ j, a j * b j = 0 at orth
  have total : (∑ j, a j ^ 2) + (∑ j, b j ^ 2) = ∑ j, (a j + b j)^2 := by
    have eq (j) : (a j+b j)^2 = a j^2 + b j^2 + 2*(a j*b j) := by ring
    simp only [eq,Finset.sum_add_distrib,←Finset.mul_sum,orth,mul_zero,add_zero]
  have lim : (∑ j, (a j+b j)^2) ≤ (m:ℚ)*δ^2 := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => (sq_le_sq₀ (abs_nonneg _) positive).mpr (small j)) |>
        (by simpa only [sq_abs] using ·) : (∑ j, (a j+b j)^2) ≤ ∑ _j : Fin m, δ^2)
  have one : (1 : ℚ) ≤ m := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have up : (m:ℚ)*δ^2 ≤ ((m:ℚ)*δ)^2 := by
    rw [mul_pow]
    gcongr
    nlinarith
  have wa := Finset.single_le_sum (s:=Finset.univ) (f:=fun j => a j^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have wb := Finset.single_le_sum (s:=Finset.univ) (f:=fun j => b j^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have bound := total.le.trans (lim.trans up)
  have nn : 0 ≤ (m:ℚ)*δ := mul_nonneg (Nat.cast_nonneg _) positive
  constructor
  · apply (sq_le_sq₀ (abs_nonneg _) nn).mp
    rw [sq_abs]
    exact wa.trans ((le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => sq_nonneg (b j))).trans bound)
  · apply (sq_le_sq₀ (abs_nonneg _) nn).mp
    rw [sq_abs]
    exact wb.trans ((le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => sq_nonneg (a j))).trans bound)

def error (m k : ℕ) : ℚ := m * (1/(BitRounding.scale k : ℚ))

theorem reset_error (C : Columns (Fin m) r) (full : independent C) (base z : Point m)
    (feasible : Affine C base z) (k : ℕ) (i : Fin m) :
    let out := reset C base z k
    |coordinates out.x i - coordinates z.x i| ≤ error m k ∧
      |coordinates out.s i - coordinates z.s i| ≤ error m k := by
  let vx := coordinates z.x - coordinates base.x
  let vs := coordinates z.s - coordinates base.s
  let dx := dyadic k vx
  let ds := dyadic k vs
  have pos : (0:ℚ) ≤ 1 / (BitRounding.scale k : ℚ) := by positivity
  have kx : C.transpose *ᵥ (foot C dx - vx) = 0 := by
    simp only [vx,Matrix.mulVec_sub,normal_eq C full,feasible.primal,sub_self]
  have ox := orthogonal_pair C kx (show ∃ t, image C dx = C *ᵥ t from ⟨_,rfl⟩)
  obtain ⟨w,hw⟩ := feasible.dual
  have vs_eq : vs = C *ᵥ w := by dsimp only [vs]; rw [hw]; abel
  have os := orthogonal_pair C (normal_eq C full ds)
    (show ∃ t, image C ds-vs = C *ᵥ t from ⟨coordinates (coefficients C ds).value - w,
      by rw [Matrix.mulVec_sub,vs_eq]; rfl⟩)
  have h1 (j : Fin m) : |(foot C dx-vx) j + image C dx j| ≤ 1/(BitRounding.scale k : ℚ) := by
    have eq := congrFun (parts C dx) j
    change foot C dx j + image C dx j = dx j at eq
    rw [show (foot C dx-vx) j + image C dx j = dx j-vx j by
      simp only [Pi.sub_apply]; linarith only [eq]]
    exact dyadic_error k vx j
  have h2 (j : Fin m) : |foot C ds j + (image C ds-vs) j| ≤ 1/(BitRounding.scale k : ℚ) := by
    rw [show foot C ds j + (image C ds-vs) j = ds j - vs j by
      simp only [Pi.sub_apply]
      have eq := congrFun (parts C ds) j
      change foot C ds j + image C ds j = ds j at eq
      linarith only [eq]]
    exact dyadic_error k vs j
  have ax := (component_error pos ox h1 i).1
  have as := (component_error pos os h2 i).2
  have cx (f : Fin m → ℚ) : coordinates (Vector.ofFn f) i = f i := Vector.getElem_ofFn i.isLt
  simp only [reset,cx,Pi.add_apply]
  change |coordinates base.x i + foot C dx i - coordinates z.x i| ≤ _ ∧
    |coordinates base.s i + image C ds i - coordinates z.s i| ≤ _
  rw [show coordinates base.x i + foot C dx i - coordinates z.x i = (foot C dx-vx) i by
    dsimp only [vx,Pi.sub_apply]; ring,
    show coordinates base.s i + image C ds i - coordinates z.s i = (image C ds-vs) i by
    dsimp only [vs,Pi.sub_apply]; ring]
  exact ⟨ax,as⟩


open Multiflow.AlgorithmArithmeticCG (TraceBits.Input TraceBits.solutionBits)
open Multiflow.AlgorithmArithmetic.InitialBox.Projection (gramTable tableProduct)
open private Multiflow.AlgorithmArithmetic.InitialBox.Projection.model
  Multiflow.AlgorithmArithmetic.InitialBox.Projection.gram_spd
  from Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialProjection
open private Multiflow.AlgorithmArithmeticCG.TraceBits.sumFits
  Multiflow.AlgorithmArithmeticCG.TraceBits.from_sizes from Multiflow.Complexity.Pricing.DoubleCliqueCGTraceBits

/-- Encoding bound for the projector's Gram entries and its actual right-hand
side when entries of the input matrix fit L and dyadic displacements fit A. -/
def gramBits (m r L A : ℕ) := r.size+(L+L+1)*m+(L+A+1)*m

def coefficientBits (m r L A : ℕ) :=
  Multiflow.AlgorithmArithmeticCG.TraceBits.solutionBits r r (gramBits m r L A)

private theorem gram_input (C : Columns (Fin m) r) (full : independent C)
    (v : Fin m → ℚ) (L A : ℕ) (mat : ∀ i j, Fits L (C i j)) (vec : ∀ i, Fits A (v i)) :
    Multiflow.AlgorithmArithmeticCG.TraceBits.Input (tableProduct (gramTable C))
      (C.transpose*C).mulVecLin (C.transpose*C) (Vector.ofFn (C.transpose *ᵥ v)) (gramBits m r L A) := by
  refine ⟨Multiflow.AlgorithmArithmetic.InitialBox.Projection.model C,fun _ => rfl,
    Multiflow.AlgorithmArithmetic.InitialBox.Projection.gram_spd C full,
    (Nat.lt_size_self r).le.trans (Nat.pow_le_pow_right (by decide : 0<2)
      (by dsimp only [gramBits]; omega)), ?_, ?_⟩
  · intro i j
    exact (Multiflow.AlgorithmArithmeticCG.TraceBits.sumFits _ _ (fun e =>
      Fits.product (mat e i) (mat e j))).widen (by dsimp only [gramBits]; omega)
  · intro i
    change Fits _ (Vector.ofFn (C.transpose *ᵥ v))[i.val]
    rw [Vector.getElem_ofFn]
    exact (Multiflow.AlgorithmArithmeticCG.TraceBits.sumFits _ _ (fun e =>
      Fits.product (mat e i) (vec e))).widen (Nat.le_add_left ((L+A+1)*m) (r.size+(L+L+1)*m))

private theorem coeff_fits (C : Columns (Fin m) r) (full : independent C) (v : Fin m → ℚ)
    (L A : ℕ) (mat : ∀ i j, Fits L (C i j)) (vec : ∀ i, Fits A (v i)) (j : Fin r) :
    Fits (coefficientBits m r L A) (coordinates (coefficients C v).value j) :=
  Multiflow.AlgorithmArithmeticCG.TraceBits.solution_fits (gram_input C full v L A mat vec)
    (k:=r) (K:=r) le_rfl j

private theorem image_fits (C : Columns (Fin m) r) (full : independent C) (v : Fin m → ℚ)
    (L A : ℕ) (mat : ∀ i j, Fits L (C i j)) (vec : ∀ i, Fits A (v i)) (i : Fin m) :
    Fits ((L+coefficientBits m r L A+1)*r) (image C v i) :=
  Multiflow.AlgorithmArithmeticCG.TraceBits.sumFits _ _ fun j =>
    Fits.product (mat i j) (coeff_fits C full v L A mat vec j)

private theorem rounded_fits (k P : ℕ) (v : Fin m → ℚ) (bound : ∀ i, |v i| ≤ (2:ℚ)^P)
    (i : Fin m) : Fits (P+k+1) (dyadic k v i) := by
  obtain ⟨a,b⟩ := BitRounding.roundDown_bits k P (v i) (bound i)
  exact Multiflow.AlgorithmArithmeticCG.TraceBits.from_sizes a (b.trans (by omega))

/-- The output bound depends on the magnitude of the displacement before
rounding. Its old numerator and denominator lengths are absent. -/
def resetBits (m r L A P k : ℕ) :=
  let D := P+k+1
  A + (D + (L + coefficientBits m r L D + 1)*r + 1) + 1

theorem reset_bits (C : Columns (Fin m) r) (full : independent C) (base z : Point m)
    (L A P k : ℕ) (mat : ∀ i j, Fits L (C i j))
    (baseX : ∀ i, Fits A (coordinates base.x i)) (baseS : ∀ i, Fits A (coordinates base.s i))
    (boxX : ∀ i, |coordinates z.x i - coordinates base.x i| ≤ (2:ℚ)^P)
    (boxS : ∀ i, |coordinates z.s i - coordinates base.s i| ≤ (2:ℚ)^P) (i : Fin m) :
    let out := reset C base z k
    let H := resetBits m r L A P k
    Fits H (coordinates out.x i) ∧ Fits H (coordinates out.s i) := by
  let D := P+k+1
  let dx := dyadic k (coordinates z.x-coordinates base.x)
  let ds := dyadic k (coordinates z.s-coordinates base.s)
  have fx : ∀ j, Fits D (dx j) := rounded_fits k P _ boxX
  have fs : ∀ j, Fits D (ds j) := rounded_fits k P _ boxS
  have ax := image_fits C full dx L D mat fx i
  have as := image_fits C full ds L D mat fs i
  have prim := Fits.addends (baseX i) (Fits.addends (fx i) (Fits.opposite ax))
  have dual := Fits.addends (baseS i) as
  have cx (v : Fin m → ℚ) : coordinates (Vector.ofFn v) i = v i :=
    Vector.getElem_ofFn i.isLt
  simp only [reset,cx,Pi.add_apply]
  change Fits _ (coordinates base.x i + foot C dx i) ∧ Fits _ (coordinates base.s i + image C ds i)
  exact ⟨by simpa only [foot,sub_eq_add_neg,Pi.add_apply,Pi.neg_apply,image] using prim,
    dual.widen (by dsimp only [resetBits,D]; omega)⟩


/-- With the phase-I anchor box and complementarity at most one, the reset
height uses only the input matrix, anchor, graph dimension and mesh. -/
theorem reset_bits_of_near (C : Columns (Fin m) r) (full : independent C) (base z : Point m)
    (anchor : RepairRounding.AnchorBox base) (nz : Near z) (small : z.μ ≤ 1)
    (feasible : Affine C base z) (L A k : ℕ) (mat : ∀ i j, Fits L (C i j))
    (baseX : ∀ i, Fits A (coordinates base.x i)) (baseS : ∀ i, Fits A (coordinates base.s i))
    (i : Fin m) :
    let out := reset C base z k
    let H := resetBits m r L A (6*m+1).size k
    Fits H (coordinates out.x i) ∧ Fits H (coordinates out.s i) := by
  have bound : (6*(m:ℚ)+1) ≤ (2:ℚ)^(6*m+1).size := by
    exact_mod_cast (Nat.lt_size_self (6*m+1)).le
  apply reset_bits C full base z L A _ k mat baseX baseS
  · intro j
    have a := RepairRounding.affine_coordinate_bound C base z anchor nz small feasible.primal feasible.dual j
    have ab := anchor j
    change (1/2:ℚ) ≤ base.x[j.val] ∧ base.x[j.val] ≤ 1 ∧ (1/2:ℚ) ≤ base.s[j.val] ∧ base.s[j.val] ≤ 1 at ab
    change |z.x[j.val] - base.x[j.val]| ≤ _
    exact (abs_sub _ _).trans ((add_le_add a.1
      (by rw [abs_of_nonneg (by linarith only [ab.1])]; exact ab.2.1)).trans bound)
  · intro j
    have a := RepairRounding.affine_coordinate_bound C base z anchor nz small feasible.primal feasible.dual j
    have ab := anchor j
    change (1/2:ℚ) ≤ base.x[j.val] ∧ base.x[j.val] ≤ 1 ∧ (1/2:ℚ) ≤ base.s[j.val] ∧ base.s[j.val] ≤ 1 at ab
    change |z.s[j.val] - base.s[j.val]| ≤ _
    exact (abs_sub _ _).trans ((add_le_add a.2
      (by rw [abs_of_nonneg (by linarith only [ab.2.2.1])]; exact ab.2.2.2)).trans bound)

open private Multiflow.AlgorithmArithmetic.InitialCentral.PhaseOne.extended
  Multiflow.AlgorithmArithmetic.InitialCentral.PhaseOne.extended_independent
  Multiflow.AlgorithmArithmetic.InitialCentral.PhaseOne.swapped
  Multiflow.AlgorithmArithmetic.InitialCentral.PhaseOne.blocks from Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialPhaseOne

def anchorBits (m L T : ℕ) := 3 + (L + (1+T+(L+1)*m)) + 1

/-- Binary height of the actual fixed anchor of the three-block system. -/
theorem anchor_bits (p : Fin m → ℚ) (K : ℚ) (L T : ℕ)
    (hp : ∀ j, Fits L (p j)) (hK : Fits T K) (i : Fin (symDim m)) :
    let b := Multiflow.AlgorithmArithmetic.InitialCentral.PhaseOne.swapped p K
    Fits (anchorBits m L T) (coordinates b.x i) ∧ Fits (anchorBits m L T) (coordinates b.s i) := by
  have zero : Fits L 0 := (show Fits 0 0 by norm_num [Fits]).widen (Nat.zero_le _)
  have two : Fits 1 (2:ℚ) := by norm_num [Fits]
  have third : Fits 3 (2/3:ℚ) := Fits.quotient two (show Fits 2 (3:ℚ) by norm_num [Fits])
  have dev : Fits L (deviation p i) := by
    refine Fin.addCases (fun j => ?_) (Fin.addCases (fun j => ?_) (fun j => ?_)) i
    · simpa only [deviation,Fin.addCases_left] using hp j
    · simpa only [deviation,Fin.addCases_right,Fin.addCases_left] using zero
    · simpa only [deviation,Fin.addCases_right] using Fits.opposite (hp j)
  have sum : Fits ((L+1)*m) (Multiflow.AlgorithmArithmetic.InitialBox.l1 p) :=
    Multiflow.AlgorithmArithmeticCG.TraceBits.sumFits _ _ (fun j => by
      by_cases h : 0 ≤ p j
      · simpa only [abs_of_nonneg h] using hp j
      · simpa only [abs_of_neg (lt_of_not_ge h)] using Fits.opposite (hp j))
  have diff := Fits.quotient dev (Fits.product (Fits.product two hK) sum)
  have src := Fits.addends third diff
  change Fits _ (Vector.replicate (symDim m) (2/3:ℚ))[i.val] ∧
    Fits _ (Vector.ofFn fun j => (2/3:ℚ) + deviation p j / (2*K*Multiflow.AlgorithmArithmetic.InitialBox.l1 p))[i.val]
  simp only [Vector.getElem_replicate,Vector.getElem_ofFn,Fin.eta]
  exact ⟨third.widen (by dsimp only [anchorBits]; omega),src⟩


private theorem blocks_fits (a b c : Fin m → ℚ) (H : ℕ) (ha : ∀ i, Fits H (a i))
    (hb : ∀ i, Fits H (b i)) (hc : ∀ i, Fits H (c i)) (i : Fin (symDim m)) :
    Fits H (Multiflow.AlgorithmArithmetic.InitialCentral.PhaseOne.blocks a b c i) :=
  Fin.addCases (motive := fun j => Fits H (Multiflow.AlgorithmArithmetic.InitialCentral.PhaseOne.blocks a b c j))
    (fun j => by simpa only [Multiflow.AlgorithmArithmetic.InitialCentral.PhaseOne.blocks,Fin.addCases_left] using ha j)
    (Fin.addCases (fun j => by simpa only [Multiflow.AlgorithmArithmetic.InitialCentral.PhaseOne.blocks,
        Fin.addCases_right,Fin.addCases_left] using hb j)
      (fun j => by simpa only [Multiflow.AlgorithmArithmetic.InitialCentral.PhaseOne.blocks,Fin.addCases_right] using hc j)) i

/-- The sparse three-block extension introduces only signs, zeros, ones
and the fixed coefficient -1/2. -/
private theorem extended_fits (B : Columns (Fin m) r) (L : ℕ)
    (mat : ∀ i j, Fits L (B i j)) (i : Fin (symDim m)) (j : Fin (r+m)) :
    Fits (L+1) (Multiflow.AlgorithmArithmetic.InitialCentral.PhaseOne.extended B i j) := by
  have hm (i j) : Fits (L+1) (B i j) := (mat i j).widen (Nat.le_succ _)
  have zero : Fits (L+1) 0 := (show Fits 0 (0:ℚ) by norm_num [Fits]).widen (Nat.zero_le _)
  have one : Fits (L+1) 1 := (show Fits 0 (1:ℚ) by norm_num [Fits]).widen (Nat.zero_le _)
  have half : Fits (L+1) (-(1/2:ℚ)) := by
    have t := Fits.opposite (Fits.inverse (show Fits 1 (2:ℚ) by norm_num [Fits]))
    simpa only [one_div] using t.widen (show 1 ≤ L+1 by omega)
  refine Fin.addCases (motive:=fun j =>
    Fits (L+1) (Multiflow.AlgorithmArithmetic.InitialCentral.PhaseOne.extended B i j))
    (fun j => ?_) (fun j => ?_) j
  · simp only [Multiflow.AlgorithmArithmetic.InitialCentral.PhaseOne.extended,Fin.addCases_left]
    exact blocks_fits _ _ _ _ (fun t => hm t j) (fun _ => zero) (fun t => Fits.opposite (hm t j)) i
  · simp only [Multiflow.AlgorithmArithmetic.InitialCentral.PhaseOne.extended,Fin.addCases_right]
    exact blocks_fits _ _ _ _ (fun _ => by split <;> assumption) (fun _ => by split <;> assumption)
      (fun _ => by split <;> assumption) i

theorem extended_bits (A : SparseNewton.Entries m r) (L : ℕ)
    (mat : ∀ i j, Fits L (SparseNewton.matrix A i j)) (i : Fin (symDim m)) (j : Fin (r+m)) :
    Fits (L+1) (SparseNewton.matrix (SparseNewton.extendEntries A) i j) := by
  rw [SparseNewton.extend_matrix]
  exact extended_fits _ L mat i j

/-- A reset of the sign-repair solver's extended matrix and original anchor
has no dependence on prior fraction encodings, even after many iterations. -/
theorem phase_reset_bits (A : SparseNewton.Entries m r) (p : Fin m → ℚ) (K : ℚ)
    (L P T k : ℕ) (full : independent (SparseNewton.matrix A))
    (mat : ∀ i j, Fits L (SparseNewton.matrix A i j)) (hp : ∀ j, Fits P (p j)) (hK : Fits T K)
    (large : 16 ≤ K) (nonzero : 0 < Multiflow.AlgorithmArithmetic.InitialBox.l1 p)
    (z : Point (symDim m)) (nz : Near z) (small : z.μ ≤ 1)
    (feasible : Affine (SparseNewton.matrix (SparseNewton.extendEntries A))
      (Multiflow.AlgorithmArithmetic.InitialCentral.PhaseOne.swapped p K) z) (i : Fin (symDim m)) :
    let C := SparseNewton.matrix (SparseNewton.extendEntries A)
    let base := Multiflow.AlgorithmArithmetic.InitialCentral.PhaseOne.swapped p K
    let out := reset C base z k
    let H := resetBits (symDim m) (r+m) (L+1) (anchorBits m P T) (6*symDim m+1).size k
    Fits H (coordinates out.x i) ∧ Fits H (coordinates out.s i) := by
  have ind : independent (SparseNewton.matrix (SparseNewton.extendEntries A)) := by
    rw [SparseNewton.extend_matrix]
    exact Multiflow.AlgorithmArithmetic.InitialCentral.PhaseOne.extended_independent _ full
  exact reset_bits_of_near _ ind _ z (RepairRounding.swapped_box p K large nonzero) nz small feasible
    _ _ k (extended_bits A L mat) (fun j => (anchor_bits p K P T hp hK j).1)
    (fun j => (anchor_bits p K P T hp hK j).2) i


/-- Entrywise matrix heights follow from the stored sparse triples, including
repeated triples addressing the same matrix cell. -/
theorem sparse_matrix_fits (A : SparseNewton.Entries m r) (L : ℕ)
    (stored : ∀ z ∈ A, Fits L z.2.2) (i : Fin m) (j : Fin r) :
    Fits ((L+1)*A.length) (SparseNewton.matrix A i j) := by
  apply Fits.listSum _ _ L
  intro z hz
  split
  · exact stored z hz
  · exact (show Fits 0 (0:ℚ) by norm_num [Fits]).widen (Nat.zero_le _)

/-- Both reset projections run the same exact CG implementation on a dyadic
right-hand side. This bounds its dot products and scalar and vector updates
even before the final projected coordinates are stored. -/
theorem projection_step_trace (C : Columns (Fin m) r) (full : independent C)
    (v : Fin m → ℚ) (L P k t : ℕ) (mat : ∀ i j, Fits L (C i j))
    (box : ∀ j, |v j| ≤ (2:ℚ)^P) (within : t+1 ≤ r) :
    let a := dyadic k v
    let op := tableProduct (gramTable C)
    let state := Multiflow.AlgorithmArithmeticCG.TraceBits.run op (Vector.ofFn (C.transpose *ᵥ a)) t
    let B := Multiflow.AlgorithmArithmeticCG.TraceBits.traceBits r r (gramBits m r L (P+k+1))
    state.rho ≠ 0 → Multiflow.AlgorithmArithmeticCG.TraceBits.StepTrace op state B :=
  Multiflow.AlgorithmArithmeticCG.TraceBits.active_step_trace
    (gram_input C full _ L _ mat (rounded_fits k P v box)) within

end Multiflow.DoubleClique.RepairAffineRounding

import Multiflow.Optimization.Rounding.DoubleCliqueCachedRepairProjection
import Multiflow.Complexity.Rounding.DoubleCliqueRepairPhaseTrace

/-! Bounds for the rational projector actually built and reused by compact
sign repair. Each partial cache is an orthogonal projection onto a subset
of the original independent columns. Its size therefore follows from one
Gram system on those columns, independently of earlier cache encodings. -/

namespace Multiflow.DoubleClique.CachedRepairProjectionBits

open Matrix Finset
open Multiflow.AlgorithmArithmeticCG
open Multiflow.AlgorithmArithmetic.InitialCentral
open Multiflow.AlgorithmArithmetic.InitialBox.Projection (Columns Table independent coefficients foot normal_eq tableProduct)
open RepairNewtonBits (EntryFits VectorFits ScanTrace)
open private readTable apply_value residual residual_value addColumn columnList unitColumn column_value
  build build_projects from Multiflow.Optimization.Rounding.DoubleCliqueCachedRepairProjection
open private image image_fits from Multiflow.Optimization.Rounding.DoubleCliqueRepairAffineRounding
open private dotTrace sumFits from Multiflow.Complexity.Pricing.DoubleCliqueCGTraceBits

variable {m r : ℕ}

private def columns (A : SparseNewton.Entries m r) (js : List (Fin r)) : Columns (Fin m) js.length :=
  fun i k => SparseNewton.matrix A i (js.get k)

private theorem selected_independent (A : SparseNewton.Entries m r) (js : List (Fin r))
    (full : independent (SparseNewton.matrix A)) (nd : js.Nodup) : independent (columns A js) := by
  intro v hv
  let w (k : Fin r) := ∑ i : Fin js.length, if js.get i = k then v i else 0
  have lifted : SparseNewton.matrix A *ᵥ w = columns A js *ᵥ v := by
    funext i
    change (∑ j, SparseNewton.matrix A i j * ∑ k, if js.get k = j then v k else 0) = _
    simp only [Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    simp [columns,Matrix.mulVec,dotProduct]
  have zero := full w (lifted.trans hv)
  funext j
  have z := congrFun zero (js.get j)
  simpa only [w,nd.get_inj_iff,Finset.sum_ite_eq',Finset.mem_univ,if_true,Pi.zero_apply] using z

/-- The bound uses the original rank r for every intermediate cache. -/
def entryBits (m r L : ℕ) := (L+RepairAffineRounding.coefficientBits m r L 0+1)*r

private theorem coeff_mono (m i r L : ℕ) (h : i ≤ r) :
    RepairAffineRounding.coefficientBits m i L 0 ≤ RepairAffineRounding.coefficientBits m r L 0 := by
  unfold RepairAffineRounding.coefficientBits TraceBits.solutionBits RepairAffineRounding.gramBits
  gcongr
  exact Nat.size_le_size h

theorem cache_stored (A : SparseNewton.Entries m r) (js : List (Fin r)) (nd : js.Nodup)
    (len : js.length ≤ r) (full : independent (SparseNewton.matrix A))
    (L : ℕ) (mat : ∀ i j, Fits L (SparseNewton.matrix A i j)) (i j : Fin m) :
    Fits (entryBits m r L) (readTable (build A js).value i j) := by
  let x : Space m := Pi.single j 1
  have fits (k : Fin m) : Fits 0 (x k) := by
    by_cases eq : k=j
    · subst k; simp [x,Fits]
    · simp [x,Pi.single_eq_of_ne eq,Fits]
  let C := columns A js
  have ind := selected_independent A js full nd
  have h := image_fits C ind x L 0 (fun i j => mat i (js.get j)) fits i
  have eq := congrFun (CachedRepairProjection.build_action A js ind x) i
  rw [show x=Pi.single j 1 from rfl,mulVec_single_one] at eq
  change readTable (build A js).value i j = _ at eq
  rw [eq]
  apply h.widen
  unfold entryBits
  gcongr
  exact coeff_mono m _ r L len


abbrev TableFits (T : Table m) (a : ℕ) := ∀ i j, Fits a (readTable T i j)

private theorem set_sum (f : Fin m → ℚ) (S : Finset (Fin m)) (c : ℕ)
    (h : ∀ j, Fits c (f j)) : Fits ((c+1)*S.card) (∑ j ∈ S,f j) := by
  induction S using Finset.induction_on with
  | empty => norm_num [Fits]
  | insert j S hj ih =>
    simpa only [Finset.sum_insert hj,Finset.card_insert_of_not_mem hj,
      show (c+1)*(S.card+1) = c+(c+1)*S.card+1 by ring] using Fits.addends (h j) ih

/-- A row accumulates its coordinate products in a finite sum. This covers
every subset of terms, regardless of the order used by the finite sum. -/
structure DenseTrace (T : Table m) (v : Vec m) (a b : ℕ) : Prop where
  term : ∀ i j, Fits (a+b) (readTable T i j * coordinates v j)
  partialSum : ∀ i (S : Finset (Fin m)), Fits ((a+b+1)*m) (∑ j ∈ S,readTable T i j * coordinates v j)
  output : VectorFits (tableProduct T v).value ((a+b+1)*m)

theorem dense_trace (T : Table m) (v : Vec m) {a b : ℕ}
    (ht : TableFits T a) (hv : VectorFits v b) : DenseTrace T v a b := by
  have term (i j) := Fits.product (ht i j) (hv j)
  refine ⟨term,?_,?_⟩
  · intro i S
    apply (set_sum _ S _ (term i)).widen
    exact Nat.mul_le_mul_left _ (by simpa only [Fintype.card_fin] using S.card_le_univ)
  · intro i
    rw [apply_value]
    exact sumFits _ _ (term i)

def residualBits (m a b : ℕ) := b+(a+b+1)*m+1
def normBits (m W : ℕ) := (W+W+1)*m

/-- The exact registers written by the rank-one update, including partial
squared norms and both operands of each new table entry. -/
structure AddTrace (T : Table m) (c : Vec m) (a b : ℕ) : Prop where
  projection : DenseTrace T c a b
  residuals : VectorFits (residual T c) (residualBits m a b)
  squares : let W := residualBits m a b
    TraceBits.DotTrace (residual T c) (residual T c) ((3*W+1)*(m+1))
  norm : let W := residualBits m a b
    Fits (normBits m W) (dot (residual T c) (residual T c)).value
  scaled : ∀ j, let W := residualBits m a b
    Fits (W+normBits m W) (coordinates (residual T c) j / (dot (residual T c) (residual T c)).value)
  correction : ∀ i j, let W := residualBits m a b
    Fits (W+(W+normBits m W)) (coordinates (residual T c) i *
      (coordinates (residual T c) j / (dot (residual T c) (residual T c)).value))
  stored : let W := residualBits m a b
    TableFits (addColumn T c).value (a+(W+(W+normBits m W))+1)

theorem add_trace (T : Table m) (c : Vec m) {a b : ℕ} (ht : TableFits T a)
    (hc : VectorFits c b) : AddTrace T c a b := by
  let w := residual T c
  let W := residualBits m a b
  have dense := dense_trace T c ht hc
  have wf (j : Fin m) : Fits W (coordinates w j) := by
    have h := Fits.addends (hc j) (dense.output j).opposite
    simpa only [W,w,residualBits,residual,coordinates,Fin.getElem_fin,Vector.getElem_ofFn,sub_eq_add_neg] using h
  have nf : Fits (normBits m W) (dot w w).value := by
    rw [dot_value]
    exact sumFits _ _ (fun j => Fits.product (wf j) (wf j))
  have adjust (j) := Fits.quotient (wf j) nf
  have delta (i j) := Fits.product (wf i) (adjust j)
  refine ⟨dense,wf,dotTrace _ _ wf wf,nf,adjust,delta,?_⟩
  change TableFits (addColumn T c).value (a + (W+(W+normBits m W))+1)
  intro i j
  simpa only [addColumn,readTable,Fin.getElem_fin,Vector.getElem_ofFn,coordinates,w] using
    Fits.addends (ht i j) (delta i j)

private def unitVec (j : Fin r) : Vec r := Vector.ofFn fun k => if k=j then 1 else 0

/-- Each actual suffix cache and every operation in the very next update
use graph-polynomial heights. The previous cache enters only through the
selected original columns, not through a recursively accumulated budget. -/
theorem build_step_trace (A : SparseNewton.Entries m r) (j : Fin r) (js : List (Fin r))
    (nd : js.Nodup) (len : js.length ≤ r) (full : independent (SparseNewton.matrix A))
    (H : ℕ) (ha : EntryFits A H) :
    let L := (H+1)*A.length
    ScanTrace A (unitVec j) (RepairNewtonBits.scanBits r A.length H 0) ∧
      AddTrace (build A js).value (unitColumn A j).value (entryBits m r L) L := by
  let L := (H+1)*A.length
  have mat := RepairAffineRounding.sparse_matrix_fits A H ha
  have unit (k : Fin r) : Fits 0 (coordinates (unitVec j) k) := by
    simp only [unitVec,coordinates,Fin.getElem_fin,Vector.getElem_ofFn]
    split <;> norm_num [Fits]
  refine ⟨RepairNewtonBits.scan_trace A _ ha unit,add_trace _ _ (cache_stored A js nd len full L mat) ?_⟩
  intro i
  rw [column_value]
  exact mat i j

/-- The actual traversal starts at the list of all distinct column indices. -/
theorem prepare_step_trace (A : SparseNewton.Entries m r) (j : Fin r) (earlier js : List (Fin r))
    (visit : List.finRange r = earlier ++ j :: js)
    (full : independent (SparseNewton.matrix A)) (H : ℕ) (ha : EntryFits A H) :
    let L := (H+1)*A.length
    ScanTrace A (unitVec j) (RepairNewtonBits.scanBits r A.length H 0) ∧
      AddTrace (build A js).value (unitColumn A j).value (entryBits m r L) L := by
  have h := List.nodup_finRange r
  rw [visit] at h
  have size := congrArg List.length visit
  simp only [List.length_finRange,List.length_append,List.length_cons] at size
  exact build_step_trace A j js (List.nodup_cons.mp h.of_append_right).2 (by omega) full H ha


open private roundScaled roundScaled_eq from Multiflow.Optimization.Rounding.DoubleCliqueCachedRepairProjection
open private from_sizes from Multiflow.Complexity.Pricing.DoubleCliqueCGTraceBits

private theorem magnitude {x : ℚ} {b : ℕ} (hx : Fits b x) : |x| ≤ (2:ℚ)^b := by
  have n : |(x.num:ℚ)| ≤ (2:ℚ)^b := by exact_mod_cast hx.1
  have d : 1 ≤ (x.den:ℚ) := by exact_mod_cast x.den_pos
  rw [←x.num_div_den,abs_div,abs_of_nonneg (by positivity : 0 ≤ (x.den:ℚ))]
  exact (div_le_iff₀ (by positivity)).mpr (n.trans (le_mul_of_one_le_right (by positivity) d))

abbrev rounded (k : ℕ) (x : ℚ) := roundScaled (BitRounding.scale k) x

/-- The field value before taking the floor, the unreduced integer output
of the floor, and the rational returned after division by the grid scale. -/
structure RoundTrace (k : ℕ) (x : ℚ) (b : ℕ) : Prop where
  input : Fits b x
  scaled : Fits (b+k) (x*(BitRounding.scale k:ℚ))
  index : (BitRounding.index k x).natAbs ≤ 2^(b+k)
  quotient : Fits (b+k+1) (rounded k x)

theorem round_trace (k : ℕ) {x : ℚ} {b : ℕ} (hx : Fits b x) : RoundTrace k x b := by
  have scale : Fits k (BitRounding.scale k:ℚ) := by
    constructor
    · simp [BitRounding.scale]
    · simpa only [Rat.den_natCast] using (Nat.one_le_two_pow (n:=k))
  have mag := magnitude hx
  have idx := BitRounding.index_natAbs_le k (2^b) x (by exact_mod_cast mag)
  change (BitRounding.index k x).natAbs ≤ 2^b*2^k at idx
  rw [←pow_add] at idx
  obtain ⟨hn,hd⟩ := BitRounding.roundDown_bits k b x mag
  exact ⟨hx,Fits.product hx scale,idx,by
    rw [rounded,roundScaled_eq]
    exact from_sizes hn (hd.trans (by omega))⟩

abbrev resetVector (k : ℕ) (v anchor : Vec m) :=
  Vector.ofFn fun j : Fin m => rounded k (v[j]-anchor[j])

/-- A single coordinate reset first subtracts its anchor, then rounds on the
shared grid. Both dense matrix-vector multiplications use these rounded
vectors. The last three field operations write the new points. -/
structure ResetTrace (T : Table m) (base z : Point m) (k a B Z : ℕ) : Prop where
  primalRound : ∀ j : Fin m, RoundTrace k (z.x[j]-base.x[j]) (Z+B+1)
  dualRound : ∀ j : Fin m, RoundTrace k (z.s[j]-base.s[j]) (Z+B+1)
  primalProduct : DenseTrace T (resetVector k z.x base.x) a (Z+B+1+k+1)
  dualProduct : DenseTrace T (resetVector k z.s base.s) a (Z+B+1+k+1)
  residual : ∀ i, let U := Z+B+1+k+1
    let v := resetVector k z.x base.x
    Fits (U+(a+U+1)*m+1) (coordinates v i - coordinates (tableProduct T v).value i)
  result : let U := Z+B+1+k+1
    RepairNewtonBits.PointFits (CachedRepairProjection.resetWith T base z (BitRounding.scale k)).value
      (B+(U+(a+U+1)*m+1)+1)

theorem reset_trace (T : Table m) (base z : Point m) (k a B Z : ℕ)
    (ht : TableFits T a) (hb : RepairNewtonBits.PointFits base B) (hz : RepairNewtonBits.PointFits z Z) :
    ResetTrace T base z k a B Z := by
  let U := Z+B+1+k+1
  let vx := resetVector k z.x base.x
  let vs := resetVector k z.s base.s
  have input (x y : Vec m) (h1 : VectorFits x Z) (h2 : VectorFits y B) (j : Fin m) :
      RoundTrace k (x[j]-y[j]) (Z+B+1) := by
    apply round_trace
    simpa only [sub_eq_add_neg,coordinates] using Fits.addends (h1 j) (h2 j).opposite
  have px := input _ _ hz.primal hb.primal
  have ps := input _ _ hz.dual hb.dual
  have digits (x y : Vec m) (h : ∀ j : Fin m, RoundTrace k (x[j]-y[j]) (Z+B+1)) :
      VectorFits (resetVector k x y) U := by
    intro i
    simpa only [resetVector,coordinates,Fin.getElem_fin,Vector.getElem_ofFn] using (h i).quotient
  have xv := digits _ _ px
  have sx := dense_trace T vx ht xv
  have ss := dense_trace T vs ht (digits _ _ ps)
  have left (i : Fin m) : Fits (U+(a+U+1)*m+1)
      (coordinates vx i - coordinates (tableProduct T vx).value i) := by
    simpa only [sub_eq_add_neg] using Fits.addends (xv i) (sx.output i).opposite
  refine ⟨px,ps,sx,ss,left,?_⟩
  change RepairNewtonBits.PointFits _ (B+(U+(a+U+1)*m+1)+1)
  constructor
  · intro i
    change Fits _ ((Vector.ofFn (fun j : Fin m => base.x[j]+(vx[j]-(tableProduct T vx).value[j])))[i.val])
    rw [Vector.getElem_ofFn]
    exact Fits.addends (hb.primal i) (left i)
  · intro i
    change Fits _ ((Vector.ofFn (fun j : Fin m => base.s[j]+(tableProduct T vs).value[j]))[i.val])
    rw [Vector.getElem_ofFn]
    exact (Fits.addends (hb.dual i) (ss.output i)).widen (by omega)
  · exact hz.parameter.widen (by dsimp only [U]; omega)

/-- The cached implementation uses exactly this reset after each real sparse
Newton solve. No prior iterate's bit size is assumed. -/
theorem cached_prefix_reset (A : SparseNewton.Entries m r) (full : independent (SparseNewton.matrix A))
    (base : Point m) (near : Near base) (anchor : RepairRounding.AnchorBox base)
    (mu : base.μ=4/9) (a B : ℕ) (entries : EntryFits A a) (hb : RepairNewtonBits.PointFits base B)
    (ratio : ℚ) (j : ℕ) (live : j < Multiflow.AlgorithmArithmeticSparse.Newton.Schedule.steps m ratio) :
    let k := RepairRounding.gridBits m ratio
    let T := (CachedRepairProjection.prepare A).value
    let z := (CachedRepairProjection.runWith A T base (BitRounding.scale k) j).value
    let y := RepairNewtonBits.nextPoint A z (Multiflow.AlgorithmArithmeticSparse.Newton.Schedule.rate m)
    let N := Multiflow.AlgorithmArithmeticSparse.Newton.Schedule.steps m ratio
    let W := RepairNewtonBits.phaseInputBits m r A.length a B k N
    ResetTrace T base y k (entryBits m r ((a+1)*A.length)) B (RepairNewtonBits.readoutBits m r A.length W) := by
  dsimp only
  rw [CachedRepairProjection.run_value A full]
  apply reset_trace
  · apply cache_stored A _ (List.nodup_finRange _) (by simp) full _
    exact RepairAffineRounding.sparse_matrix_fits A a entries
  · exact hb
  · exact (RepairNewtonBits.pointAt_advance_trace A full base near anchor mu a B entries hb ratio j live).next

end Multiflow.DoubleClique.CachedRepairProjectionBits

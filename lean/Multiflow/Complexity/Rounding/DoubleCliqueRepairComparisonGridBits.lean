import Multiflow.Optimization.Rounding.DoubleCliqueRepairComparisonGrid
import Multiflow.Complexity.Rounding.DoubleCliqueCachedRepairProjectionBits

/-! The signed rounding implementation compares rational remainders with
stored binary powers. This records each operand, subtraction, reconstructed
integer, and the final division and shift, throughout the actual search. -/
namespace Multiflow.DoubleClique.RepairComparisonGridBits

open Multiflow.AlgorithmArithmeticCG
open Multiflow.AlgorithmArithmetic InitialCentral
open Multiflow.AlgorithmArithmeticSparse.Newton.Schedule (rate steps)
open RepairComparisonGrid (Grid setup roundCell width)
open RepairNewtonBits (PointFits)
open private powers powers_val descend from Multiflow.Optimization.Pricing.DoubleCliqueRawStepWork
open private signAnchor_fits from Multiflow.Complexity.Rounding.DoubleCliqueRepairPhaseTrace

private theorem natFits {v k : ℕ} (small : v≤2^k) : Fits k (v:ℚ) := by
  constructor
  · simpa using (show (v:ℤ) ≤ 2^k by exact_mod_cast small)
  · simpa using (Nat.one_le_two_pow (n:=k))

private theorem twoFits (k : ℕ) : Fits k ((2^k:ℕ):ℚ) := natFits le_rfl

private theorem minusFits {u v : ℚ} {U V : ℕ} (hu : Fits U u) (hv : Fits V v) :
    Fits (U+V+1) (u-v) := by simpa only [sub_eq_add_neg] using Fits.addends hu hv.opposite

/-- Every stored digit, including the new integer formed by each doubling
when building the shared table, is no larger than its top power. -/
theorem digits_fit (t : ℕ) : (powers t).1 = 2^t ∧ ∀ i ∈ (powers t).2, i < 2^t := by
  refine ⟨powers_val t,?_⟩
  induction t with
  | zero => simp [powers]
  | succ t ih =>
    simp only [powers,List.mem_cons,powers_val,pow_succ]
    rintro i (rfl|hi)
    · have := Nat.two_pow_pos t; omega
    · have := ih _ hi; omega

private theorem returned_lt (t : ℕ) (x : ℚ) : (descend (powers t).2 x).1 < 2^t := by
  induction t generalizing x with
  | zero => simp [powers,descend]
  | succ t ih =>
    simp only [powers,descend,powers_val,pow_succ]
    split <;> dsimp only
    · have := ih (x-((2^t:ℕ):ℚ)); omega
    · have := ih x; omega

/-- The branch and the recursive call are those performed by `descend`. A
taken digit forms both a new rational remainder and an integer sum on return. -/
def SearchFits (B : ℕ) : List ℕ → ℚ → Prop
  | [],x => Fits B x ∧ Fits B (0:ℚ)
  | t::ts,x => Fits B x ∧ Fits B (t:ℚ) ∧
    if (t:ℚ)≤x then
      Fits B (x-t) ∧ Fits B ((t+(descend ts (x-t)).1:ℕ):ℚ) ∧ SearchFits B ts (x-t)
    else SearchFits B ts x

private theorem search_fits (t : ℕ) (x : ℚ) (K B : ℕ) (hx : Fits K x)
    (cap : K+t*(t+2) ≤ B) : SearchFits B (powers t).2 x := by
  induction t generalizing x K with
  | zero =>
    simp only [Nat.zero_mul,Nat.add_zero] at cap
    exact ⟨hx.widen cap,(show Fits 0 (0:ℚ) by norm_num [Fits]).widen (Nat.zero_le _)⟩
  | succ t ih =>
    have slack : K+t+1+t*(t+2) ≤ B := by nlinarith only [cap]
    have room : t+1 ≤ B := by omega
    have reduced := minusFits hx (twoFits t)
    simp only [powers,powers_val,SearchFits]
    refine ⟨hx.widen (by omega),(twoFits t).widen (by omega),?_⟩
    split
    · have less := returned_lt t (x-((2^t:ℕ):ℚ))
      have mag : 2^t+(descend (powers t).2 (x-((2^t:ℕ):ℚ))).1 ≤ 2^(t+1) := by rw [pow_succ];omega
      exact ⟨reduced.widen (by omega),(natFits mag).widen room,ih _ _ reduced slack⟩
    · exact ih _ _ hx (by omega)

def cellBits (m k H : ℕ) :=
  let j := k+width m+1
  H+width m+1+k+j*(j+2)+j+k+width m+1

theorem cellBits_eq (m k H : ℕ) :
    let digits := k+width m+1
    cellBits m k H = H+digits*(digits+5) := by unfold cellBits; dsimp only; ring

/-- The input, integer shift and scale, intermediate shifted product,
all binary-search registers, returned integer, quotient and final grid value
share one bound polynomial in precision and input height. -/
structure CellTrace (m k : ℕ) (x : ℚ) (B : ℕ) : Prop where
  input : Fits B x
  shift : Fits B ((setup m k).value.shift:ℚ)
  scale : Fits B ((setup m k).value.scale:ℚ)
  translate : Fits B (x+(setup m k).value.shift)
  product : Fits B ((x+(setup m k).value.shift)*(setup m k).value.scale)
  search : let g := (setup m k).value; SearchFits B g.digits ((x+g.shift)*g.scale)
  integer : let g := (setup m k).value; Fits B ((descend g.digits ((x+g.shift)*g.scale)).1:ℚ)
  quotient : let g := (setup m k).value; Fits B (((descend g.digits ((x+g.shift)*g.scale)).1:ℚ)/g.scale)
  final : Fits B (roundCell (setup m k).value x).value

theorem cell_trace {H : ℕ} (m k : ℕ) (x : ℚ) (hx : Fits H x) : CellTrace m k x (cellBits m k H) := by
  let w := width m
  let j := k+w+1
  let g := (setup m k).value
  let z := (x+g.shift)*g.scale
  have offset : Fits w (g.shift:ℚ) := by simp only [g,setup,powers_val]; exact twoFits w
  have scale : Fits k (g.scale:ℚ) := by simp only [g,setup,powers_val]; exact twoFits k
  have sum := Fits.addends hx offset
  have mult := Fits.product sum scale
  have digit : Fits j ((descend g.digits z).1:ℚ) := natFits (returned_lt j z).le
  have frac := Fits.quotient digit scale
  have result := minusFits frac offset
  have cap : H+w+1+k+j*(j+2) ≤ cellBits m k H := by dsimp only [w,j,cellBits];omega
  refine ⟨hx.widen ?_,offset.widen ?_,scale.widen ?_,sum.widen ?_,mult.widen ?_,
    search_fits j z _ _ mult cap,digit.widen ?_,frac.widen ?_,result.widen ?_⟩ <;>
      dsimp only [w,j,cellBits] at * <;> omega

open Multiflow.AlgorithmArithmetic.InitialBox.Projection (Table independent)
open CachedRepairProjectionBits (DenseTrace TableFits)
open private RepairTrial.independent RepairTrial.base_l1 from Multiflow.Optimization.FlowRecovery.DoubleCliqueRepairTrial
open private swapped_near extended_independent from Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialPhaseOne

/-- The stored vectors read by the two dense products are assembled from the
actual comparison searches, including every coordinate. -/
def gridVector {m : ℕ} (g : Grid) (a b : Vec m) :=
  let cells := Vector.ofFn fun i : Fin m => roundCell g (a[i]-b[i])
  Vector.ofFn fun i : Fin m => cells[i].value

structure ResetTrace {m : ℕ} (T : Table m) (base z : Point m) (k B Z P : ℕ) : Prop where
  primal : ∀ i : Fin m, CellTrace m k (z.x[i]-base.x[i]) (cellBits m k (Z+B+1))
  dual : ∀ i : Fin m, CellTrace m k (z.s[i]-base.s[i]) (cellBits m k (Z+B+1))
  primalRead : DenseTrace T (gridVector (setup m k).value z.x base.x) P (cellBits m k (Z+B+1))
  dualRead : DenseTrace T (gridVector (setup m k).value z.s base.s) P (cellBits m k (Z+B+1))

theorem reset_trace {m : ℕ} (T : Table m) (base z : Point m) (k B Z P : ℕ)
    (cache : TableFits T P) (anchor : PointFits base B) (trial : PointFits z Z) :
    ResetTrace T base z k B Z P := by
  have row (a b : Vec m) (ha : RepairNewtonBits.VectorFits a Z) (hb : RepairNewtonBits.VectorFits b B)
      (i : Fin m) := cell_trace m k (a[i]-b[i]) (minusFits (ha i) (hb i))
  have scan (a b : Vec m) (ha : RepairNewtonBits.VectorFits a Z) (hb : RepairNewtonBits.VectorFits b B) :
      DenseTrace T (gridVector (setup m k).value a b) P (cellBits m k (Z+B+1)) := by
    apply CachedRepairProjectionBits.dense_trace T _ cache
    intro i
    simpa only [gridVector,coordinates,Fin.getElem_fin,Vector.getElem_ofFn] using (row a b ha hb i).final
  exact ⟨row _ _ trial.primal anchor.primal,row _ _ trial.dual anchor.dual,
    scan _ _ trial.primal anchor.primal,scan _ _ trial.dual anchor.dual⟩

/-- On a concrete compact sign-repair call, every grid search is reached
after its own sparse Newton advance. The input height is derived from the
actual query and the fixed anchor, with no iterate-width assumption. -/
theorem compact_reset_trace {n t : ℕ} {G : Network n t} (hn : 0<n) (f : Island.Pinned G)
    (Q : ℕ) (pos : 0<Q) (s : ℚ) (I : Finset (Fin (CompactTightSystem.colCount G)))
    (a : Fin (CompactTightSystem.colCount G) → ℚ) (j : ℕ)
    (live : j < steps (symDim (RepairTrial.count (CompactTightSystem.rowCount G) (CompactTightSystem.colCount G)))
      (RepairNewtonBits.signRatio (CompactTightSystem.rowCount G) (CompactTightSystem.colCount G) Q)) :
    let E := CompactTightSystem.rowCount G
    let d := CompactTightSystem.colCount G
    let m := RepairTrial.count E d
    let M := symDim m
    let A := RepairNewtonBits.signCells (SparseCoefficients.compact hn f).cells
    let q := RepairNewtonBits.signQuery Q s I a
    let base := RepairNewtonBits.signAnchor E q
    let ratio := RepairNewtonBits.signRatio E d Q
    let k := RepairRounding.gridBits M ratio
    let N := steps M ratio
    let B := RepairNewtonBits.signAnchorBits m (2*Q.size)
    let W := RepairNewtonBits.phaseInputBits M (d+m) A.length 1 B k N
    let Z := RepairNewtonBits.readoutBits M (d+m) A.length W
    let T := (CachedRepairProjection.prepare A).value
    let z := (RepairComparisonGrid.runWith A T (setup M k).value base (rate M) j).value
    let y := RepairNewtonBits.nextPoint A z (rate M)
    ResetTrace T base y k B Z (CachedRepairProjectionBits.entryBits M (d+m) (2*A.length)) := by
  let E := CompactTightSystem.rowCount G
  let d := CompactTightSystem.colCount G
  let m := RepairTrial.count E d
  let cells := (SparseCoefficients.compact hn f).cells
  let A := RepairNewtonBits.signCells cells
  let q := RepairNewtonBits.signQuery Q s I a
  let base := RepairNewtonBits.signAnchor E q
  let ratio := RepairNewtonBits.signRatio E d Q
  have box (i) := (RepairNewtonBits.signQuery_bits Q pos s I a i).1
  have hq := fun i => (RepairNewtonBits.signQuery_bits Q pos s I a i).2
  have hb := signAnchor_fits E q _ hq
  have full : independent (SparseNewton.matrix A) := by
    rw [show SparseNewton.matrix A = _ from SparseNewton.extend_matrix _]
    apply extended_independent
    rw [RepairTrial.inequalities_matrix]
    exact RepairTrial.independent _
  have nz : 0<InitialBox.l1 (RepairWithAuxiliary.base E q) :=
    lt_of_lt_of_le (by norm_num) (RepairTrial.base_l1 (E:=E) q box).1
  have same := RepairComparisonGrid.run_value A full base (swapped_near _ 16 (by norm_num) nz)
    (RepairRounding.swapped_box _ 16 (by norm_num) nz) rfl ratio j live.le
  dsimp only
  rw [same]
  apply reset_trace
  · apply CachedRepairProjectionBits.cache_stored _ _ (List.nodup_finRange _) (by simp) full _
    exact RepairAffineRounding.sparse_matrix_fits A 1 (RepairNewtonBits.compact_phase_entries hn f)
  · exact hb
  · exact (RepairNewtonBits.compact_sign_newton_trace hn f Q pos s I a j live).next

end Multiflow.DoubleClique.RepairComparisonGridBits

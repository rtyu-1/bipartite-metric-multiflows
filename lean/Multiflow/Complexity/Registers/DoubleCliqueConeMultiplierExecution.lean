import Multiflow.Complexity.Registers.DoubleCliqueBlockEstimateExecution
import Multiflow.Complexity.Rounding.DoubleCliqueMultiplierSearchExecution
import Multiflow.Optimization.SupportReduction.DoubleCliqueConeInputRegisters
import Multiflow.Complexity.Registers.DoubleCliqueInputPolynomial

/-! Join the two Euclidean block estimates at each actually chosen search
origin. The final origin supplies the multiplier used by the same pivot. -/
namespace Multiflow.DoubleClique.ConeMultiplierExecution

open Multiflow.Algorithm.ArithmeticDivision Multiflow.Algorithm.ArithmeticCone
open CapacityRays CapacityDecompositionBits
open private slopeTable slope_get from Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticFastRawDirection
open private entries entries_ofFn from Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticFastMultiplier
open private initial check_initial from Multiflow.Optimization.Pricing.DoubleCliqueSparseGeneral

variable {p q n m : ℕ} {a : Fin p → ℕ}

private abbrev precision (p q : ℕ) :=
  FastMultiplier.precision p (MultiplierSearchExecution.depthRun q).value

private def side (small : ∀i,a i<q) (b : DyadicCache.Block a q)
    (lo : ℕ) (o : DyadicCache.Origin a q lo) :=
  BlockEstimateExecution.replay small (MultiplierSearchExecution.cutoff q p) (precision p q)
    (Nat.sub_le ..) b lo o

private def readSide (t : BlockEstimateExecution.Trace) : List ℚ :=
  (t.observations ++ t.writes) ++ [t.value]

private theorem side_observed (small : ∀i,a i<q) (b : DyadicCache.Block a q)
    (lo : ℕ) (o : DyadicCache.Origin a q lo) (x : ℚ) (mem : x ∈ readSide (side small b lo o)) :
    FastFloorBits.AtBlock small (MultiplierSearchExecution.cutoff q p) (precision p q)
      (Nat.sub_le ..) b o x := by
  rcases List.mem_append.mp mem with earlier | last
  · rcases List.mem_append.mp earlier with obs | written
    · exact BlockEstimateExecution.observed small _ _ _ b lo o x obs
    · exact BlockEstimateExecution.writes_observed small _ _ _ b lo o x written
  · obtain rfl := List.mem_singleton.mp last
    change FastFloorBits.AtBlock small (MultiplierSearchExecution.cutoff q p) (precision p q)
      (Nat.sub_le ..) b o (BlockEstimateExecution.replay small _ _ _ b lo o).value
    rw [BlockEstimateExecution.replay_value]
    exact .comparison

def registers (a : Fin p → ℕ) (small : ∀i,a i<q) : List ℚ :=
  (MultiplierSearchExecution.actual a small).2.flatMap fun v =>
    readSide (side small v.block v.start.1 v.start.2) ++
    readSide (side small v.block (v.start.1+v.block.len) v.rightOrigin)

theorem observed (a : Fin p → ℕ) (small : ∀i,a i<q) (x : ℚ)
    (mem : x ∈ registers a small) : FastFloorBits.AtMultiplier q a small x := by
  obtain ⟨v,reached,sideMem⟩ := List.mem_flatMap.mp mem
  have block := MultiplierSearchExecution.actual_block a small v reached
  rcases List.mem_append.mp sideMem with left | right
  · exact ⟨v.block,block,v.start.1,v.start.2,side_observed small _ _ _ x left⟩
  · exact ⟨v.block,block,v.start.1+v.block.len,v.rightOrigin,side_observed small _ _ _ x right⟩

/-- The comparison consumes the two replayed values. Its two estimator
charges pay for their field writes and the remaining integer work. -/
theorem visit_spec (a : Fin p → ℕ) (small : ∀i,a i<q) (v : MultiplierSearchExecution.Visit a q)
    (reached : v ∈ (MultiplierSearchExecution.actual a small).2) :
    let l := side small v.block v.start.1 v.start.2
    let r := side small v.block (v.start.1+v.block.len) v.rightOrigin
    l.value=v.left.value ∧ r.value=v.right.value ∧
      l.writes.length+l.otherOps=v.left.ops ∧ r.writes.length+r.otherOps=v.right.ops := by
  obtain ⟨left,right⟩ := MultiplierSearchExecution.actual_reports a small v reached
  dsimp only
  rw [left,right]
  exact ⟨BlockEstimateExecution.replay_value .., BlockEstimateExecution.replay_value ..,
    BlockEstimateExecution.replay_charge .., BlockEstimateExecution.replay_charge ..⟩

private def digits (f : Frame p) (P : ShortPool.Pool f) (large : 1<f.d) :=
  List.ofFn fun j => ((P.select large).first.digits j).toNat

private abbrev orderAt (f : Frame p) (P : ShortPool.Pool f) (large : 1<f.d) :=
  reduceOrder f.d (digits f P large)

private abbrev slopes (f : Frame p) (P : ShortPool.Pool f) (large : 1<f.d) :=
  slopeTable (orderAt f P large).slopes

private theorem order_spec (f : Frame p) (P : ShortPool.Pool f) (large : 1<f.d) :
    2≤(orderAt f P large).modulus ∧ ∀i,slopes f P large i<(orderAt f P large).modulus := by
  let e := (P.select large).first
  have small : ∀x∈digits f P large,x<f.d := by
    intro x mem
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mem
    have hj := e.short j
    change (e.digits j).toNat<f.d
    omega
  have live : ∃x∈digits f P large,x≠0 := by
    obtain ⟨j,hj⟩ := (P.select large).live
    refine ⟨(e.digits j).toNat,List.mem_ofFn.mpr ⟨j,rfl⟩,?_⟩
    change 0<e.digits j at hj
    omega
  have h := reduceOrder_spec f.positive (digits f P large) small live
  refine ⟨h.2.2.2.1,fun i => ?_⟩
  change slopeTable (orderAt f P large).slopes i < _
  rw [slope_get]
  exact h.2.2.2.2.1 _ (List.get_mem _ i)

/-- The returned multiplier is the one which sets the pivot weights. -/
theorem pivot_value (f : Frame p) (P : ShortPool.Pool f) (large : 1<f.d) :
    (MultiplierSearchExecution.actual (slopes f P large) (order_spec f P large).2).1.1 =
      (ShortCone.weights (P.select large).first (P.select large).live).t :=
  (MultiplierSearchExecution.actual_run (slopes f P large) (order_spec f P large).2
    (order_spec f P large).1).1.symm

def pivotRegisters (f : Frame p) (P : ShortPool.Pool f) (large : 1<f.d) : List ℚ :=
  registers (slopes f P large) (order_spec f P large).2

theorem pivot_observed (f : Frame p) (P : ShortPool.Pool f) (large : 1<f.d)
    (x : ℚ) (mem : x∈pivotRegisters f P large) : FastFloorBits.AtPivot f P large x := by
  unfold FastFloorBits.AtPivot
  dsimp only
  rw [entries_ofFn]
  exact ⟨(order_spec f P large).2,observed _ _ x mem⟩

/-- Original-input polynomial for the field registers inside both block
estimates at every visited dyadic comparison of every reached cone pivot. -/
theorem original :
    ∃ C k : ℕ, ∀ {n m : ℕ} (G : Network n m) (hn : 0<n) (hm : 0<m) (c d : Fin G.nE → ℕ)
      (even : InnerEuler G d), (d=c ∨ d=StrongSparseSpectrum.doubledTable (G:=G) c) →
      let cert := RoundedOriginalSolver.certificate hn hm d
      let a := initial G cert.val
      let S := (SparseCapacityReduction.prepareCone d even a (check_initial G d cert.val cert.property)).setup.value
      ∀ {f b P}, Visit S f b P → ∀ large : 1<f.d, ∀ x∈pivotRegisters f P large,
        InputPolynomial.numdenWidth x≤C*(InputPolynomial.input G c)^k := by
  obtain ⟨C,k,bounded⟩ := ConeInputRegisters.original_pivots
  refine ⟨C,k,?_⟩
  intro n m G hn hm c d even mode
  dsimp only
  intro f b P reached large x mem
  exact bounded G hn hm c d even x mode
    ⟨f,b,P,reached,large,.multiplier (pivot_observed f P large x mem)⟩

end Multiflow.DoubleClique.ConeMultiplierExecution

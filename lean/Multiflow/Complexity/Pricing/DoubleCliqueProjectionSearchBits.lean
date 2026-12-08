import Multiflow.Complexity.Pricing.DoubleCliqueProjectionLayerBits
import Multiflow.Complexity.Pricing.DoubleCliqueProjectionQueryBits
import Multiflow.Complexity.Pricing.DoubleCliqueProjectionRoundBits
import Multiflow.Algorithm.Recursion.DoubleCliqueStrongSparseSpectrum

/-! A single input-size bound for the original price search, with the rounded
oracle: the lists recorded here are the actual lists used by that search.
In the quarter-grid solver, the bound is expressed using the capacities
before they are doubled. -/
namespace Multiflow.DoubleClique.ProjectionSearchBits

open CapacityRays RawPriceProgress RawPriceLoop RawPriceProjection
open OptimizedPricing ProjectionGramBits ProjectionLayerBits ProjectionQueryBits
open Multiflow.AlgorithmArithmeticCG (Fits ZVec castVec)
open private frame applyFrame Decomp Decomp.residual from Multiflow.Complexity.Pricing.DoubleCliqueRawPriceProjection
open private Multiflow.DoubleClique.RawStepWork.rows_spec from Multiflow.Optimization.Pricing.DoubleCliqueRawStepWork
variable {n m : ℕ} {G : Network n m}

def sites (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :=
  ProjectionExecution.visited c (PhysicalPricing.allowance G)
    (fun b _ => RoundedGridReply.reply hn hm b)

theorem count_sites (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    (sites hn hm c).length = (RoundedGridReply.original hn hm c).2.1 :=
  ProjectionExecution.visited_length .. 

/-- The actual operands observed when normalizing a residual, constructing a
query, and testing the direction of a physical path or slack column. -/
def DirectionBounds {c : Fin G.nE → ℕ} {rs : List (Ray G)} (A H : ℕ) :
    Direction G c rs → Prop
  | .zero .. => True
  | .move old _ u a .. =>
      Fits A a ∧ (∀ e, Fits (A+A) (u e)) ∧
      (∀ e : Fin G.nE,
        (RawProjectionBits.movingTrace old u H e).1 = (query old u H e).1 ∧
        ∀ z ∈ (RawProjectionBits.movingTrace old u H e).2,
          Fits (RawProjectionBits.queryBits G.nE H rs.length (A+A)) z) ∧
      (∀ r : Ray G, ∀ s : Finset (Fin G.nE),
        Fits (((A+A)+2)*s.card) (∑ e ∈ s, u e*r.column e))

private theorem direction_bounds {c : Fin G.nE → ℕ} {rs : List (Ray G)}
    (dir : Direction G c rs) (A H : ℕ) (h : RawProjectionBits.NormalizedFits A dir) :
    DirectionBounds A H dir := by
  cases dir with
  | zero => trivial
  | move old same u a pos dec orth unit norm =>
    change Fits A a ∧ ∀ e, Fits (A+A) (u e) at h
    have eq : old.length = rs.length := by simp [←same]
    refine ⟨h.1,h.2,fun e => ⟨?_,?_⟩,fun r => (RawProjectionBits.choose_dot_fits u r _ h.2).2.1⟩
    · rw [RawProjectionBits.movingTrace_value, (RawStepWork.moving_spec old u H).1]
    · rw [←eq]
      exact RawProjectionBits.movingTrace_fits old u H _ e (h.2 e)

structure RoundBounds (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) (a : ProjectionExecution.Visit G)
    (L : ℕ) : Prop where
  rebuild : ConstructionBounds a.rays (layerBits G.nE (projectionBits G.nE L))
  project : ApplicationBounds (frame a.rays).1 (fun e => (c e : ℚ))
    (layerBits G.nE (projectionBits G.nE L))
  direction : DirectionBounds (projectionBits G.nE L) (PhysicalPricing.allowance G)
    (RawPriceProjection.direction c a.rays)
  reply : ReplyBits hn hm (queryAt c a.rays)
  scan :
    let b := queryAt c a.rays
    let p := RoundedGridReply.reply hn hm b
    let D := (GridArcs.denominator G).size
    let B := (cap G).size
    (∀ part, part.Sublist p.paths → ∀ e, Fits (D+B) (RawPaths.loadUnits part e : ℚ)) ∧
      (∀ z ∈ pool b p.den p.paths, Fits (B+(D+B+D)+2) z.2)

theorem reached_round (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ)
    (L : ℕ) (hL : 1 ≤ L) (hc : ∀ e, c e ≤ 2^L)
    (a : ProjectionExecution.Visit G) (ha : a ∈ sites hn hm c) : RoundBounds hn hm c a L := by
  let oracle : Oracle G (PhysicalPricing.allowance G) := fun b _ => RoundedGridReply.reply hn hm b
  have layers := visited_layer_bounds c _ oracle L hL hc a ha
  let u : ZVec G.nE := fun e => (c e : ℤ)
  have hu (e) : |u e| ≤ (2:ℤ)^L := by simpa [u] using (show (c e : ℤ) ≤ (2:ℤ)^L by exact_mod_cast hc e)
  have eq : castVec u = (fun e => (c e : ℚ)) := by funext e; simp [castVec,u]
  have residual := (frame_apply_fits a.rays a.independent u L hu).2
  rw [eq] at residual
  refine ⟨layers.1,layers.2, direction_bounds _ _ _ (RawProjectionBits.direction_fits c _ residual),
    at_projected_query hn hm c a.rays a.dimension, ?_⟩
  let b := queryAt c a.rays
  let p := RoundedGridReply.reply hn hm b
  let K := GridArcs.denominator G
  have legal := queryAt_legal c a.rays a.dimension
  have top := upper_le b legal
  have caps (e) : b e ≤ 2^(cap G).size :=
    (BoundedQuery.le_upper b e).trans ((by omega : BoundedQuery.upper b ≤ cap G).trans (Nat.lt_size_self _).le)
  have den : p.den = K := (RoundedGridReply.reply_spec hn hm b).2.1
  have small : p.den ≤ 2^K.size := den ▸ (Nat.lt_size_self K).le
  have pos : 0 < p.den := den ▸ GridArcs.denominator_pos G
  have scan := (RawProjectionBits.choose_amounts_fits pos small caps p.valid).2
  rw [(Multiflow.DoubleClique.RawStepWork.rows_spec b p.den p.paths).1] at scan
  exact ⟨fun part sub e => RawProjectionBits.partial_load_fits pos small caps p.valid sub e,scan⟩

private theorem input_bound (c : Fin G.nE → ℕ) (e : Fin G.nE) :
    c e ≤ 2^(PathBitSize.capacityBits c) := by
  have h := Finset.single_le_sum (s:=Finset.univ) (f:=fun j => 1+(c j).size)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
  have bound : (c e).size ≤ PathBitSize.capacityBits c := by
    exact (Nat.le_add_left _ _).trans h
  exact (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) bound)

/-- For every priced round on the doubled capacities of the quarter-grid
algorithm, one starting bit budget from the undoubled input suffices. -/
theorem general_search (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ) :
    let d := StrongSparseSpectrum.doubledTable (G:=G) c
    let L := PathBitSize.capacityBits c + 1
    (sites hn hm d).length = (RoundedGridReply.original hn hm d).2.1 ∧
      ∀ a ∈ sites hn hm d, RoundBounds hn hm d a L := by
  dsimp only
  refine ⟨count_sites ..,reached_round hn hm _ _ (by omega) ?_⟩
  intro e
  rw [StrongSparseSpectrum.doubledTable_eq, doubleCapacity, pow_succ, Nat.mul_comm]
  exact Nat.mul_le_mul_right 2 (input_bound c e)

end Multiflow.DoubleClique.ProjectionSearchBits

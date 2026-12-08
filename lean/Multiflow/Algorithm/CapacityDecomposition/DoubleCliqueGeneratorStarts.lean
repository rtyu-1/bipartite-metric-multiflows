import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueStockLaneOrigins
import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueGeneratorChannels

/-! The aggregated rational channel flow of the original generator tails
satisfies both marginals in the full-lane cancellation bound. -/
namespace Multiflow.DoubleClique.GeneratorChannels
open StockLanes StockLaneOrigins GeneratorAssembly SparseTurns SparseTurns.SwitchGraph
open private owner_port from Multiflow.Optimization.Pricing.DoubleCliqueOptimizedSize
variable {n m : ℕ} (G : Network n m)

private theorem group (D : ℕ) (ps : Counts G)
    (byCell : Axis G → LaneCount.Port G (LaneClass.count n m)) (byLane : StockLanes.Record G → Key G)
    (same : ∀ r ∈ lanes G ps, byCell (key G r) = (byLane r).swap) (a : LaneCount.Port G (LaneClass.count n m)) :
    LaneCount.groupBy byCell (flow G D ps) a =
    ((((lanes G ps).map (fun z => if byLane z = a.swap then z.units else 0)).sum : ℕ) : ℚ)/D := by
  let f := fun i : Axis G => if byCell i = a then (1:ℕ) else 0
  have fact := numerator_work G ps f
  simp only [f,ite_mul,one_mul,zero_mul,Nat.cast_id] at fact
  have eq : (∑ i, if byCell i = a then numerator G ps i else 0) =
      ((lanes G ps).map (fun z => if byLane z = a.swap then z.units else 0)).sum := by
    rw [fact]
    apply congrArg List.sum
    apply List.map_congr_left
    intro r mem
    have hit : (byLane r).swap = a ↔ byLane r = a.swap :=
      ⟨fun h => congrArg Prod.swap h, fun h => congrArg Prod.swap h⟩
    simp only [same r mem,hit]
  rw [←eq,Nat.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : byCell i = a <;> simp [h,flow]

theorem source_group (D : ℕ) (ps : Counts G) (a : LaneCount.Port G (LaneClass.count n m)) :
    LaneCount.groupBy (LaneCount.source G) (flow G D ps) a =
      (outgoing G (lanes G ps) a.swap : ℚ)/D := by
  apply group G D ps (LaneCount.source G) PhysicalLane.source _ a
  intro r mem
  have h := (StockLanes.sites G ps r mem).2
  refine Prod.ext ?_ rfl
  simpa only [key,LaneCount.source,PhysicalLane.record,owner_port] using h

theorem target_group (D : ℕ) (ps : Counts G) (a : LaneCount.Port G (LaneClass.count n m)) :
    LaneCount.groupBy (LaneCount.target G) (flow G D ps) a =
      (incoming G (lanes G ps) a.swap : ℚ)/D := by
  apply group G D ps (LaneCount.target G) PhysicalLane.target _ a
  intro r mem
  have h := (StockLanes.sites G ps r mem).1
  refine Prod.ext ?_ (StockLanes.classes G ps r mem).symm
  cases hr : r.reverse <;> simpa [LaneCount.target,key,PhysicalLane.record,owner_port,hr] using h

/-- All unpaired integer starts in the actual compact channel table are
charged to a physical edge/class or a tail record. -/
theorem tail_starts (D : ℕ) (pos : 0<D) (ps : Counts G) (term : Fin G.nV → Bool)
    (fixed : ∀ v, term v=true ↔ ∃ t, G.terminal t=v) :
    (∑ a, LaneCount.starts term (flow G D (ReserveCore.tails D ps)) a) ≤
      2*LaneClass.count n m*G.nE+ps.length := by
  simpa only [ReserveCore.tails,List.length_map] using
    StockLaneOrigins.total_starts G (ReserveCore.tails D ps) D pos (tails_small G D pos ps)
      term fixed _ (flow_nonnegative G D _) (source_group G D _) (target_group G D _)

/-- Original generator size after selecting the retained full-lane shortcuts,
with the capacities and channel table computed directly from the input
numerators. No terminal-origin, conservation, or rounded-load premises. -/
theorem reduced_count (D : ℕ) (pos : 0<D) (ps : Counts G) (parity : Fin G.nE → Fin 2)
    (term : Fin G.nV → Bool) (fixed : ∀ v, term v=true ↔ ∃ t, G.terminal t=v)
    (keep : (a : LaneCount.Port G (LaneClass.count n m)) →
      Fin (LaneCount.starts term (flow G D (ReserveCore.tails D ps)) a) → Bool) :
    LaneCount.reducedEdgeCount (ReserveCore.core D ps parity) term
      (flow G D (ReserveCore.tails D ps)) keep ≤ (4*LaneClass.count n m+1)*G.nE+ps.length := by
  let f := flow G D (ReserveCore.tails D ps)
  have left : (∑ e, LaneCount.shared (ReserveCore.core D ps parity) f e) ≤
      (2*LaneClass.count n m+1)*G.nE := by
    calc
      _ ≤ ∑ _e : Fin G.nE, (2*LaneClass.count n m+1) := Finset.sum_le_sum fun e _ => by
        rw [←shared_eq]
        exact shared_le G D pos ps parity e
      _ = _ := by simp [Nat.mul_comm]
  have right := Finset.sum_le_sum (s:=Finset.univ) (fun a _ =>
    (List.length_filter_le (keep a) _).trans_eq List.length_finRange)
  exact (Nat.add_le_add left (right.trans (tail_starts G D pos ps term fixed))).trans_eq (by ring)

/-- The path rays of a lattice-descent generator already provide the
required support bound, for every choice of shortcut retention flags. -/
theorem piece_reduced_count {l : Fin G.nE → ℝ} (g : GeneratorCore.Piece G l)
    (keep : (a : LaneCount.Port G (LaneClass.count n m)) → Fin
      (LaneCount.starts (OptimizedPricing.SparseNewton.fixed G)
        (flow G g.den (ReserveCore.tails g.den g.paths)) a) → Bool) :
    LaneCount.reducedEdgeCount (ReserveCore.core g.den g.paths g.parity) (OptimizedPricing.SparseNewton.fixed G)
      (flow G g.den (ReserveCore.tails g.den g.paths)) keep ≤ (4*LaneClass.count n m+2)*G.nE := by
  have size : g.paths.length ≤ G.nE := by
    simpa [GeneratorCore.Piece.paths,GeneratorCore.counts] using
      (CapacityRays.stock_count g.rays).trans g.sparse
  have h := reduced_count G g.den (GeneratorCore.commonDen_pos _) g.paths g.parity
    (OptimizedPricing.SparseNewton.fixed G) (by intro v; simp [OptimizedPricing.SparseNewton.fixed]) keep
  exact h.trans ((Nat.add_le_add_left size _).trans_eq (by ring))

end Multiflow.DoubleClique.GeneratorChannels

import Multiflow.Complexity.Registers.DoubleCliqueRecursiveRegisterScope

/-! Price operands reached from the connected-leaf callback or from an
unsuccessful fork trial, with one vertex-and-edge envelope for the entire
generator root. The graph arguments are the ones physically supplied to
each rounded report. -/
namespace Multiflow.DoubleClique.OptimizedPricing.RecursivePriceScope
open Multiflow.AlgorithmArithmeticSparse Island SparseNewton RecursiveRoundedPriceBits
variable {n m a b : ℕ} {G : Network n m}

structure Price (S : ℕ) (H : Network n m) (hn : 0<n) (hm : 0<m) (z : Fin H.nE→ℕ) : Prop where
  space : physical H≤S
  report : ReportTrace H hn hm z

theorem Price.encoding {S : ℕ} {H : Network n m} {hn : 0<n} {hm : 0<m} {z : Fin H.nE→ℕ}
    (price : Price S H hn hm z) : graphBits H≤stateBits S ∧ dim H≤lifted S :=
  ⟨state_le price.space, (by
    unfold dim QueryBudget.graphSize at *
    nlinarith : dim H≤QueryBudget.graphSize H).trans (lift_le price.space)⟩

/-- Apply the common CG register bound to the Newton call seen in this
particular probe. Its label may depend on all preceding fork choices. -/
abbrev Price.cg {S : ℕ} {H : Network n m} {hn : 0<n} {hm : 0<m} {z : Fin H.nE→ℕ}
    (price : Price S H hn hm z) {x q : Multiflow.AlgorithmArithmeticSparse.Vec (dim H)}
    (call : NewtonCall H z x q) (k : ℕ) (hk : k+1≤dim H) :=
  cg_registers_of_report price.space hn hm z price.report call k hk

abbrev Price.sparse {S : ℕ} {H : Network n m} {hn : 0<n} {hm : 0<m} {z : Fin H.nE→ℕ}
    (price : Price S H hn hm z) {x q : Multiflow.AlgorithmArithmeticSparse.Vec (dim H)}
    (call : NewtonCall H z x q) (k : ℕ) (hk : k≤dim H)
    (r : Constraint (dim H)) (hr : r∈rows H) (u t : ℕ) (j : Fin (dim H)) :=
  sparse_root_registers_of_report price.space hn hm z price.report call k hk r hr u t j

private theorem baseline (N : ℕ) : 60*N+4≤leafSpace N := by
  unfold leafSpace beforeSquare; omega

theorem scanned_fork {N : ℕ} {c : Fin G.nE→ℕ} (frame : Frame N G c) {J H : Network n m}
    {z : Fin J.nE→ℕ} {d : Fin H.nE→ℕ} (ceiling : ForkTagPotential.size J z≤1+G.nV+11*G.nE)
    (trial : ForkPhaseWork.Within J.nV (J.nE+∑j,z j) H d) (hn : 0<n) (hm : 0<m) :
    Price (leafSpace N) H hn hm d :=
  ⟨(fork_room frame ceiling trial).trans ((Nat.le_add_right ..).trans (baseline N)),unit_query H hn hm d trial.unit⟩

structure DirectPrices (N : ℕ) (G : Network n m) (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) : Prop where
  base : Price (leafSpace N) G hn hm c
  edge : ∀e,Price (leafSpace N) G hn hm (EdgePriceQuery.probe c e)
  batch : ∀U,Price (leafSpace N) G hn hm (BatchPriceQuery.probe c U)
  corner : ∀e r b flag,Price (leafSpace N) (tagNetwork e r b) hn hm (cornerCapacity c e flag)
  anchor : ∀a : AnchorQuery.Anchor G,Price (leafSpace N) (AnchorQuery.network G [a]) hn hm (AnchorQuery.capacity c [a])
  bank : ∀e side flag v t,Price (leafSpace N) (GateQuery.contract G v t) hn hm (BridgeRouting.bankCapacity (G:=G) c e side flag)

/-- Each call on the current graph, including failed tests and an
empty positive batch. The two altered topologies retain their own
capacity vector in the result. -/
theorem direct_prices {N : ℕ} (room : physical G≤60*N) (hn : 0<n) (hm : 0<m)
    (c : Fin G.nE→ℕ) (unit : ∀i,c i≤1) : DirectPrices N G hn hm c := by
  have big := baseline N
  have inside : physical G≤leafSpace N := by omega
  refine ⟨⟨inside,unit_query G hn hm c unit⟩,fun e => ⟨inside,edge_query hn hm c unit e⟩,
    fun U => ⟨inside,batch_query hn hm c unit U⟩,fun e r b flag => ⟨?_,corner_query hn hm c unit e r b flag⟩,
    fun a => ⟨?_,anchor_query hn hm c unit a⟩,fun e side flag v t => ⟨?_,bank_query hn hm c unit e side flag v t⟩⟩
  · rw [corner_room]; omega
  · rw [anchor_room]; omega
  · exact inside

/-- The score passed into the release connected-leaf callback implies
every edge, batch, corner, site and contracted-shore query bound. -/
theorem connected_prices {N : ℕ} {c : Fin G.nE→ℕ} (frame : Frame N G c) (unit : ∀i,c i≤1)
    {J : Network n m} {z : Fin J.nE→ℕ} {base : ℕ} (data : LiveCore.FrozenInput J z base)
    (cheaper : BridgeMassOrder.score J z≤BridgeMassOrder.score G c) (hn : 0<n) (hm : 0<m) :
    DirectPrices N J hn hm z :=
  direct_prices (connected_room frame unit data cheaper) hn hm z data.normal.1

set_option maxHeartbeats 1400000 in
/-- The compact active-terminal table read by the empty-leaf bridge solve.
Its unused isolated terminals do not accumulate down the recursion. -/
theorem active_prices {N : ℕ} {c : Fin G.nE→ℕ} (frame : Frame N G c) (unit : ∀i,c i≤1)
    {J : Network n m} {z : Fin J.nE→ℕ} {base : ℕ} (data : LiveCore.FrozenInput J z base)
    (cheaper : BridgeMassOrder.score J z≤BridgeMassOrder.score G c) (hn : 3≤n) (hm : 3≤m) :
    let T := (ActiveTerminals.prepare J 3 3).value
    let hr : 0<T.red := by have := (ActiveTerminals.part_bounds J 3 3).1; change 0<(ActiveTerminals.prepare J 3 3).value.red; omega
    let hb : 0<T.blue := by have := (ActiveTerminals.part_bounds J 3 3).2; change 0<(ActiveTerminals.prepare J 3 3).value.blue; omega
    Price (leafSpace N) T.graph hr hb z ∧ ∀ e side flag v t,
      Price (leafSpace N) (GateQuery.contract T.graph v t) hr hb (BridgeRouting.bankCapacity (G:=T.graph) z e side flag) := by
  let T := (ActiveTerminals.prepare J 3 3).value
  have reduced := active_room (G:=J) 3 3
  have root := connected_room frame unit data cheaper
  have room : physical T.graph≤leafSpace N := by
    unfold physical at root
    unfold leafSpace beforeSquare
    change physical T.graph≤_ at reduced
    omega
  dsimp only
  exact ⟨⟨room,unit_query T.graph _ _ z data.normal.1⟩,
    fun e side flag v t => ⟨room,bank_query (G:=T.graph) _ _ z data.normal.1 e side flag v t⟩⟩

/-- The unmodified square and both post-normalization queries, with the
specific candidate tables read by the pairing scan. -/
theorem square_prices {N r : ℕ} (Q : Network 2 r) (height : physical Q≤beforeSquare N)
    (hr : 0<r) (c : Fin Q.nE→ℕ) (unit : ∀i,c i≤1) (eu : InnerEuler Q c) :
    let H := BoundedReduction.child c eu
    let d := BoundedReduction.capacity c eu
    Price (leafSpace N) Q (by decide) hr c ∧
      Price (leafSpace N) H (by decide) hr d ∧
      (∀vs rows,RoadState Q c vs rows → Price (leafSpace N) (MidpointSquareWork.indexedTopology Q rows)
        (by decide) hr (fun _ => 1)) ∧
      (∀vs rows,RoadState H d vs rows → Price (leafSpace N) (MidpointSquareWork.indexedTopology H rows)
        (by decide) hr (fun _ => 1)) := by
  let H := BoundedReduction.child c eu
  let d := BoundedReduction.capacity c eu
  have u : ∀i,d i≤1 := (BoundedReduction.child_normal eu).1
  have bound := (square_room c eu unit).trans (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left height 2))
  have stay : physical Q≤leafSpace N := by unfold leafSpace; omega
  have switched : physical H≤leafSpace N := by unfold leafSpace;change physical H≤_ at bound;omega
  exact ⟨⟨stay,unit_query Q _ hr c unit⟩,⟨switched,unit_query H _ hr d u⟩,
    fun vs rows st => ⟨simple_road_space Q c height st,unit_query _ _ _ _ (fun _ => le_rfl)⟩,
    fun vs rows st => ⟨normalized_road_space Q c eu unit height st,unit_query _ _ _ _ (fun _ => le_rfl)⟩⟩

end Multiflow.DoubleClique.OptimizedPricing.RecursivePriceScope

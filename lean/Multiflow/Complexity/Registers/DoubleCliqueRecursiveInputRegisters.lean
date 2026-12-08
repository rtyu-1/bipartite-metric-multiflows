import Multiflow.Complexity.Pricing.DoubleCliqueProjectionInputBits
import Multiflow.Complexity.Recursion.DoubleCliqueLeafProbeBounds
import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedRichBridge
import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedWarmBatchGrid

/-! Bound the numbers in a Newton solve by the graph and capacities supplied to
the original multiflow solver. A direct probe may change the graph as well as
the objective. We keep those two arguments together when following a query
from a unit root to a connected leaf or to a candidate in a fork scan. -/
namespace Karzanov.DoubleClique.RecursiveInputRegisters

open Karzanov.AlgorithmArithmeticSparse Karzanov.AlgorithmArithmeticCG
open Island GeneratorRootBits OptimizedPricing OptimizedPricing.SparseNewton
open OptimizedPricing.RecursiveRoundedPriceBits OptimizedPricing.RecursivePriceScope

variable {n m : ℕ} {G : Network n m}

/-- Values formed while reading row and term prefixes in the two sparse
passes of Newton's method. -/
def sparseValues (G : Network n m) (x q : Karzanov.AlgorithmArithmeticSparse.Vec (dim G))
    (k : ℕ) (r : Constraint (dim G)) (u t : ℕ) (j : Fin (dim G)) : List ℚ :=
  let rs := (prepare x (rows G)).value
  let s := (minus (gather x r.terms 0).value r.rhs).value
  let inv := (quotient 1 s).value
  let y := (Newton.rhs (rs.take u) q).value
  let op := Newton.realize (cgRows G x)
  let b := (Newton.rhs (cgRows G x) q).value
  let v := (TraceBits.run op b k).p
  let sq := (times (slack r x) (slack r x)).value
  let w := (quotient (gather v r.terms 0).value sq).value
  let v' := (Newton.realize (rs.take u) v).value
  [-q[j.val], (gather x (r.terms.take t) 0).value, s, inv, y[j.val],
    (scatter inv (r.terms.take t) y).value[j.val], (gather v (r.terms.take t) 0).value,
    sq, w, v'[j.val], (scatter w (r.terms.take t) v').value[j.val]]

/-- The same exponent bounds the active CG steps, the products and partial
sums in the initial dot product, and the sparse row operations. -/
structure Registers (G : Network n m) (c : Fin G.nE → ℕ) (B : ℕ) : Prop where
  atCall : ∀ {x q}, NewtonCall G c x q → ProjectionInputBits.NewtonRegisters G x q B

open private widen_trace input_bound from Multiflow.Complexity.Registers.DoubleCliqueRecursiveRegisterScope
open private kernel_inputs from Multiflow.Complexity.Registers.DoubleCliqueRecursiveRoundedPriceBits
open private size_bounds from Multiflow.Optimization.Pricing.DoubleCliqueSparseQueryBudget
open private Barrier.RoundedWork.original_mesh_parameters from Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedMeshCost
open private ProjectionInputBits.reset_widths ProjectionInputBits.num_length from Multiflow.Complexity.Pricing.DoubleCliqueProjectionInputBits
open private Barrier.RoundedSchedule.fits_of_bits from Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedNewtonTrace

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
private theorem registers {N B : ℕ} {c : Fin G.nE → ℕ} {hn : 0<n} {hm : 0<m}
    (p : Price (leafSpace N) G hn hm c) (bound : 2*PolynomialWidths.priceWidth N+10≤B) :
    Registers G c B := by
  obtain ⟨cg,pr,mul,dot⟩ := PolynomialWidths.price_covers N
  have raw : PolynomialWidths.priceWidth N≤B := by omega
  constructor
  intro x q call
  obtain ⟨inside,dimle,hx,hq⟩ := kernel_inputs G hn hm c p.report call
  let L := (dim G).size+graphBits G
  let S := leafSpace N
  have size := (size_bounds G).2.1.trans (lift_le p.space)
  have rows := (size_bounds G).2.2.trans (Nat.mul_le_mul_left 4 (lift_le p.space))
  have inp := input_bound p.space
  change L ≤ inputBits S at inp
  have matrix : systemBits (SparseNewton.rows G).length L ≤ matrixBits S := by
    unfold matrixBits systemBits
    gcongr
  have lprep : L≤prepareBits S := inp.trans (by unfold prepareBits; omega)
  have hL := lprep.trans pr
  have hgeo : Barrier.RoundedSchedule.geometryBits G ≤ graphBits G :=
    (Nat.le_add_right ..).trans (Barrier.RoundedWork.original_mesh_parameters G (fun _ => 0) (fun _ => Nat.zero_le _)).1
  have geom : Barrier.RoundedSchedule.geometryBits G ≤ PolynomialWidths.priceWidth N :=
    hgeo.trans ((show graphBits G≤L by unfold L; omega).trans hL)
  have sol : cgCoordinateBits (dim G) (dim G) (systemBits (SparseNewton.rows G).length L) ≤
      TraceBits.solutionBits (lifted S) (lifted S) (matrixBits S) := by
    unfold cgCoordinateBits TraceBits.solutionBits
    gcongr
  have dir : TraceBits.solutionBits (lifted S) (lifted S) (matrixBits S) ≤ cgBits S := by
    unfold cgBits TraceBits.traceBits
    apply le_trans _ (Nat.le_mul_of_pos_right _ (by omega))
    unfold TraceBits.reserve; omega
  have small := sol.trans (dir.trans cg)
  have coord (i : Fin (dim G)) : (q[i.val]'i.isLt).num.natAbs.size ≤ L+1 := ProjectionInputBits.num_length (W:=L) (x:=q[i.val]'i.isLt) (hq i)
  have prec := Barrier.RoundedSchedule.precision_bound G q (L+1) coord
  refine ⟨fun j => (hx j).widen (hL.trans raw),fun j => (hq j).widen (hL.trans raw),?_,?_,?_,?_,?_,?_,?_⟩
  · intro r hr u t j
    obtain ⟨a,b,c,d,e,f⟩ := (p.sparse call 0 (Nat.zero_le _) r hr u t j).1
    exact ⟨a.widen (pr.trans raw),b.widen (pr.trans raw),c.widen (pr.trans raw),
      d.widen (pr.trans raw),e.widen (pr.trans raw),f.widen (pr.trans raw)⟩
  · intro j
    obtain ⟨dn,dd⟩ := direction_bit_size_of_input G x q inside L dimle hx hq j
    have sum := Fits.addends (hx j) (Barrier.RoundedSchedule.fits_of_bits dn dd)
    exact (by simpa [Newton.shift,coordinates] using sum : Fits _ _).widen (by omega)
  · obtain ⟨a,b,e⟩ := Barrier.RoundedWork.meshWidth_bound G q (L+1) coord
    exact ⟨fun i => (a i).trans (by omega), fun i j eq => (b i j eq).trans (by omega),
      fun i hi => (e i hi).trans (by omega)⟩
  · intro j i hi
    let y := (Newton.shift x (Barrier.direction G x q).value)[j.val]'j.isLt
    obtain ⟨a,b,c,d⟩ := ProjectionInputBits.reset_widths y i
    have fit {t : ℕ} {z : ℚ} (box : BitRounding.Bisection.BoxBits t z) (lim : t ≤ i+1) : Fits B z :=
      Barrier.RoundedSchedule.fits_of_bits (box.1.trans (by omega)) (box.2.trans (by omega))
    exact ⟨fit a (Nat.le_succ _),fit b (Nat.le_succ _),fit c le_rfl,fit d le_rfl⟩
  · have init := pricing_cg_initial_dot G x q L dimle hx hq
    have widen : (3*systemBits (SparseNewton.rows G).length L+1)*(dim G+1) ≤ initialDotBits S := by
      unfold initialDotBits; gcongr
    exact ⟨fun i => (init.product i).widen (widen.trans (dot.trans raw)),
      fun l hl => (init.partialSum l hl).widen (widen.trans (dot.trans raw))⟩
  · intro k hk
    dsimp only
    intro live
    exact widen_trace (cg.trans raw) (p.cg call k hk live)
  · intro k hk r hr u t j
    obtain ⟨a,b,c,d,e⟩ := (p.sparse call k hk r hr u t j).2.2
    exact ⟨a.widen (mul.trans raw),b.widen (mul.trans raw),c.widen (mul.trans raw),
      d.widen (mul.trans raw),e.widen (mul.trans raw)⟩

/-- The actual operands used for the six types of direct price query. -/
inductive DirectProbe (G : Network n m) (c : Fin G.nE → ℕ) :
    (H : Network n m) → (Fin H.nE → ℕ) → Prop where
  | base : DirectProbe G c G c
  | edge (e) : DirectProbe G c G (EdgePriceQuery.probe c e)
  | batch (U) : DirectProbe G c G (BatchPriceQuery.probe c U)
  | corner (e red blue flag) : DirectProbe G c (tagNetwork e red blue) (cornerCapacity c e flag)
  | anchor (a : AnchorQuery.Anchor G) : DirectProbe G c (AnchorQuery.network G [a]) (AnchorQuery.capacity c [a])
  | bank (e side flag v t) : DirectProbe G c (GateQuery.contract G v t) (BridgeRouting.bankCapacity (G:=G) c e side flag)

private theorem price_of_probe {N : ℕ} {hn : 0<n} {hm : 0<m} {c : Fin G.nE → ℕ}
    (d : DirectPrices N G hn hm c) {H : Network n m} {z : Fin H.nE→ℕ}
    (probe : DirectProbe G c H z) : Price (leafSpace N) H hn hm z := by
  cases probe with
  | base => exact d.base
  | edge e => exact d.edge e
  | batch U => exact d.batch U
  | corner e r b f => exact d.corner e r b f
  | anchor a => exact d.anchor a
  | bank e s f v t => exact d.bank e s f v t

/-- The base price and the price queries issued while pairing roads, before
or after the degree-reduction branch. -/
inductive SquareProbe {r : ℕ} (Q : Network 2 r) (c : Fin Q.nE → ℕ) (eu : InnerEuler Q c) :
    (H : Network 2 r) → (Fin H.nE → ℕ) → Prop where
  | base : SquareProbe Q c eu Q c
  | normalized : SquareProbe Q c eu (BoundedReduction.child c eu) (BoundedReduction.capacity c eu)
  | candidate {vs rows} (seen : RoadState Q c vs rows) :
      SquareProbe Q c eu (MidpointSquareWork.indexedTopology Q rows) (fun _ => 1)
  | normalizedCandidate {vs rows}
      (seen : RoadState (BoundedReduction.child c eu) (BoundedReduction.capacity c eu) vs rows) :
      SquareProbe Q c eu (MidpointSquareWork.indexedTopology (BoundedReduction.child c eu) rows) (fun _ => 1)

private theorem price_of_square {N r : ℕ} {Q : Network 2 r} {c : Fin Q.nE→ℕ} {eu : InnerEuler Q c}
    (space : physical Q≤beforeSquare N) (hr : 0<r) (unit : ∀e,c e≤1)
    {H d} (probe : SquareProbe Q c eu H d) : Price (leafSpace N) H (by decide) hr d := by
  have h := square_prices Q space hr c unit eu
  cases probe with
  | base => exact h.1
  | normalized => exact h.2.1
  | candidate seen => exact h.2.2.1 _ _ seen
  | normalizedCandidate seen => exact h.2.2.2 _ _ seen

open private UnitGraph resized dims edges localEuler from Multiflow.Existence.Bridges.DoubleCliqueBridgeRichCompact

private def asTwo {a b : ℕ} (eq : a=2) (H : Network a b) : Network 2 b := eq ▸ H

private theorem asTwo_space {a b : ℕ} (eq : a=2) (H : Network a b) :
    physical (asTwo eq H)=physical H := by subst a; rfl

private theorem asTwo_euler {a b : ℕ} (eq : a=2) (H : Network a b) (eu : InnerEuler H (fun _ => 1)) :
    InnerEuler (asTwo eq H) (fun _ => 1) := by subst a; exact eu

/-- The physical two-pole graph obtained on a rich bridge shore. The routine
doubles the live capacities and discards unused terminal names before pricing. -/
def richGraph {r : ℕ} (hr : 0<r) (Q : Network 2 r) (c : Fin Q.nE→ℕ) :=
  asTwo (dims hr Q c).1 (resized Q c).value.graph

theorem richEuler {r : ℕ} (hr : 0<r) (Q : Network 2 r) (c : Fin Q.nE→ℕ) :
    InnerEuler (richGraph hr Q c) (fun _ => 1) :=
  asTwo_euler _ _ (localEuler Q c)

private theorem rich_space {N r : ℕ} (hr : 0<r) (Q : Network 2 r) (d : Fin Q.nE→ℕ)
    (room : Q.nE≤60*N) (unit : ∀e,d e≤1) : physical (richGraph hr Q d)≤beforeSquare N := by
  have cap : (∑e,d e)≤Q.nE :=
    (Finset.sum_le_sum (s:=Finset.univ) (fun e _ => unit e)).trans_eq (by simp)
  have sz := active_room (G:=UnitGraph Q d) 2 1
  rw [edges] at sz
  unfold richGraph
  rw [asTwo_space]
  unfold beforeSquare
  change physical (ActiveTerminals.prepare (UnitGraph Q d) 2 1).value.graph≤_
  omega

abbrev shoreGraph (J : Network n m) := (ActiveTerminals.prepare J 3 3).value.graph

def shoreSquare {J : Network n m} (z : Fin J.nE→ℕ) (e : Fin J.nE) (side : Fin (shoreGraph J).nV→Bool)
    (flag : Bool) {r : ℕ} (hr : 0<r) (tag : Terminal (ActiveTerminals.prepare J 3 3).value.red
      (ActiveTerminals.prepare J 3 3).value.blue → Terminal 2 r) :=
  richGraph hr (Pooling.network (shoreGraph J) tag) (BridgeRouting.bankCapacity (G:=shoreGraph J) z e side flag)

private def frozenInstance {J : Network n m} {z : Fin J.nE→ℕ} {base : ℕ}
    (data : LiveCore.FrozenInput J z base) : Frozen.Instance n m :=
  ⟨J,z,data.one,data.core,data.cut,data.correct⟩

private abbrev frozenVertices {F : Frozen.Instance n m} {U : CutParity.Component F.G F.c}
    {fallback : Terminal n m} (P : Frozen.PhysicalBlock F U fallback) :=
  (ActiveTerminals.prepare (Frozen.CompactEdges.graph P.graph P.caps) 1 1).value

/-- The square solvers at a connected leaf pool terminals, copy a capacity
budget, or read a physical block. These constructors retain the graph on
which the square solver actually works. -/
inductive SquareInput {J : Network n m} {z : Fin J.nE→ℕ} {base : ℕ}
    (data : LiveCore.FrozenInput J z base) : {r : ℕ} → Network 2 r → Prop where
  | localMidpoint (tag : Terminal (ActiveTerminals.prepare J 3 3).value.red
      (ActiveTerminals.prepare J 3 3).value.blue → Terminal 2 2) :
      SquareInput data (Pooling.network (shoreGraph J) tag)
  | canonical (d : Bool → Fin J.nE → ℕ) (fit : ∀e,d false e+d true e≤2*z e) (side : Bool)
      {r : ℕ} (tag : Terminal (ActiveTerminals.prepare J 3 3).value.red
      (ActiveTerminals.prepare J 3 3).value.blue → Terminal 2 r)
      (labels : 2+r≤(shoreGraph J).nV+4) :
      SquareInput data (UnitCopyRead.graph (Pooling.network (shoreGraph J) tag) (d side))
  | frozenCenter {U fallback} (P : Frozen.PhysicalBlock (frozenInstance data) U fallback)
      {r : ℕ} (tag : Terminal (frozenVertices P).red (frozenVertices P).blue → Terminal 2 r)
      (labels : 2+r≤(frozenVertices P).size+2) :
      SquareInput data (Pooling.network (frozenVertices P).graph tag)
  | frozenBlueCenter {U fallback} (P : Frozen.PhysicalBlock (frozenInstance data) U fallback)
      {r : ℕ} (tag : Terminal (frozenVertices P).blue (frozenVertices P).red → Terminal 2 r)
      (labels : 2+r≤(frozenVertices P).size+2) :
      SquareInput data (Pooling.network (swapParts (frozenVertices P).graph).network tag)
  | frozenMidpoint {U fallback} (P : Frozen.PhysicalBlock (frozenInstance data) U fallback)
      (red : P.p=2) :
      SquareInput data (asTwo red (Frozen.CompactEdges.graph P.graph P.caps))

/-- The actual pooled graph in either branch of the frozen center reader.
The opposite color survives pooling, so the terminal table itself supplies
the arity bound on each side. -/
theorem frozen_center_queries {J : Network n m} {z : Fin J.nE→ℕ} {base : ℕ}
    (data : LiveCore.FrozenInput J z base) {U fallback}
    (P : Frozen.PhysicalBlock (frozenInstance data) U fallback) :
    let T := frozenVertices P
    (∀ a : Fin T.red, SquareInput data (Pooling.network T.graph (Pooling.ownerTag a))) ∧
    (∀ b : Fin T.blue, SquareInput data (Pooling.network (swapParts T.graph).network (Pooling.ownerTag b))) := by
  dsimp only
  have arities := (frozenVertices P).arities.2.2
  exact ⟨fun a => .frozenCenter P _ (by omega),fun b => .frozenBlueCenter P _ (by omega)⟩

private theorem pooled_swap_size {a b : ℕ} (J : Network n m) (tag : Terminal m n → Terminal a b) :
    physical (Pooling.network (swapParts J).network tag) = physical (Pooling.network J (fun t => tag t.swap)) := by
  rw [pool_room,pool_room]
  rfl

private theorem square_space {N : ℕ} {J : Network n m} {z : Fin J.nE→ℕ} {base : ℕ}
    (data : LiveCore.FrozenInput J z base) (room : physical J≤60*N) (hr : 2≤n) (hb : 2≤m)
    {r : ℕ} {Q : Network 2 r} (src : SquareInput data Q) : physical Q≤beforeSquare N := by
  have active := active_room (G:=J) 3 3
  change physical (shoreGraph J)≤1+3*J.nE+3+3 at active
  have edges : J.nE≤60*N := by unfold physical at room; omega
  have bound : physical (shoreGraph J)≤3*(60*N)+7 := by
    change physical (shoreGraph J)≤1+3*J.nE+3+3 at active
    omega
  cases src with
  | localMidpoint tag =>
    rw [pool_room]
    unfold beforeSquare; omega
  | canonical d fit side tag labels =>
    have actual : physical (shoreGraph J)≤3*(60*N)+6 := by
      change 1+J.nV+J.nE≤60*N at room
      omega
    exact canonical_square_input actual tag labels z d data.normal.1 fit side
  | frozenCenter P tag labels =>
    exact frozen_square_input hr hb P room 2 _ tag labels
  | frozenBlueCenter P tag labels =>
    rw [pooled_swap_size]
    exact frozen_square_input hr hb P room 2 _ (fun t => tag t.swap) labels
  | frozenMidpoint P red =>
    rw [asTwo_space]
    have rooms := frozen_room hr hb P
    change physical P.graph ≤ 1200*physical J at rooms
    have cap := copies_room (G:=P.graph) P.caps P.unit
    change physical (Frozen.CompactEdges.graph P.graph P.caps)≤1+P.graph.nV+1*P.graph.nE at cap
    change 1+P.graph.nV+P.graph.nE≤_ at rooms
    unfold beforeSquare
    omega

/-- The nonrecursive opening query and two ways the recursive solver issues a
price query. These premises are the bounds supplied by the connected-leaf and
fork-scan callbacks. -/
inductive RootProbe (x : RootCall) : {a b : ℕ} → (H : Network a b) → (Fin H.nE→ℕ) → Prop where
  | opening : RootProbe x x.graph x.capacity
  | connected {J : Network x.red x.blue} {z : Fin J.nE → ℕ} {base : ℕ}
      (data : LiveCore.FrozenInput J z base) (cheaper : BridgeMassOrder.score J z≤BridgeMassOrder.score x.graph x.capacity)
      {H d} (query : DirectProbe J z H d) : RootProbe x H d
  | warmDirect {J : Network x.red x.blue} {z : Fin J.nE→ℕ}
      (ceiling : ForkTagPotential.size J z≤1+x.graph.nV+11*x.graph.nE)
      (unit : ∀ e,z e≤1) {H d} (query : DirectProbe J z H d) : RootProbe x H d
  | fork {J : Network x.red x.blue} {z : Fin J.nE→ℕ} {H : Network x.red x.blue} {d}
      (ceiling : ForkTagPotential.size J z≤1+x.graph.nV+11*x.graph.nE)
      (trial : ForkPhaseWork.Within J.nV (J.nE+∑j,z j) H d) : RootProbe x H d

  | active {J : Network x.red x.blue} {z : Fin J.nE → ℕ} {base : ℕ}
      (data : LiveCore.FrozenInput J z base) (cheaper : BridgeMassOrder.score J z≤BridgeMassOrder.score x.graph x.capacity) :
      RootProbe x (ActiveTerminals.prepare J 3 3).value.graph z
  | activeBank {J : Network x.red x.blue} {z : Fin J.nE → ℕ} {base : ℕ}
      (data : LiveCore.FrozenInput J z base) (cheaper : BridgeMassOrder.score J z≤BridgeMassOrder.score x.graph x.capacity)
      (e side flag v t) :
      RootProbe x (GateQuery.contract (ActiveTerminals.prepare J 3 3).value.graph v t)
        (BridgeRouting.bankCapacity (G:=(ActiveTerminals.prepare J 3 3).value.graph) z e side flag)

  | rich {J : Network x.red x.blue} {z : Fin J.nE→ℕ} {base : ℕ}
      (data : LiveCore.FrozenInput J z base) (cheaper : BridgeMassOrder.score J z≤BridgeMassOrder.score x.graph x.capacity)
      (e side flag) {r : ℕ} (hr : 0<r) (tag) {H d}
      (query : SquareProbe (shoreSquare (J:=J) z e side flag hr tag) (fun _ => 1)
        (richEuler hr (Pooling.network (shoreGraph J) tag) (BridgeRouting.bankCapacity (G:=shoreGraph J) z e side flag)) H d) : RootProbe x H d

  | square {J : Network x.red x.blue} {z : Fin J.nE→ℕ} {base : ℕ}
      (data : LiveCore.FrozenInput J z base) (cheaper : BridgeMassOrder.score J z≤BridgeMassOrder.score x.graph x.capacity)
      {r : ℕ} {Q : Network 2 r} (origin : SquareInput data Q) (pos : 0<r) {c : Fin Q.nE→ℕ}
      (unit : ∀e,c e≤1) (eu : InnerEuler Q c) {H d} (query : SquareProbe Q c eu H d) :
      RootProbe x H d

open private scanWork within_split from Multiflow.Complexity.Arithmetic.DoubleCliqueForkPhaseWork
open private output from Multiflow.Complexity.Recursion.DoubleCliqueTagGridPhase

/-- Every trial pairing at a warm vertex is priced on its split graph. This
holds before the solver learns whether the pairing preserves the optimum. -/
theorem warm_fork_trial {x : RootCall} {J : Network x.red x.blue} {z : Fin J.nE→ℕ}
    (ceiling : ForkTagPotential.size J z≤1+x.graph.nV+11*x.graph.nE) (unit : ∀ e,z e≤1)
    {v} (P : FourFork J z v) :
    RootProbe x (ForkValueScan.queryGraph P) (ForkValueScan.queryCapacity P) := by
  exact .fork ceiling (within_split (⟨le_rfl,le_rfl,unit⟩ :
    ForkPhaseWork.Within J.nV (J.nE+∑ j,z j) J z) P)

/-- When the fork scan runs out of candidates, the selector prices a vector
built from the remaining edge set, then may price both corners of a marked
edge. A failed mark erases an edge and starts a fresh batch. The same bound
applies to every remaining set, starting from the live warm-state bounds. -/
theorem after_warm_scan {x : RootCall} {J : Network x.red x.blue} {z : Fin J.nE→ℕ}
    (ceiling : ForkTagPotential.size J z≤1+x.graph.nV+11*x.graph.nE) (unit : ∀ e,z e≤1)
    (base : ℕ) (vs : List (Fin J.nV)) :
    let hn : 0<x.red := by have := x.largeRed; omega
    let hm : 0<x.blue := by have := x.largeBlue; omega
    let q := scanWork (RoundedWarmBatchGrid.forkPrice hn hm) base J z vs
    let o := output J z q.value.calls
    (∀ U, RootProbe x o.graph (RoundedPositiveCalls.batchInput o U)) ∧
    (∀ e red blue flag, RootProbe x (tagNetwork (G:=o.graph) e red blue)
      (cornerCapacity o.capacity e flag)) := by
  dsimp only
  constructor
  · intro U
    rw [RoundedPositiveCalls.batchInput_eq]
    exact .warmDirect ceiling unit (.batch U)
  · intro e red blue flag
    exact .warmDirect ceiling unit (.corner e red blue flag)

private theorem history_frame {N : ℕ} {x y : RootCall} (root : Frame N x.graph x.capacity)
    (seen : FrameHistory x y) : Frame N y.graph y.capacity := by
  induction seen with
  | root => exact root
  | bridge _ lower width ih => exact bridge_frame ih _ lower rfl width

theorem RootProbe.price {N : ℕ} {x : RootCall} (frame : Frame N x.graph x.capacity)
    {a b : ℕ} {H : Network a b} {d} (probe : RootProbe x H d)
     : ∃ ha hb, Price (leafSpace N) H ha hb d := by
  have hr : 0<x.red := by have := x.largeRed; omega
  have hb : 0<x.blue := by have := x.largeBlue; omega
  cases probe with
  | opening =>
    have space : physical x.graph≤60*N := by
      have := frame.room
      unfold physical
      omega
    exact ⟨hr,hb,(direct_prices space hr hb x.capacity x.normal.1).base⟩
  | connected data cheaper q =>
    exact ⟨hr,hb,price_of_probe (connected_prices frame x.normal.1 data cheaper hr hb) q⟩
  | warmDirect ceiling unit q =>
    exact ⟨hr,hb,price_of_probe (direct_prices (warm_room frame ceiling) hr hb _ unit) q⟩
  | fork ceiling trial => exact ⟨hr,hb,scanned_fork frame ceiling trial hr hb⟩
  | active data cheaper =>
    exact ⟨_,_,(active_prices frame x.normal.1 data cheaper x.largeRed x.largeBlue).1⟩
  | activeBank data cheaper e side flag v t =>
    exact ⟨_,_,(active_prices frame x.normal.1 data cheaper x.largeRed x.largeBlue).2 e side flag v t⟩

  | @rich J z base data cheaper e side flag r hr' tag H d query =>
    have space := connected_room frame x.normal.1 data cheaper
    have room : J.nE≤60*N := by unfold physical at space; omega
    let Q := Pooling.network (shoreGraph J) tag
    let bank := BridgeRouting.bankCapacity (G:=shoreGraph J) z e side flag
    have unit (i) : bank i≤1 := by
      unfold bank BridgeRouting.bankCapacity
      split <;> first | exact data.normal.1 _ | decide
    have small := rich_space hr' Q bank room unit
    exact ⟨by decide,_,price_of_square small (dims hr' Q bank).2 (fun _ => le_rfl) query⟩

  | square data cheaper origin pos unit eu query =>
    have space := connected_room frame x.normal.1 data cheaper
    have boundQ := square_space data space (by have := x.largeRed; omega) (by have := x.largeBlue; omega) origin
    exact ⟨by decide,pos,price_of_square boundQ pos unit query⟩

private theorem DirectProbe.capacity {c : Fin G.nE→ℕ} (unit : ∀e,c e≤1)
    {H d} (probe : DirectProbe G c H d) (i : Fin H.nE) : d i≤4*H.nE+1 := by
  cases probe with
  | base => exact (unit i).trans (by omega)
  | edge e =>
    have h := unit i
    have edge := e.isLt
    unfold EdgePriceQuery.probe
    split <;> omega
  | batch U =>
    have card : U.card≤G.nE := by simpa only [Fintype.card_fin] using U.card_le_univ
    have ht := Nat.mul_le_mul (show BatchPriceQuery.scale U≤4*G.nE+1 by unfold BatchPriceQuery.scale; omega) (unit i)
    simp only [Nat.mul_one] at ht
    unfold BatchPriceQuery.probe
    split <;> omega
  | corner e red blue flag =>
    suffices u : cornerCapacity c e flag i≤1 by exact u.trans (by omega)
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [cornerCapacity,Fin.addCases_left]
      split <;> first | exact unit _ | decide
    · simp only [cornerCapacity,Fin.addCases_right]
      cases flag <;> fin_cases j <;> decide
  | anchor a =>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · have u := unit j
      simp [AnchorQuery.capacity,AnchorQuery.network,AnchorQuery.place] at *
      omega
    · change Fin 1 at j
      fin_cases j
      simp [AnchorQuery.capacity,AnchorQuery.network,AnchorQuery.place]
  | bank e side flag v t =>
    suffices u : BridgeRouting.bankCapacity (G:=G) c e side flag i≤1 by exact u.trans (by omega)
    unfold BridgeRouting.bankCapacity
    split <;> first | exact unit _ | decide

private theorem SquareProbe.unit {r : ℕ} {Q : Network 2 r} {c : Fin Q.nE→ℕ} {eu : InnerEuler Q c}
    (unit : ∀e,c e≤1) {H d} (probe : SquareProbe Q c eu H d) (i : Fin H.nE) : d i≤1 := by
  cases probe with
  | base => exact unit i
  | normalized => exact (BoundedReduction.child_normal eu).1 i
  | candidate | normalizedCandidate => exact le_rfl

theorem RootProbe.capacity {x : RootCall} {a b : ℕ} {H : Network a b} {d} (probe : RootProbe x H d)
    (i : Fin H.nE) : d i ≤ 4*H.nE+1 := by
  cases probe with
  | opening => exact (x.normal.1 i).trans (by omega)
  | connected data cheaper q => exact q.capacity data.normal.1 i
  | warmDirect _ unit q => exact q.capacity unit i
  | fork ceiling trial => exact (trial.unit i).trans (by omega)
  | active data cheaper => exact (data.normal.1 i).trans (by omega)
  | activeBank data cheaper e side flag v t =>
    apply le_trans (b:=1) _ (by omega)
    unfold BridgeRouting.bankCapacity
    split <;> first | exact data.normal.1 _ | decide
  | rich data cheaper e side flag pos tag q => exact (q.unit (fun _ => le_rfl) i).trans (by omega)
  | square data cheaper src pos unit eu q => exact (q.unit unit i).trans (by omega)

/-- The report selected at this probe has a graph bound measured at the
original input, including every intervening change of arity. -/
theorem original_price (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE→ℕ)
    (x : RootCall) (visited : x ∈ generalCalls hn hm G c ∨ ∃ even : InnerEuler G c,
        x ∈ finishCalls hn hm G c even (RoundedOriginalSolver.certificate hn hm c))
    {frame : RootCall} (history : FrameHistory x frame) {a b : ℕ} {H : Network a b} {d}
    (probe : RootProbe frame H d) : ∃ ha hb, Price (leafSpace (rootSize G)) H ha hb d := by
  have root : RootBound G x := by
    rcases visited with gen|⟨eu,h⟩
    · exact (original_generator_roots hn hm G c).2.1 x gen
    · exact (finish_calls_bound hn hm G c eu _).2 x h
  exact RootProbe.price (history_frame root.frame history) probe

/-- For all unit roots produced on the original capacities (or after doubling),
every listed Newton operation on a root, connected leaf, or fork candidate
has reduced numerator magnitude and denominator at most two to this original-
input polynomial. -/
theorem original_registers :
    ∃ C k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE→ℕ),
      let B := C*(InputPolynomial.input G c)^k
      ∀ x : RootCall,
        (x ∈ generalCalls hn hm G c ∨ ∃ even : InnerEuler G c,
          x ∈ finishCalls hn hm G c even (RoundedOriginalSolver.certificate hn hm c)) →
        ∀ {frame}, FrameHistory x frame → ∀ {a b : ℕ} {H : Network a b} {d},
          RootProbe frame H d → Registers H d B := by
  obtain ⟨C,k,limit⟩ := InputPolynomial.full_polynomial
  refine ⟨2*C+10,k,?_⟩
  intro n m hn hm G c
  dsimp only
  intro x visited frame history a b H d probe
  have bound := (le_max_right ..).trans (limit G c 0 0 (Nat.zero_le _) (Nat.zero_le _))
  obtain ⟨ha,hb,price⟩ := original_price hn hm G c x visited history probe
  apply registers price
  have pos : 1≤(InputPolynomial.input G c)^k := one_le_pow₀ (by unfold InputPolynomial.input; omega)
  rw [Nat.add_mul,Nat.mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_left 2 bound) (Nat.le_mul_of_pos_right 10 pos)

/-- A read identifies a number by the operation that produces it. No bit
bound or certificate is supplied by the caller. -/
inductive DotRead {d : ℕ} (x y : Karzanov.AlgorithmArithmeticCG.Vec d) : ℚ → Prop where
  | product (i : Fin d) : DotRead x y (coordinates x i * coordinates y i)
  | sum (l : List (Fin d)) (hl : l.length≤d) : DotRead x y (dotList x y l).value

inductive StepRead {d : ℕ} (h : Product d) (s : State d) : ℚ → Prop where
  | image (i) : StepRead h s (coordinates (h s.p).value i)
  | inner {v} (read : DotRead s.p (h s.p).value v) : StepRead h s v
  | norm {v} (read : DotRead (step h s).value.r (step h s).value.r v) : StepRead h s v
  | alpha : StepRead h s (s.rho/(dot s.p (h s.p).value).value)
  | beta : StepRead h s ((step h s).value.rho/s.rho)
  | scaledSearch (i) : StepRead h s ((s.rho/(dot s.p (h s.p).value).value) * coordinates s.p i)
  | scaledImage (i) : StepRead h s ((s.rho/(dot s.p (h s.p).value).value) * coordinates (h s.p).value i)
  | recurrentTerm (i) : StepRead h s (((step h s).value.rho/s.rho) * coordinates s.p i)
  | nextX (i) : StepRead h s (coordinates (step h s).value.x i)
  | nextR (i) : StepRead h s (coordinates (step h s).value.r i)
  | nextP (i) : StepRead h s (coordinates (step h s).value.p i)

private theorem dot_fit {d B : ℕ} {x y : Karzanov.AlgorithmArithmeticCG.Vec d} {v : ℚ}
    (bound : TraceBits.DotTrace x y B) (read : DotRead x y v) : Fits B v := by
  cases read with
  | product i => exact bound.product i
  | sum l hl => exact bound.partialSum l hl

private theorem step_fit {d B : ℕ} {h : Product d} {s : State d} {v : ℚ}
    (bound : TraceBits.StepTrace h s B) (read : StepRead h s v) : Fits B v := by
  cases read with
  | image i => exact bound.matvec i
  | inner read => exact dot_fit bound.inner read
  | norm read => exact dot_fit bound.norm read
  | alpha => exact bound.alpha
  | beta => exact bound.beta
  | scaledSearch i => exact bound.scaledSearch i
  | scaledImage i => exact bound.scaledImage i
  | recurrentTerm i => exact bound.recurrentTerm i
  | nextX i => exact bound.updatedX i
  | nextR i => exact bound.updatedR i
  | nextP i => exact bound.updatedP i

inductive NewtonRead (G : Network n m) (c : Fin G.nE→ℕ) (v : ℚ) : Prop where
  | position {x q} (call : NewtonCall G c x q) (j : Fin (dim G)) (eq : v=x[j.val]) : NewtonRead G c v
  | objective {x q} (call : NewtonCall G c x q) (j : Fin (dim G)) (eq : v=q[j.val]) : NewtonRead G c v
  | beforeReset {x q} (call : NewtonCall G c x q) (j : Fin (dim G))
      (eq : v=(Newton.shift x (Barrier.direction G x q).value)[j.val]) : NewtonRead G c v
  | bisection {x q} (call : NewtonCall G c x q) (j : Fin (dim G)) (i : ℕ) (hi : i≤Barrier.precisionUpper G q+3)
      (which : let y := (Newton.shift x (Barrier.direction G x q).value)[j.val]'j.isLt
               let b := (BitRounding.Bisection.run y i).value
               v=b.1 ∨ v=b.2 ∨ v=b.2/2 ∨ v=b.1+b.2/2) : NewtonRead G c v
  | initial {x q} (call : NewtonCall G c x q)
      (read : let b := (Newton.rhs (cgRows G x) q).value; DotRead b b v) : NewtonRead G c v
  | step {x q} (call : NewtonCall G c x q) (k : ℕ) (hk : k+1≤dim G)
      (read : let op := Newton.realize (cgRows G x)
              let b := (Newton.rhs (cgRows G x) q).value
              let s := TraceBits.run op b k
              s.rho≠0 ∧ StepRead op s v) : NewtonRead G c v
  | sparse {x q} (call : NewtonCall G c x q) (k : ℕ) (hk : k≤dim G) (r : Constraint (dim G))
      (hr : r∈rows G) (u t j) (read : v∈sparseValues G x q k r u t j) : NewtonRead G c v

theorem Registers.read {B : ℕ} {c : Fin G.nE→ℕ} {v : ℚ} (bound : Registers G c B)
    (read : NewtonRead G c v) : Fits B v := by
  cases read with
  | position call j eq => exact eq ▸ (bound.atCall call).position j
  | objective call j eq => exact eq ▸ (bound.atCall call).objective j
  | beforeReset call j eq => exact eq ▸ (bound.atCall call).shift j
  | bisection call j i hi which =>
    obtain ⟨a,b,c,d⟩ := (bound.atCall call).bisection j i hi
    rcases which with eq|eq|eq|eq <;> subst v <;> assumption
  | initial call obs => exact dot_fit (bound.atCall call).initial obs
  | step call k hk obs => exact step_fit ((bound.atCall call).conjugate k hk obs.1) obs.2
  | sparse call k hk r hr u t j obs =>
    obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆⟩ := (bound.atCall call).prepareRhs r hr u t j
    obtain ⟨b₁,b₂,b₃,b₄,b₅⟩ := (bound.atCall call).hessian k hk r hr u t j
    simp only [sparseValues,List.mem_cons,List.not_mem_nil,or_false] at obs
    rcases obs with h|h|h|h|h|h|h|h|h|h|h <;> subst v <;> assumption

private theorem binary_length {B : ℕ} {v : ℚ} (h : Fits B v) :
    v.num.natAbs.size ≤ B+1 ∧ v.den.size ≤ B+1 := by
  have num : v.num.natAbs≤2^B := by
    exact_mod_cast ((Int.natCast_natAbs _).le.trans h.1)
  exact ⟨(Nat.size_le_size num).trans (by rw [Nat.size_pow]),
    (Nat.size_le_size h.2).trans (by rw [Nat.size_pow])⟩

theorem original_read_lengths :
    ∃ C k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE→ℕ)
      (x : RootCall),
      (x ∈ generalCalls hn hm G c ∨ ∃ even : InnerEuler G c,
        x ∈ finishCalls hn hm G c even (RoundedOriginalSolver.certificate hn hm c)) →
      ∀ {frame}, FrameHistory x frame → ∀ {a b : ℕ} {H : Network a b} {d}, RootProbe frame H d →
        ∀ {v : ℚ}, NewtonRead H d v →
          v.num.natAbs.size ≤ C*(InputPolynomial.input G c)^k ∧
          v.den.size ≤ C*(InputPolynomial.input G c)^k := by
  obtain ⟨C,k,run⟩ := original_registers
  refine ⟨C+1,k,?_⟩
  intro n m hn hm G c x visited frame history a b H d probe v read
  have reg := run hn hm G c x visited history probe
  obtain ⟨num,den⟩ := binary_length (reg.read read)
  have pos : 1≤(InputPolynomial.input G c)^k := one_le_pow₀ (by unfold InputPolynomial.input; omega)
  rw [Nat.add_mul, Nat.one_mul]
  exact ⟨num.trans (Nat.add_le_add_left pos _),den.trans (Nat.add_le_add_left pos _)⟩

end Karzanov.DoubleClique.RecursiveInputRegisters

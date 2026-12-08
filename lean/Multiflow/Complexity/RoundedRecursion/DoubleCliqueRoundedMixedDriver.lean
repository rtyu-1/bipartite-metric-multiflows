import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedFrameHistory
import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedBridgeContinuation
import Multiflow.Complexity.Registers.DoubleCliqueRecursivePriceScope
import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedRankedWarm
import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeClassifiedLeaf
import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedMidpointLeaf
import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedFrozenPhysical
import Multiflow.Algorithm.Recursion.DoubleCliqueMixedEmptyConnected

/-! The mixed unit solver empties its fork queue and splits the remaining
frozen physical graph into ordinary connected pieces. A physical bridge
is the only place that calls the solver again. Its two tagged children
have strictly smaller scores. -/
namespace Multiflow.DoubleClique.Island.RoundedMixed
open AlgorithmArithmeticSparse OptimizedPricing GeneratorAssembly LiveCore BridgeMassOrder
open CutParity PersistentForkLoop FrozenEdgeArchive
open BridgeGateQueue (Seed)
open UnitCleanup (Rows)
open ActiveEmptySolve (Reach)
open private attained from Multiflow.Algorithm.UnitReduction.DoubleCliqueForkGridPhase
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE→ℕ}

theorem no_local_center (centers : MixedSharp.Classification) (hn : 3≤n) (hm : 3≤m)
    (price : ℕ) (data : FrozenInput G c price) (nd : NoSleeves.NoDirect c)
    (reach : ActiveEmptySolve.Reach G c) (empty : data.cut=[])
    (mid : (MidpointLeafWork.probe G c ⟨0,by omega⟩ ⟨0,by omega⟩ price).value.hit=false)
    (miss : (BridgeBatchSearch.run G).hit=none) : False :=
  BridgeArchiveLeaf.no_center_after_miss (by omega) (by omega) (centers hn hm)
    price data nd reach empty
    ((MidpointLeafWork.probe G c ⟨0,by omega⟩ ⟨0,by omega⟩ price).value.same.symm.trans mid)
    ((BridgeBatchSearch.run G).miss miss)

def localRowsWithCalls (centers : MixedSharp.Classification) (hn : 3≤n) (hm : 3≤m)
    (price : ℕ) (data : FrozenInput G c price) (nd : NoSleeves.NoDirect c)
    (reach : ActiveEmptySolve.Reach G c) (empty : data.cut=[])
    (next : ∀s,s<score G c → ∀q,RoundedBridge.Solver s q)
    (fee : RoundedMidpointLeaf.AnySquareFee := fun {_} _ _ => 0) : BridgeCallbackVisits.Receipt n m (UnitCleanup.Rows G c 2) := by
  let pn : 0<n := by omega
  let pm : 0<m := by omega
  let select := MidpointLeafWork.probe G c ⟨0,pn⟩ ⟨0,pm⟩ price
  if hit : select.value.hit=true then
    have eu : InnerEuler G c := fun v hv => by rw [data.normal.2 v hv];decide
    let r := RoundedMidpointLeaf.solveHit pn pm c data.normal.1 eu price data.attained nd select.value hit fee
    let out := CompressedEmpty.positiveRows r
    exact .quiet ⟨out.value,select.ops+out.ops⟩
  else
    let mid := select.value.same.symm.trans (Bool.eq_false_iff.mpr hit)
    let scan := BridgeBatchSearch.run G
    match found : scan.hit with
    | some cut =>
      have conn := BridgeArchiveLeaf.connected_of_reach reach
      have unique := BridgeArchiveLeaf.unique pn pm price data nd conn empty mid
      have grid : EulerBound n m 2 := eulerBound_iff_unitFour.mpr
        (AlgorithmCorrect.fromClassifiedCenter (by omega) (by omega) StrongBackendDispatch.solve
          StrongBackendDispatch.checked (centers hn hm))
      let r := RoundedBridge.cutRowsWithCalls hn hm grid c data.normal nd unique data.one conn cut
        (BridgeGateQueue.frozen_cached pn pm data) next
      exact r.restore id (select.ops+scan.ops)
    | none =>
      exact (no_local_center (@centers) hn hm price data nd reach empty
        (Bool.eq_false_iff.mpr hit) found).elim

private def localRows (centers : MixedSharp.Classification) (hn : 3≤n) (hm : 3≤m)
    (price : ℕ) (data : FrozenInput G c price) (nd : NoSleeves.NoDirect c)
    (reach : ActiveEmptySolve.Reach G c) (empty : data.cut=[])
    (next : ∀s,s<score G c → ∀q,RoundedBridge.Solver s q) : Work (UnitCleanup.Rows G c 2) :=
  (localRowsWithCalls (@centers) hn hm price data nd reach empty next).actual

def emptyRowsWithCalls (centers : MixedSharp.Classification) (hn : 3≤n) (hm : 3≤m)
    (price : ℕ) (data : FrozenInput G c price) (nodirect : NoSleeves.NoDirect c)
    (connected : ActiveEmptySolve.Reach G c) (empty : data.cut=[])
    (next : ∀s,s<score G c → ∀q,RoundedBridge.Solver s q)
    (fee : RoundedMidpointLeaf.AnySquareFee := fun {_} _ _ => 0) :
    BridgeCallbackVisits.Receipt (ActiveTerminals.prepare G 3 3).value.red
      (ActiveTerminals.prepare G 3 3).value.blue (UnitCleanup.Rows G c 2) := by
  let prep := ActiveTerminals.prepare G 3 3
  let T := prep.value
  have lo : 3≤T.red ∧ 3≤T.blue := by
    simpa only [Nat.min_eq_left hn,Nat.min_eq_left hm] using ActiveTerminals.part_bounds G 3 3
  let reduced := T.emptyInput (by omega : 0<n) (by omega : 0<m) (by omega) (by omega) data empty
  have reach : Reach T.graph c := fun u v hu hv => T.compactReach u v
    (connected _ _ ((T.ordinary _).mp hu) ((T.ordinary _).mp hv))
  let out := localRowsWithCalls (@centers) lo.1 lo.2 price reduced (T.noDirect nodirect) reach rfl
    (fun s lower => next s (lower.trans_eq (T.physicalScore c))) (@fee)
  let back (rows : Rows T.graph c 2) : Rows G c 2 :=
    ⟨T.counts rows.paths,(T.recover c ⟨rows.paths,rows.optimal⟩).property,by
      intro z mem
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
      exact rows.positive a ha⟩
  exact out.recover back prep.ops (fun rows => DirectWork.restoreCharge rows.paths)

private def emptyRows (centers : MixedSharp.Classification) (hn : 3≤n) (hm : 3≤m)
    (price : ℕ) (data : FrozenInput G c price) (nodirect : NoSleeves.NoDirect c)
    (connected : ActiveEmptySolve.Reach G c) (empty : data.cut=[])
    (next : ∀s,s<score G c → ∀q,RoundedBridge.Solver s q) : Work (UnitCleanup.Rows G c 2) :=
  (emptyRowsWithCalls (@centers) hn hm price data nodirect connected empty next).actual

/-- Solve a frame with the fuel and root inherited from its caller. -/
abbrev FrameContinuation (root : GeneratorRootBits.RootCall) (N fuel : ℕ) :=
  ∀ {a b : ℕ} (ha : 3≤a) (hb : 3≤b) (J : Network a b) (d : Fin J.nE→ℕ)
    (normal : UnitFour J d), Seed (by omega : 0<a) (by omega : 0<b) J d →
    score J d < fuel → RecursivePriceScope.Frame N J d →
    RecursiveInputRegisters.FrameHistory root ⟨a,b,ha,hb,J,d,normal⟩ → Work (Rows J d 2)

section
variable {root parent : GeneratorRootBits.RootCall} {N fuel : ℕ}
    (short : score parent.graph parent.capacity < fuel+1)
    (frame : RecursivePriceScope.Frame N parent.graph parent.capacity)
    (history : RecursiveInputRegisters.FrameHistory root parent)
    (next : FrameContinuation root N fuel)
    (rank : ℕ) (smaller : rank < score parent.graph parent.capacity) (queue : ℕ)

/-- Dispatch the selected bridge child with its inherited queue and extended history. -/
def bridgeNext : RoundedBridge.Solver rank queue := by
  intro a b ha hb J d normal one seed eq width pending
  exact next ha hb J d normal seed ((eq.trans_lt smaller).trans_le (Nat.le_of_lt_succ short))
    (RecursivePriceScope.bridge_frame frame d smaller eq width)
    (.bridge history (eq.trans_lt smaller) (eq.symm ▸ width))

/-- The dispatched child has the supplied unit capacities, rank and queue bound.
Its entire work record is the continuation's result at the extended frame. -/
theorem bridgeNext_spec {a b : ℕ} (ha : 3≤a) (hb : 3≤b) (J : Network a b)
    (d : Fin J.nE→ℕ) (normal : UnitFour J d) (one : ∀j,d j=1)
    (seed : Seed (by omega : 0<a) (by omega : 0<b) J d) (eq : score J d=rank)
    (width : 1+J.nV+11*J.nE≤20*(rank+1)) (pending : seed.vs.length≤queue) :
    ∃ (childShort : score J d < fuel) (childFrame : RecursivePriceScope.Frame N J d)
      (seen : RecursiveInputRegisters.FrameHistory root ⟨a,b,ha,hb,J,d,normal⟩),
      (∀j,d j=1) ∧ score J d=rank ∧ rank < score parent.graph parent.capacity ∧
      seed.vs.length≤queue ∧
      bridgeNext (parent:=parent) short frame history (@next) rank smaller queue ha hb J d normal one seed eq width pending =
        next ha hb J d normal seed childShort childFrame seen := by
  exact ⟨(eq.trans_lt smaller).trans_le (Nat.le_of_lt_succ short), RecursivePriceScope.bridge_frame frame d smaller eq width,
    .bridge history (eq.trans_lt smaller) (eq.symm ▸ width), one, eq, smaller, pending, rfl⟩
end

/-- The actual physical leaf continuation in one recursive frame. -/
def frameLeaves {root : GeneratorRootBits.RootCall} (centers : MixedSharp.Classification)
    {N fuel : ℕ} (hn : 3≤n) (hm : 3≤m) (G : Network n m) (c : Fin G.nE→ℕ)
    (normal : UnitFour G c) (short : score G c<fuel+1)
    (frame : RecursivePriceScope.Frame N G c)
    (history : RecursiveInputRegisters.FrameHistory root ⟨n,m,hn,hm,G,c,normal⟩)
    (next : FrameContinuation root N fuel) :
    MixedMeasuredFrame.Leaves n m (ForkTagPotential.mass G c) (score G c) :=
  fun _H _d _base _old _mass lower J z price data nd reach _child below => by
    let r : Work (UnitCleanup.Rows J z 2) := if empty : data.cut=[] then
      emptyRows (@centers) hn hm price data nd reach empty (fun s smaller q =>
        bridgeNext (parent:=⟨n,m,hn,hm,G,c,normal⟩) short frame history (@next)
          s (smaller.trans_le (below.trans lower)) q)
      else RoundedFrozenPhysical.read hn hm price data nd reach empty
    exact ⟨⟨r.value.paths,r.value.optimal⟩,r.ops⟩

/-- One complete warm frame, retaining its erased survey before projecting
the ordinary work record. This same function is used at every fuel. -/
def surveyFrame {root : GeneratorRootBits.RootCall} (centers : MixedSharp.Classification)
    {N fuel : ℕ} (hn : 3≤n) (hm : 3≤m) (G : Network n m) (c : Fin G.nE→ℕ)
    (normal : UnitFour G c) (seed : Seed (by omega : 0<n) (by omega : 0<m) G c)
    (short : score G c<fuel+1) (frame : RecursivePriceScope.Frame N G c)
    (history : RecursiveInputRegisters.FrameHistory root ⟨n,m,hn,hm,G,c,normal⟩)
    (next : FrameContinuation root N fuel) :=
  RoundedRankedWarm.surveyed (by omega) (by omega) (1+G.nV+11*G.nE) G c seed.vs
    (Archive.empty G c) normal seed.base seed.cost seed.cache (ForkTagPotential.unit_bound G c normal.1)
    (frameLeaves (@centers) hn hm G c normal short frame history (@next))

/-- A recursive frame returns the actual charge of its selected connected
leaves. The frame retains the fork queue and the direct-edge/component
accounting of the mixed generator. Every bridge child inherits the same
initial size parameter through the physical score and its queue setup. -/
private def driveFrom (root : GeneratorRootBits.RootCall) (centers : MixedSharp.Classification) {N : ℕ} :
    (fuel : ℕ) → ∀ {n m : ℕ} (hn : 3≤n) (hm : 3≤m) (G : Network n m) (c : Fin G.nE→ℕ),
      (normal : UnitFour G c) → Seed (by omega : 0<n) (by omega : 0<m) G c →
      score G c < fuel → RecursivePriceScope.Frame N G c →
      RecursiveInputRegisters.FrameHistory root ⟨n,m,hn,hm,G,c,normal⟩ → Work (UnitCleanup.Rows G c 2)
  | 0,_,_,_,_,_,_,_,_,short,_,_ => False.elim (by omega)
  | f+1,n,m,hn,hm,G,c,normal,seed,short,frame,history => by
    let out := surveyFrame (@centers) hn hm G c normal seed short frame history
      (fun {_ _} ha hb J d shape child lower scope seen =>
        driveFrom root (@centers) f ha hb J d shape child lower scope seen)
    exact ⟨out.1,out.2.ops⟩

/-- Start a fresh history for this graph. The proof passed to each recursive
call certifies that its frame descends from this same root. -/
def drive (centers : MixedSharp.Classification) {N : ℕ} (fuel : ℕ)
    {n m : ℕ} (hn : 3≤n) (hm : 3≤m) (G : Network n m) (c : Fin G.nE→ℕ)
    (normal : UnitFour G c) (seed : Seed (by omega : 0<n) (by omega : 0<m) G c)
    (short : score G c < fuel) (frame : RecursivePriceScope.Frame N G c) :
    Work (UnitCleanup.Rows G c 2) :=
  driveFrom ⟨n,m,hn,hm,G,c,normal⟩ (@centers) fuel hn hm G c normal seed short frame .root

/-- The measured input actually supplied to the initial frame. -/
def initialSeed (pn : 0<n) (pm : 0<m) (G : Network n m) (c : Fin G.nE→ℕ) :
    Work (Seed pn pm G c) := by
  let out := RoundedScalar.report pn pm c
  let seed : Seed pn pm G c := ⟨List.finRange G.nV,out.value.2,
    fun v gone => (gone (List.mem_finRange v)).elim,
    attained pn pm ((RoundedScalar.scalar_value pn pm c).symm : _ = out.value.2)⟩
  exact ⟨seed,out.ops+(2*G.nV+8)⟩

theorem initial_short (G : Network n m) (c : Fin G.nE→ℕ) (normal : UnitFour G c) :
    score G c<G.nV+11*G.nE+1 := by
  have cap : (∑j,c j)≤G.nE := (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => normal.1 j)).trans_eq (by simp)
  have ord := ForkTagPotential.mass_le G c
  rw [ForkTagPotential.mass_eq] at ord
  dsimp only [score]; omega

/-- Open the root with a single rounded price, then start the same driver
used after each physical bridge. -/
private def rows (centers : MixedSharp.Classification) (hn : 3≤n) (hm : 3≤m) (G : Network n m)
    (c : Fin G.nE→ℕ) (normal : UnitFour G c) : Work (UnitCleanup.Rows G c 2) := by
  let first := initialSeed (by omega) (by omega) G c
  let tree := drive (@centers) (G.nV+11*G.nE+1) hn hm G c normal first.value (initial_short G c normal)
    (RecursivePriceScope.root_frame G c normal.1)
  exact ⟨tree.value,first.ops+tree.ops⟩

def solve (centers : MixedSharp.Classification) (hn : 3≤n) (hm : 3≤m) (G : Network n m)
    (c : Fin G.nE→ℕ) (normal : UnitFour G c) : Work (ForkGridPhase.Answer G c 2) :=
  let r := rows (@centers) hn hm G c normal
  ⟨⟨r.value.paths,r.value.optimal⟩,r.ops⟩

theorem solve_positive (centers : MixedSharp.Classification) (hn : 3≤n) (hm : 3≤m) (G : Network n m)
    (c : Fin G.nE→ℕ) (normal : UnitFour G c) :
    ∀z∈(solve (@centers) hn hm G c normal).value.val,0<z.2 :=
  (rows (@centers) hn hm G c normal).value.positive

end Multiflow.DoubleClique.Island.RoundedMixed

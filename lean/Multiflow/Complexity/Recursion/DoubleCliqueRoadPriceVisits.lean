import Multiflow.Complexity.Registers.DoubleCliqueRecursiveScalarInput
import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedMidpointLeaf

/-! Each road-pairing test asks for the price of the graph built from its
candidate roads. The scan stops at its first success. A single available
pairing is accepted without a price call. Record the tested road lists in
order and recover the complete measured result of the original recursion. -/
namespace Karzanov.DoubleClique.RoadPriceVisits

open Karzanov.AlgorithmArithmeticSparse
open Island Island.TwoSide.SmallPartDriver OptimizedPricing GeneratorAssembly
open OptimizedPricing.RecursivePriceScope RecursiveInputRegisters
open private scan choose run tablePrice small scalar from Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedMidpointLeaf
open private nodeFee from Multiflow.Algorithm.TerminalCuts.DoubleCliqueMidpointSquareWork

variable {r : ℕ} [NeZero r] {Q : Network 2 r}

/-- Erasing the query list leaves the usual measured result. -/
structure Logged (Q : Network 2 r) (α : Type) where
  result : Work α
  tested : List (List (Road Q))

private def scanLog (base : ℕ) : List (List (Road Q)) → Logged Q (Option (List (Road Q)))
  | [] => ⟨⟨none,0⟩,[]⟩
  | candidate::rest =>
    let price := tablePrice (MidpointSquareWork.indexedTopology Q candidate)
    if price.value=base then ⟨⟨some candidate,price.ops⟩,[candidate]⟩
    else
      let later := scanLog base rest
      ⟨⟨later.result.value,price.ops+later.result.ops⟩,candidate::later.tested⟩

private def chooseLog (base : ℕ) : List (List (Road Q)) → Logged Q (Option (List (Road Q)))
  | [only] => ⟨⟨some only,0⟩,[]⟩
  | choices => scanLog base choices

private structure FromChoices (choices : List (List (Road Q))) (x : Logged Q (Option (List (Road Q)))) :
    Prop where
  tested : ∀ p∈x.tested, p∈choices
  chosen : ∀ p, x.result.value=some p → p∈choices

private theorem scan_correct (base : ℕ) (choices : List (List (Road Q))) :
    (scanLog base choices).result=scan base choices ∧ FromChoices choices (scanLog base choices) := by
  induction choices with
  | nil => exact ⟨rfl,⟨by simp [scanLog],by simp [scanLog]⟩⟩
  | cons p ps ih =>
    rcases ih with ⟨same, origin⟩
    by_cases hit : (tablePrice (MidpointSquareWork.indexedTopology Q p)).value=base
    · simp only [scanLog,scan,if_pos hit,Nat.add_zero]
      exact ⟨trivial,⟨by simp,by simp +contextual⟩⟩
    · simp only [scanLog,scan,if_neg hit,Nat.add_zero]
      refine ⟨by rw [same],⟨?_,?_⟩⟩
      · intro t mem
        rcases List.mem_cons.mp mem with h|h
        · exact List.mem_cons.mpr (.inl h)
        · exact List.mem_cons_of_mem _ (origin.tested _ h)
      · exact fun t h => List.mem_cons_of_mem _ (origin.chosen t h)

private theorem choose_correct (base : ℕ) (choices : List (List (Road Q))) :
    (chooseLog base choices).result=choose base choices ∧ FromChoices choices (chooseLog base choices) := by
  cases choices with
  | nil => exact scan_correct base []
  | cons p ps =>
    cases ps with
    | nil => exact ⟨rfl,⟨by simp [chooseLog],by simp [chooseLog]⟩⟩
    | cons t ts => exact scan_correct base (p::t::ts)

/-- The list accounts for the entire charge of each scan, including prices
of candidates rejected before the first successful one. -/
private theorem scan_charge (base : ℕ) (choices : List (List (Road Q))) :
    (scan base choices).ops =
      ((scanLog base choices).tested.map fun p =>
        (tablePrice (MidpointSquareWork.indexedTopology Q p)).ops).sum := by
  induction choices with
  | nil => rfl
  | cons p ps ih =>
    by_cases hit : (tablePrice (MidpointSquareWork.indexedTopology Q p)).value=base <;>
      simp [scan,scanLog,hit,ih]

/-- Follow the same vertex, choice and stopping branches as the measured
solver. The ordered list concatenates all calls at the current vertex with
those on the continuation that was actually chosen. -/
private def runLog (base : ℕ) : List (Fin Q.nV) → List (Road Q) → Logged Q (Option (Counts Q))
  | [],rows =>
    let out := RoadEmit.scan rows
    ⟨⟨out.value,out.ops⟩,[]⟩
  | v::vs,rows =>
    if o : Ordinary Q v then
      let q := chooseLog base (options rows v o)
      let fee := nodeFee rows
      match q.result.value with
      | none => ⟨⟨none,q.result.ops+fee⟩,q.tested⟩
      | some child =>
        let t := runLog base vs child
        ⟨⟨t.result.value,q.result.ops+fee+t.result.ops⟩,q.tested++t.tested⟩
    else
      let t := runLog base vs rows
      ⟨⟨t.result.value,8*(r+3)+t.result.ops⟩,t.tested⟩

private theorem run_correct (base : ℕ) (vs : List (Fin Q.nV)) (rows : List (Road Q)) :
    (runLog base vs rows).result=run base vs rows := by
  induction vs generalizing rows with
  | nil => rfl
  | cons v vs ih =>
    by_cases o : Ordinary Q v
    · simp only [runLog,run,dif_pos o,(choose_correct base (options rows v o)).1]
      cases (choose base (options rows v o)).value with
      | none => rfl
      | some child => simp only [ih]
    · simp only [runLog,run,dif_neg o,ih]

private theorem run_classified (c : Fin Q.nE→ℕ) (base : ℕ) (vs : List (Fin Q.nV)) (rows : List (Road Q))
    (arrived : RoadState Q c vs rows) :
    ∀ p∈(runLog base vs rows).tested, ∃ ws, RoadState Q c ws p := by
  induction vs generalizing rows with
  | nil => simp [runLog]
  | cons v vs ih =>
    by_cases o : Ordinary Q v
    · let q := chooseLog base (options rows v o)
      have orig := (choose_correct base (options rows v o)).2
      have atVertex (p) (mem : p∈q.tested) : ∃ ws, RoadState Q c ws p :=
        ⟨vs,.candidate o arrived (orig.tested p mem)⟩
      simp only [runLog,dif_pos o]
      change ∀ p∈(match q.result.value with
        | none => (⟨⟨none,q.result.ops+nodeFee rows⟩,q.tested⟩ : Logged Q (Option (Counts Q)))
        | some child =>
          let t := runLog base vs child
          ⟨⟨t.result.value,q.result.ops+nodeFee rows+t.result.ops⟩,q.tested++t.tested⟩).tested, _
      cases h : q.result.value with
      | none => exact atVertex
      | some child =>
        intro p mem
        rcases List.mem_append.mp mem with here|later
        · exact atVertex p here
        · exact ih _ (.candidate o arrived (orig.chosen child h)) p later
    · simp only [runLog,dif_neg o]
      exact ih _ (.skip arrived)

private def priceCharge (ps : List (List (Road Q))) :=
  (ps.map fun p => (tablePrice (MidpointSquareWork.indexedTopology Q p)).ops).sum

private theorem choose_charge (base : ℕ) (choices : List (List (Road Q))) :
    (chooseLog base choices).result.ops = priceCharge (chooseLog base choices).tested := by
  cases choices with
  | nil => rfl
  | cons p ps =>
    cases ps with
    | nil => rfl
    | cons t ts => exact (congrArg Work.ops (scan_correct base (p::t::ts)).1).trans (scan_charge _ _)

/-- The other operations are road emission at the end, the fee for preparing
a vertex's alternatives, and the cost of skipping a terminal vertex. -/
private def overhead (base : ℕ) : List (Fin Q.nV) → List (Road Q) → ℕ
  | [],rows => (RoadEmit.scan rows).ops
  | v::vs,rows =>
    if o : Ordinary Q v then
      match (choose base (options rows v o)).value with
      | none => nodeFee rows
      | some child => nodeFee rows+overhead base vs child
    else 8*(r+3)+overhead base vs rows

private theorem charge_eq (base : ℕ) (vs : List (Fin Q.nV)) (rows : List (Road Q)) :
    (runLog base vs rows).result.ops = overhead base vs rows + priceCharge (runLog base vs rows).tested := by
  induction vs generalizing rows with
  | nil => simp [runLog,overhead,priceCharge]
  | cons v vs ih =>
    by_cases o : Ordinary Q v
    · have localCharge := choose_charge base (options rows v o)
      simp only [runLog,overhead,dif_pos o,←(choose_correct base (options rows v o)).1]
      cases (chooseLog base (options rows v o)).result.value with
      | none => exact (congrArg (·+nodeFee rows) localCharge).trans (Nat.add_comm ..)
      | some child =>
        dsimp only
        rw [localCharge, ih child]
        simp only [priceCharge,List.map_append,List.sum_append]
        omega
    · simp only [runLog,overhead,dif_neg o,ih,Nat.add_assoc]

/-- All prices paid by the pairing run, in call order. -/
def visits (Q : Network 2 r) (c : Fin Q.nE→ℕ) (base : ℕ) :=
  runLog base (List.finRange Q.nV) (initial Q c)

/-- The recorder returns exactly the solver's paths and operation counter,
and every price recorded from the initial roads has a reachable road state. -/
theorem run_visits (Q : Network 2 r) (c : Fin Q.nE→ℕ) (base : ℕ) :
    (visits Q c base).result=run base (List.finRange Q.nV) (initial Q c) ∧
    ∀ p∈(visits Q c base).tested, ∃ vs, RoadState Q c vs p :=
  ⟨run_correct _ _ _, run_classified _ _ _ _ .start⟩

/-- The sum of the prices in the log accounts for all work of the original
routine apart from the three explicit road-handling charges above. -/
theorem run_charge (Q : Network 2 r) (c : Fin Q.nE→ℕ) (base : ℕ) :
    (run base (List.finRange Q.nV) (initial Q c)).ops =
      overhead base (List.finRange Q.nV) (initial Q c)+priceCharge (visits Q c base).tested :=
  (congrArg Work.ops (run_visits Q c base).1.symm).trans (charge_eq _ _ _)

abbrev Query (r : ℕ) := (H : Network 2 r) × (Fin H.nE → ℕ)

private def roadCalls (Q : Network 2 r) (c : Fin Q.nE→ℕ) (base : ℕ) : List (Query r) :=
  (visits Q c base).tested.map fun p => ⟨MidpointSquareWork.indexedTopology Q p,fun _ => 1⟩

/-- Ordered scalar queries in the square solver. Degree reduction makes one
additional call on its child to initialize the subsequent search price. -/
def squareCalls (Q : Network 2 r) (c : Fin Q.nE→ℕ) (eu : InnerEuler Q c) (base : ℕ) : List (Query r) :=
  if MidpointGridLeaf.Four Q c then roadCalls Q c base else
    let H := BoundedReduction.child c eu
    let d := BoundedReduction.capacity c eu
    let price := RoundedScalar.report (G:=H) (by decide) (Nat.pos_of_ne_zero (NeZero.ne r)) d
    ⟨H,d⟩::roadCalls H d price.value.2

private theorem road_mem (Q : Network 2 r) (c : Fin Q.nE→ℕ) (base : ℕ)
    (q : Query r) (seen : q∈roadCalls Q c base) :
    ∃ vs p, RoadState Q c vs p ∧ q=⟨MidpointSquareWork.indexedTopology Q p,fun _ => 1⟩ := by
  obtain ⟨p,mem,eq⟩ := List.mem_map.mp seen
  obtain ⟨vs,h⟩ := (run_visits Q c base).2 p mem
  exact ⟨vs,p,h,eq.symm⟩

/-- Each query in an actual square run supplies its own classification
for the recursive bit bound, including rejected candidates and the first
price query on a degree-reduced child. -/
theorem square_visits (Q : Network 2 r) (c : Fin Q.nE→ℕ) (eu : InnerEuler Q c) (base : ℕ)
    (q : Query r) (seen : q∈squareCalls Q c eu base) : SquareProbe Q c eu q.1 q.2 := by
  unfold squareCalls at seen
  split at seen
  · obtain ⟨_,_,state,rfl⟩ := road_mem _ _ _ _ seen
    exact .candidate state
  · rcases List.mem_cons.mp seen with first|later
    · subst q
      exact .normalized
    · obtain ⟨_,_,state,rfl⟩ := road_mem _ _ _ _ later
      exact .normalizedCandidate state

/-- A price call recovered from a connected square run can be passed directly
to the original-input polynomial width theorem. -/
theorem connected_queries {x : GeneratorRootBits.RootCall} {J : Network x.red x.blue} {z : Fin J.nE→ℕ}
    {cached : ℕ} (data : LiveCore.FrozenInput J z cached)
    (cheaper : BridgeMassOrder.score J z≤BridgeMassOrder.score x.graph x.capacity)
    (origin : SquareInput data Q) {c : Fin Q.nE→ℕ} (unit : ∀e,c e≤1) (eu : InnerEuler Q c)
    (base : ℕ) (q : Query r) (seen : q∈squareCalls Q c eu base) : RootProbe x q.1 q.2 :=
  .square data cheaper origin (Nat.pos_of_ne_zero (NeZero.ne r)) unit eu (square_visits _ _ _ _ _ seen)

open private dims resized from Multiflow.Existence.Bridges.DoubleCliqueBridgeRichCompact

/-- The other source of square runs is a rich bridge shore. Its reindexed
physical graph has its own terminal count and its own unit capacities. -/
theorem shore_queries {x : GeneratorRootBits.RootCall} {J : Network x.red x.blue} {z : Fin J.nE→ℕ}
    {cached : ℕ} (data : LiveCore.FrozenInput J z cached)
    (cheaper : BridgeMassOrder.score J z≤BridgeMassOrder.score x.graph x.capacity)
    (e side flag) {s : ℕ} (hs : 0<s) (tag) (base : ℕ) :
    let J' := Pooling.network (shoreGraph J) tag
    let bank := BridgeRouting.bankCapacity (G:=shoreGraph J) z e side flag
    let P := shoreSquare (J:=J) z e side flag hs tag
    let eu := richEuler hs J' bank
    letI : NeZero (resized J' bank).value.blue := ⟨(dims hs J' bank).2.ne'⟩
    ∀ q∈squareCalls P (fun _ => 1) eu base, RootProbe x q.1 q.2 := by
  let J' := Pooling.network (shoreGraph J) tag
  let bank := BridgeRouting.bankCapacity (G:=shoreGraph J) z e side flag
  letI : NeZero (resized J' bank).value.blue := ⟨(dims hs J' bank).2.ne'⟩
  dsimp only
  intro q seen
  exact .rich data cheaper e side flag hs tag (square_visits _ _ _ _ _ seen)

def queryCharge (q : Query r) : ℕ :=
  (RoundedScalar.report (G:=q.1) (by decide) (Nat.pos_of_ne_zero (NeZero.ne r)) q.2).ops

private theorem road_charge (Q : Network 2 r) (c : Fin Q.nE→ℕ) (base : ℕ) :
    ((roadCalls Q c base).map queryCharge).sum=priceCharge (visits Q c base).tested := by
  simp only [roadCalls,List.map_map,Function.comp_def,queryCharge,priceCharge,tablePrice]

private def smallOverhead (Q : Network 2 r) (c : Fin Q.nE→ℕ) (base : ℕ) :=
  overhead base (List.finRange Q.nV) (initial Q c)+8*(Q.nE+Q.nV+1)

private theorem small_charge (Q : Network 2 r) (c : Fin Q.nE→ℕ) (unit : ∀e,c e≤1)
    (eu : InnerEuler Q c) (four : MidpointGridLeaf.Four Q c) (base : ℕ) (same : scalar Q c=base) :
    (small Q c unit eu four base same).ops=smallOverhead Q c base+((roadCalls Q c base).map queryCharge).sum := by
  change (run base (List.finRange Q.nV) (initial Q c)).ops+8*(Q.nE+Q.nV+1)=_
  rw [run_charge,road_charge]
  unfold smallOverhead
  omega

/-- All operations of the actual square solver split into the measured
rounded scalar calls in the log and the explicit road-handling operations. -/
theorem square_charge (Q : Network 2 r) (c : Fin Q.nE→ℕ) (unit : ∀e,c e≤1)
    (eu : InnerEuler Q c) (base : ℕ) (same : scalar Q c=base) :
    (RoundedMidpointLeaf.square Q c unit eu base same).ops =
      ((squareCalls Q c eu base).map queryCharge).sum +
        (if MidpointGridLeaf.Four Q c then smallOverhead Q c base else
          let H := BoundedReduction.child c eu
          let d := BoundedReduction.capacity c eu
          let seed := RoundedScalar.report (G:=H) (by decide) (Nat.pos_of_ne_zero (NeZero.ne r)) d
          smallOverhead H d seed.value.2) := by
  by_cases four : MidpointGridLeaf.Four Q c
  · rw [RoundedMidpointLeaf.square,dif_pos four,squareCalls,if_pos four,if_pos four,small_charge,Nat.add_comm]
  · simp only [RoundedMidpointLeaf.square,dif_neg four,squareCalls,if_neg four,List.map_cons,List.sum_cons]
    rw [small_charge]
    unfold queryCharge
    dsimp only
    omega

open private snapshot snapshot_eq from Multiflow.Optimization.Pricing.DoubleCliqueIndexedSquare

/-- A canonical bank prices the graph after copying its edge table into a
vector. The copy preserves the graph, so the same input witness applies. -/
theorem snapshot_input {n m : ℕ} {J : Network n m} {z : Fin J.nE→ℕ} {cached : ℕ}
    {data : LiveCore.FrozenInput J z cached} {s : ℕ} {H : Network 2 s}
    (source : SquareInput data H) : SquareInput data (snapshot H) :=
  (snapshot_eq H).symm ▸ source

/-- Apply one width to all Newton coordinates, seed construction and scalar
readout operations in every query recorded during this square run. -/
def CallWidths (Q : Network 2 r) (d : Fin Q.nE→ℕ) (eu : InnerEuler Q d) (base W : ℕ) : Prop :=
  ∀ q∈squareCalls Q d eu base,
    (∀ v : ℚ, NewtonRead q.1 q.2 v → v.num.natAbs.size≤W ∧ v.den.size≤W) ∧
    RecursiveScalarInput.SeedRegisters q.1 W ∧ ∃ ha hb, ScalarReadRegisters.Registers (G:=q.1) ha hb q.2 W

open GeneratorRootBits

/-- In each frame reached from the original input, the same width covers
the queries of every connected square and rich bridge shore. -/
def FromOriginal {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE→ℕ) (W : ℕ) : Prop :=
  ∀ (root : RootCall),
    (root∈generalCalls hn hm G c ∨ ∃ even : InnerEuler G c,
      root∈finishCalls hn hm G c even (RoundedOriginalSolver.certificate hn hm c)) →
    ∀ {frame : RootCall}, FrameHistory root frame →
    ∀ {J : Network frame.red frame.blue} {z : Fin J.nE→ℕ} {cached : ℕ}
      (data : LiveCore.FrozenInput J z cached),
      BridgeMassOrder.score J z≤BridgeMassOrder.score frame.graph frame.capacity →
      (∀ {s : ℕ} [NeZero s] {H : Network 2 s}, SquareInput data H →
        ∀ (d : Fin H.nE→ℕ), (∀e,d e≤1) → ∀ (eu : InnerEuler H d) (base : ℕ), CallWidths H d eu base W) ∧
      (∀ (e side flag) {s : ℕ} (hs : 0<s) (tag) (base : ℕ),
        let H := Pooling.network (shoreGraph J) tag
        let bank := BridgeRouting.bankCapacity (G:=shoreGraph J) z e side flag
        letI : NeZero (resized H bank).value.blue := ⟨(dims hs H bank).2.ne'⟩
        CallWidths (shoreSquare (J:=J) z e side flag hs tag) (fun _ => 1) (richEuler hs H bank) base W)

/-- Choose the polynomial before the root, bridge history, square graph or
road list is known. Each recorded query inherits its bound from its run. -/
theorem original_lengths :
    ∃ C k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE→ℕ),
      FromOriginal hn hm G c (C*(InputPolynomial.input G c)^k) := by
  obtain ⟨C,k,all⟩ := RecursiveScalarInput.original_query_with_seed
  refine ⟨C,k,?_⟩
  intro n m hn hm G c
  unfold FromOriginal
  intro root actual frame reached J z cached data cheaper
  constructor
  · intro s inst H origin d unit eu base q seen
    exact all hn hm G c root actual reached (connected_queries data cheaper origin unit eu base q seen)
  · intro e side flag s hs tag base
    dsimp only [CallWidths]
    intro q seen
    exact all hn hm G c root actual reached (shore_queries data cheaper e side flag hs tag base q seen)

end Karzanov.DoubleClique.RoadPriceVisits

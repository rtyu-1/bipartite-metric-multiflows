import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedSquareVisits
import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedFramePricing
import Multiflow.Algorithm.TerminalCuts.DoubleCliqueCanonicalPriceInputs
import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedCatalogVisits

/-! The square inputs of an actual connected component. The readers distinguish
the inherited local price, a mandatory initial label, and the indexed-bank
shortcut for an exhausted direct peel. -/
namespace Karzanov.DoubleClique.Island.RoundedMixed.FrameVisits
open GeneratorRootBits RecursiveInputRegisters OptimizedPricing BridgeMassOrder Frozen LocalReports CanonicalCuts.ColorTable
open SelectorPriceVisits (Query)
open private redTag blueTag from Multiflow.Results.Unweighted.DoubleCliqueColorPartition
open private squareTag from Multiflow.Algorithm.TerminalCuts.DoubleCliqueMidpointSquare
open private baseReport from Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedCanonicalLeaf
open private dims from Multiflow.Existence.Bridges.DoubleCliqueBridgeRichCompact
open private frozenInstance frozenVertices asTwo from Multiflow.Complexity.Registers.DoubleCliqueRecursiveInputRegisters
open private doubledCeiling from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenUnitReports

structure SquareSite (frame : RootCall) where
  blue : ℕ
  pos : 0<blue
  graph : Network 2 blue
  cap : Fin graph.nE→ℕ
  even : InnerEuler graph cap
  base : ℕ
  initial : Bool
  legal : ∀ {H d}, SquareProbe graph cap even H d → RootProbe frame H d

def SquareSite.reads {frame} (s : SquareSite frame) : List (Query 2 s.blue) :=
  letI : NeZero s.blue := ⟨s.pos.ne'⟩
  (if s.initial then [⟨s.graph,s.cap⟩] else []) ++ RoundedMidpointLeaf.Visits.square s.graph s.cap s.even s.base

theorem SquareSite.read_input {frame} (s : SquareSite frame) (q : Query 2 s.blue) (hit : q∈s.reads) :
    RootProbe frame q.1 q.2 := by
  letI : NeZero s.blue := ⟨s.pos.ne'⟩
  rcases List.mem_append.mp hit with seed|roads
  · change q∈(if s.initial=true then [⟨s.graph,s.cap⟩] else [] : List (Query 2 s.blue)) at seed
    split at seed <;> simp_all
    subst q
    exact s.legal .base
  · exact s.legal (RoundedMidpointLeaf.Visits.square_input _ _ _ _ q roads)

private def indexed {frame : RootCall} {r : ℕ} (hr : 0<r) (Q : Network 2 r)
    (eu : InnerEuler Q (fun _ => 1)) (legal : ∀ {H d}, SquareProbe Q (fun _ => 1) eu H d → RootProbe frame H d) :
    SquareSite frame := by
  letI : NeZero r := ⟨hr.ne'⟩
  let remaining := (DirectPeel.prepare Q (fun _ => 1) 1).value.capacity
  exact ⟨r,hr,Q,fun _ => 1,eu,(baseReport Q).value,decide (¬∀e,remaining e=0),@legal⟩

section
variable {root : RootCall} {N f : ℕ} {centers : MixedSharp.Classification}
    {p : Invocation root N (f+1)} (x : Component (@centers) p)

private abbrev reduced := (ActiveTerminals.prepare x.leaf.graph 3 3).value

private theorem dims3 : 3≤(reduced x).red ∧ 3≤(reduced x).blue := by
  simpa only [Nat.min_eq_left p.frame.largeRed,Nat.min_eq_left p.frame.largeBlue]
    using ActiveTerminals.part_bounds x.leaf.graph 3 3

private theorem cheaper : score x.leaf.graph x.leaf.capacity≤score p.frame.graph p.frame.capacity :=
  x.price.trans (endpoint (@centers) p).cheaper

private def midpoint := MidpointLeafWork.probe (reduced x).graph x.leaf.capacity
  ⟨0,by have := (dims3 x).1; omega⟩ ⟨0,by have := (dims3 x).2; omega⟩ x.leaf.price

/-- Reuse exactly the selected midpoint's two terminal indices and inherited
price. The midpoint probe computes terminal masses without an oracle call. -/
private def midpointSite : SquareSite p.frame := by
  let T := reduced x
  let s := (midpoint x).value
  let tag := squareTag s.red s.blue
  let Q := Pooling.network T.graph tag
  have e0 : InnerEuler x.leaf.graph x.leaf.capacity := fun v hv => by rw [x.data.normal.2 v hv]; decide
  let eu := Pooling.innerEuler T.graph tag x.leaf.capacity (T.euler x.leaf.capacity e0)
  exact ⟨2,by decide,Q,x.leaf.capacity,eu,x.leaf.price,false,fun read =>
    .square x.data (cheaper x) (.localMidpoint tag) (by decide) x.data.normal.1 eu read⟩

set_option maxHeartbeats 1600000 in
/-- Materialize the canonical solver's two copied color banks, in red/blue
order, and retain the cost shortcut on each indexed input. -/
private def canonicalSites (empty : x.data.cut=[]) (mid : (midpoint x).value.hit=false)
    (miss : (BridgeBatchSearch.run (reduced x).graph).hit=none) : List (SquareSite p.frame) := by
  let T := reduced x
  let Z := (CanonicalCuts.ColorTable.prepare T.graph).value.capacity
  let R := UnitCopyRead.graph (Pooling.network T.graph redTag) (Z false)
  let B := UnitCopyRead.graph (Pooling.network T.graph blueTag) (Z true)
  let legal := canonical_bank_queries (x:=p.frame) x.data (cheaper x)
  dsimp only at legal
  rw [RoundedCanonicalLeaf.indexedInput_eq,RoundedCanonicalLeaf.indexedInput_eq] at legal
  let h := dims3 x
  let frozen := T.emptyInput (by have := p.frame.largeRed; omega) (by have := p.frame.largeBlue; omega)
    ((by decide : 2≤3).trans h.1) ((by decide : 2≤3).trans h.2) x.data empty
  have reach : ActiveEmptySolve.Reach T.graph x.leaf.capacity := fun u v hu hv =>
    T.compactReach u v (x.reach _ _ ((T.ordinary _).mp hu) ((T.ordinary _).mp hv))
  have layout := BridgeArchiveLeaf.layout_of_miss ((by decide : 2≤3).trans h.1)
    ((by decide : 2≤3).trans h.2) (centers h.1 h.2) _ frozen (T.noDirect x.noDirect) reach frozen.loopless
    (frozen.closed ((by decide : 0<3).trans_le h.1) ((by decide : 0<3).trans_le h.2)) rfl ((midpoint x).value.same.symm.trans mid)
    ((BridgeBatchSearch.run T.graph).miss miss)
  let tables := (CanonicalCuts.ColorTable.prepare T.graph).value
  have parity : tables.parity=true := tables.tested.trans (tables.same.symm ▸ evenTest_layout layout)
  have even := (evenTest_iff tables.capacity).mp (tables.tested ▸ parity)
  have er : InnerEuler R (fun _ => 1) := by
    exact UnitCopyRead.innerEuler _ _ (Pooling.innerEuler _ redTag _ (even false))
  have eb : InnerEuler B (fun _ => 1) := by
    exact UnitCopyRead.innerEuler _ _ (Pooling.innerEuler _ blueTag _ (even true))
  exact [indexed ((by decide : 0<3).trans_le h.1) R er (legal.1 er),
    indexed ((by decide : 0<3).trans_le h.2) B eb (legal.2 eb)]

private def richSite (cut : BridgeBatchSearch.Cut (reduced x).graph) (side : Bool)
    {r : ℕ} (hr : 0<r) (tag : Terminal (reduced x).red (reduced x).blue → Terminal 2 r) :
    SquareSite p.frame := by
  let T := reduced x
  let bank := BridgeRouting.bankCapacity (G:=T.graph) x.leaf.capacity cut.edge cut.side side
  let P := Pooling.network T.graph tag
  let H := richGraph hr P bank
  let eu := richEuler hr P bank
  exact indexed (dims hr P bank).2 H eu (fun read => .rich x.data (cheaper x) cut.edge cut.side side hr tag read)

/-- Reconstruct the actual rich pair from the saved bank, and retain the
color chosen by the first terminal. Opposite-color pairs never enter the
two-pole solver. -/
private def richSites (cut : BridgeBatchSearch.Cut (reduced x).graph) (large : Bool) : List (SquareSite p.frame) :=
  let T := reduced x
  let l := first (scores (G:=T.graph) x.leaf.capacity cut.edge cut.side).value
  let g := if large then !l else l
  let bank := BridgeRouting.bankCapacity (G:=T.graph) x.leaf.capacity cut.edge cut.side g
  match BridgeBankLedger.firstPair (BridgeBankLedger.measure T.graph bank).value.2 with
  | some (.inl a,.inl _) => [richSite x cut g (by have := (dims3 x).2; omega) (Pooling.ownerTag a)]
  | some (.inr a,.inr _) => [richSite x cut g (by have := (dims3 x).1; omega) (fun t => Pooling.ownerTag a t.swap)]
  | _ => []

/-- Inspect the same midpoint, physical-bridge guard and erased bridge
callback log as the component solver. -/
noncomputable def emptySquares (empty : x.data.cut=[]) : List (SquareSite p.frame) :=
  if known : (midpoint x).value.hit=true then [midpointSite x] else
  match found : (BridgeBatchSearch.run (reduced x).graph).hit with
  | none => canonicalSites x empty (Bool.eq_false_iff.mpr known) found
  | some cut => (componentCalls (@centers) p x empty).flatMap fun
    | .rich flag => richSites x cut flag
    | _ => []

/-- Each physical block is solved on its compact edge table. Center blocks
use the first owner of the compact active terminals and midpoint blocks
obtain a fresh starting label on their two-by-two table. -/
private noncomputable def frozenSite {U fallback}
    (block : Frozen.PhysicalBlock (frozenInstance x.data) U fallback)
    (owned : (∀ f∈minimizers x.leaf.graph x.leaf.capacity,f.val U.minVertex=.center) → HasOwner block.graph block.caps) : List (SquareSite p.frame) := by
  classical
  rcases block with ⟨a,b,kind,labels,active⟩
  cases kind with
  | center primal =>
    let P : Frozen.PhysicalBlock (frozenInstance x.data) U fallback := ⟨_,_,.center primal,labels,active⟩
    let T := frozenVertices P
    let one := fun _ : Fin T.graph.nE => 1
    let even := T.euler one (UnitCopyRead.innerEuler P.graph P.caps P.innerEuler)
    have lo := ActiveTerminals.part_bounds (Frozen.CompactEdges.graph P.graph P.caps) 1 1
    have red : 0<T.red := (Nat.min_eq_left (by have := p.frame.largeRed; omega : 1≤p.frame.red)).symm.le.trans lo.1
    have blue : 0<T.blue := (Nat.min_eq_left (by have := p.frame.largeBlue; omega : 1≤p.frame.blue)).symm.le.trans lo.2
    have owns : HasOwner T.graph one := T.hasOwner one red blue
      (Frozen.CompactEdges.owner (G:=P.graph) P.caps (owned primal))
    exact match chooseOwner one owns with
      | .inl a => by
        let tag := Pooling.ownerTag (m:=T.blue) a.val
        let Q := Pooling.network T.graph tag
        let eu := Pooling.innerEuler T.graph tag one even
        exact [⟨_,blue,Q,one,eu,doubledCeiling T.graph one,false,fun read =>
          .square x.data (cheaper x) ((frozen_center_queries x.data P).1 a.val) blue (fun _ => le_rfl) eu read⟩]
      | .inr b => by
        let H := (swapParts T.graph).network
        let tag := Pooling.ownerTag (m:=T.red) b.val
        let Q := Pooling.network H tag
        let eu := Pooling.innerEuler H tag one ((swapParts T.graph).innerEuler one even)
        exact [⟨_,red,Q,one,eu,doubledCeiling H one,false,fun read =>
          .square x.data (cheaper x) ((frozen_center_queries x.data P).2 b.val) red (fun _ => le_rfl) eu read⟩]
  | midpoint a b primal =>
    let P : Frozen.PhysicalBlock (frozenInstance x.data) U fallback := ⟨_,_,.midpoint a b primal,labels,active⟩
    let Q : Network 2 2 := Frozen.CompactEdges.graph P.graph P.caps
    let one := fun _ : Fin Q.nE => 1
    let eu := UnitCopyRead.innerEuler P.graph P.caps P.innerEuler
    let start := RoundedScalar.report (G:=Q) (by decide) (by decide) one
    exact [⟨2,by decide,Q,one,eu,start.value.2,true,fun read =>
      .square x.data (cheaper x) (.frozenMidpoint P rfl) (by decide : 0<2) (fun _ => le_rfl) eu read⟩]

/-- Traverse the catalog index used to materialize and sew the selected
physical blocks. Each entry is classified from that catalog's own block. -/
noncomputable def frozenSquares (live : x.data.cut≠[]) : List (SquareSite p.frame) :=
  let B := frozenInstance x.data
  let fallback : Terminal p.frame.red p.frame.blue := .inl ⟨0,by have := p.frame.largeRed; omega⟩
  let cat := RoundedFrozenCatalog.prepare B (by have := p.frame.largeRed; omega)
    (by have := p.frame.largeBlue; omega) x.reach live fallback
  let owned (U : CutParity.Component B.G B.c) (center : ∀ f∈minimizers B.G B.c,f.val U.minVertex=.center) :
      HasOwner (cat.get U).graph (cat.get U).caps := by
    have ready := center_owner B x.data.normal x.reach live (by have := p.frame.largeRed; omega)
      (by have := p.frame.largeBlue; omega) x.noDirect (fun W => (cat.get W).specification) U center
    simp only [HasOwner,Tight,redMass,blueMass,Frozen.PhysicalBlock.terminal_degree]
    exact ready
  (List.finRange cat.index.ids.length).flatMap fun i => frozenSite x (cat.get (cat.index.equiv i)) (owned _)

noncomputable def leafSquares : List (SquareSite p.frame) :=
  if empty : x.data.cut=[] then emptySquares x empty else frozenSquares x empty

/-- Before sewing the frozen block tables, the catalog computes its
physical edge labels and the selected anchored fallback prefixes. -/
noncomputable def catalogQueries : List (Query p.frame.red p.frame.blue) :=
  if empty : x.data.cut=[] then [] else
    RoundedFrozenCatalog.queries (frozenInstance x.data) (by have := p.frame.largeRed; omega)
      (by have := p.frame.largeBlue; omega) x.reach empty (.inl ⟨0,by have := p.frame.largeRed; omega⟩)

theorem catalog_input (q : Query p.frame.red p.frame.blue) (hit : q∈catalogQueries x) :
    RootProbe p.frame q.1 q.2 := by
  unfold catalogQueries at hit
  split at hit
  · contradiction
  · exact .connected x.data (cheaper x) (RoundedFrozenCatalog.queries_direct _ _ _ _ _ _ q hit)

end

/-- Original-input register bounds for every selected square on both real
generator entry lists. No road state, normalization hypothesis or synthetic
leaf is supplied by the caller. -/
theorem original_leaf_reads :
    ∃ C k : ℕ, ∀ {a b : ℕ} (ha : 0<a) (hb : 0<b) (G : Network a b) (c : Fin G.nE→ℕ)
      (root : RootCall),
      (root∈generalCalls ha hb G c ∨ ∃ even : InnerEuler G c,
        root∈finishCalls ha hb G c even (RoundedOriginalSolver.certificate ha hb c)) →
      ∀ (centers : MixedSharp.Classification) {f : ℕ}
        (p : Invocation root (GeneratorChannels.inputSize root.graph) (f+1)),
      Reached (@centers) (initial root) p →
      ∀ (x : Component (@centers) p),
        (∀ q∈catalogQueries x, PricingRunWrites.Endpoint q.1 q.2 (C*(InputPolynomial.input G c)^k)) ∧
        ∀ (s : SquareSite p.frame), s∈leafSquares x → ∀ q∈s.reads,
          PricingRunWrites.Endpoint q.1 q.2 (C*(InputPolynomial.input G c)^k) := by
  obtain ⟨C,k,bound⟩ := PricingRunWrites.original
  refine ⟨C,k,?_⟩
  intro a b ha hb G c root opened centers f p seen x
  exact ⟨fun q hit => (bound ha hb G c).2 root opened p.history (catalog_input x q hit),
    fun s _ q read => (bound ha hb G c).2 root opened p.history (s.read_input q read)⟩

end Karzanov.DoubleClique.Island.RoundedMixed.FrameVisits

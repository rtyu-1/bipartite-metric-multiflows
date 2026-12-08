import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedLeafSites
import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedBoundaryVisits

/-! The rounded pricing sites of a mixed frame, in the order of its warm
phases, final boundary, disconnected-bin solve and physical component calls.
Recursive children have their own frame surveys and inherit their queue price. -/
namespace Karzanov.DoubleClique.Island.RoundedMixed.FrameVisits
open GeneratorRootBits RecursiveInputRegisters OptimizedPricing BridgeMassOrder ScopedFrozenBins
open LiveCore GeneratorAssembly SelectorPriceVisits
open private classified from Multiflow.Algorithm.Recursion.DoubleCliqueWarmSurveyBounds
open private midpoint midpointSite canonicalSites richSites reduced from Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedLeafSites

structure PriceSite (frame : RootCall) where
  red : ℕ
  blue : ℕ
  graph : Network red blue
  capacity : Fin graph.nE → ℕ
  valid : RootProbe frame graph capacity

def SquareSite.prices {frame} (s : SquareSite frame) : List (PriceSite frame) :=
  s.reads.attach.map fun q => ⟨_,_,q.val.1,q.val.2,s.read_input _ q.property⟩

section
variable {root : RootCall} {N f : ℕ} {centers : MixedSharp.Classification}
    (p : Invocation root N (f+1))

private noncomputable def warm : List (PriceSite p.frame) :=
  (survey (@centers) p).2.sites.out.flatMap fun site => (RoundedRankedWarm.queries site).attach.map
    fun q => ⟨_,_,q.val.1,q.val.2,classified p.frame site q.val q.property⟩

private noncomputable def boundary : List (PriceSite p.frame) :=
  let last := endpoint (@centers) p
  (RoundedLiveCore.endSets (by have := p.frame.largeRed; omega) (by have := p.frame.largeBlue; omega)
    last.graph last.cap).map fun U =>
      ⟨_,_,last.graph,BatchPriceQuery.probe last.cap U,.connected last.data last.cheaper (.batch U)⟩

/-- A disconnected post-peel graph computes one shared label before its
bin IDs are traversed, even when no bin contributes a nonempty path. -/
private noncomputable def binLabel : List (PriceSite p.frame) := by
  let z := endpoint (@centers) p
  let hn : 0<p.frame.red := by have := p.frame.largeRed; omega
  let hm : 0<p.frame.blue := by have := p.frame.largeBlue; omega
  let a := (DirectPeel.prepare z.graph z.cap 2).value
  let T := (LiveCore.prepare z.graph a.capacity).value
  if (FrozenConnectivity.measured T.graph).value then exact [] else
    let d := T.transport hn hm (a.unit z.data.normal.1) (fun v ord =>
      Or.inr ((a.degrees v ord).trans (z.data.normal.2 v ord)))
      (fun pin good v ord _ => z.data.core pin (a.minimizers_eq ▸ good) v ord)
      (a.cost hn hm (by decide) z.data.attained) z.data.cut (a.frozen hn hm (by decide) z.data.correct)
      (fun v j s => z.data.loopless v j (s.trans_le (a.le j)))
      (FrozenForkClosure.direct hn hm a z.data.attained (z.data.closed hn hm))
    let V := ScoreBound p.frame.red p.frame.blue (ForkTagPotential.mass z.graph z.cap) (score z.graph z.cap)
    have parent : V z.graph z.cap := ⟨le_rfl,le_rfl⟩
    have low : V T.graph T.capacity := Hereditary.restrict T (Hereditary.reduce a.le parent)
    exact [⟨_,_,T.graph,T.capacity,.connected d (low.2.trans z.cheaper) .base⟩]

private def gate {p : Invocation root N (f+1)} (x : Component (@centers) p)
    (cut : BridgeBatchSearch.Cut (reduced x).graph) (large : Bool)
    (t : Terminal (reduced x).red (reduced x).blue) : PriceSite p.frame :=
  let T := reduced x
  let small := first (scores (G:=T.graph) x.leaf.capacity cut.edge cut.side).value
  let g := if large then !small else small
  ⟨_,_,GateQuery.contract T.graph (gateVertex cut.edge g) t,
    BridgeRouting.bankCapacity (G:=T.graph) x.leaf.capacity cut.edge cut.side g,
    .activeBank x.data (x.price.trans (endpoint (@centers) p).cheaper) cut.edge cut.side g _ t⟩

/-- Physical gate comparisons and untagged rich squares are interleaved
according to the actual bridge receipt. The returned list is local to the
current frame: a tagged child is covered at its own invocation. -/
noncomputable def pricesAt (x : Component (@centers) p) : List (PriceSite p.frame) :=
  if empty : x.data.cut=[] then
    if hit : (midpoint x).value.hit=true then (midpointSite x).prices else
    match found : (BridgeBatchSearch.run (reduced x).graph).hit with
    | none => (canonicalSites x empty (Bool.eq_false_iff.mpr hit) found).flatMap SquareSite.prices
    | some cut => (componentCalls (@centers) p x empty).flatMap fun
      | .gate s t => [gate x cut s t]
      | .rich s => (richSites x cut s).flatMap SquareSite.prices
      | .child _ _ => []
  else
    (catalogQueries x).attach.map (fun q => ⟨_,_,q.val.1,q.val.2,catalog_input x q.val q.property⟩) ++
      (frozenSquares x empty).flatMap SquareSite.prices

/-- Includes every component in the measured endpoint's own bin order.
All witnesses for an entry have the same graph, capacities, cut and count. -/
noncomputable def frameQueries : List (PriceSite p.frame) :=
  warm (centers:=@centers) p ++ boundary (centers:=@centers) p ++ binLabel (centers:=@centers) p ++
    (components (@centers) p).attach.flatMap fun x =>
      pricesAt p (Classical.choose (component_exists (@centers) p x.val x.property))

private theorem component_ext (a b : Component (@centers) p) (same : a.leaf=b.leaf) : a=b := by
  cases a with
  | mk a va da ca na oa ra ma sa =>
    cases b with
    | mk b vb db cb nb ob rb mb sb =>
      cases same
      have input := frozen_ext da db (ca.trans cb.symm) (na.trans nb.symm)
      cases input
      rfl

/-- Every price of any actual component occurs in the combined frame list.
The component existential used to obtain its frozen proofs cannot change the
component, its price list, or the row solver that is executed. -/
theorem component_queries_mem (x : Component (@centers) p) (q : PriceSite p.frame) (hit : q∈pricesAt p x) :
    q∈frameQueries (centers:=@centers) p := by
  apply List.mem_append.mpr
  right
  let atLeaf : {l // l∈components (@centers) p} := ⟨x.leaf,x.visited⟩
  refine List.mem_flatMap.mpr ⟨atLeaf,List.mem_attach _ _,?_⟩
  change q∈pricesAt p (Classical.choose (component_exists (@centers) p x.leaf x.visited))
  rw [component_ext p _ x (Classical.choose_spec (component_exists (@centers) p x.leaf x.visited))]
  exact hit

end

/-- A single original-input polynomial bounds the generator's opening price
and the complete rounded endpoint writes at all its recursive pricing sites. -/
def AllFrames (centers : MixedSharp.Classification) (root : RootCall) (W : ℕ) : Prop :=
  PricingRunWrites.Endpoint root.graph root.capacity W ∧
  ∀ {f} (p : Invocation root (GeneratorChannels.inputSize root.graph) (f+1)),
    Reached (@centers) (initial root) p → ∀ q∈frameQueries (centers:=@centers) p,
      PricingRunWrites.Endpoint q.graph q.capacity W

theorem original_recursive_pricing :
    ∃ C k : ℕ, ∀ {a b : ℕ} (ha : 0<a) (hb : 0<b) (G : Network a b) (c : Fin G.nE→ℕ)
      (centers : MixedSharp.Classification),
      let W := C*(InputPolynomial.input G c)^k
      (∀ root∈generalCalls ha hb G c, AllFrames (@centers) root W) ∧
      ∀ (even : InnerEuler G c) (root : RootCall),
        root∈finishCalls ha hb G c even (RoundedOriginalSolver.certificate ha hb c) →
        AllFrames (@centers) root W := by
  obtain ⟨C,k,all⟩ := PricingRunWrites.original
  refine ⟨C,k,?_⟩
  intro a b ha hb G c centers
  have every (root : RootCall)
      (used : root∈generalCalls ha hb G c ∨ ∃ eu : InnerEuler G c,
        root∈finishCalls ha hb G c eu (RoundedOriginalSolver.certificate ha hb c)) :
      AllFrames (@centers) root (C*(InputPolynomial.input G c)^k) :=
    ⟨(all ha hb G c).2 root used .root .opening,
      fun {_} p _ q _ => (all ha hb G c).2 root used p.history q.valid⟩
  exact ⟨fun root used => every root (.inl used),fun eu root used => every root (.inr ⟨eu,used⟩)⟩

end Karzanov.DoubleClique.Island.RoundedMixed.FrameVisits

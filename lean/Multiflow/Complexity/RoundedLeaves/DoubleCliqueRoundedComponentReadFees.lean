import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedRecursiveVisits
import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedCanonicalDifferential
import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedRichDifferential
import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedMidpointDifferential

/-! Convert physical pricing reports and their query fees into the typed
per-frame query list, including the exhausted direct-edge shortcut. -/
namespace Karzanov.DoubleClique.Island.RoundedMixed.FrameVisits
open GeneratorRootBits RecursiveInputRegisters OptimizedPricing BridgeMassOrder LiveCore RoundedMidpointLeaf
open SelectorPriceVisits (Query)
open private indexed dims3 reduced midpoint midpointSite canonicalSites richSite richSites from Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedLeafSites
open private dims resized localEuler from Multiflow.Existence.Bridges.DoubleCliqueBridgeRichCompact
open private castBill from Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedRichDifferential
open private asTwo asTwo_euler from Multiflow.Complexity.Registers.DoubleCliqueRecursiveInputRegisters
open private redTag blueTag from Multiflow.Results.Unweighted.DoubleCliqueColorPartition

abbrev ReadFee := ∀ {a b : ℕ}, (G : Network a b) → (Fin G.nE→ℕ) → ℕ

def amount {frame : RootCall} (fee : ReadFee) (s : PriceSite frame) := fee s.graph s.capacity

theorem square_prices {frame : RootCall} (s : SquareSite frame) (fee : ReadFee) :
    (s.prices.map (amount (@fee))).sum=(s.reads.map (fun q => fee q.1 q.2)).sum := by
  simp only [SquareSite.prices,List.map_map,Function.comp_def,amount]
  exact congrArg List.sum (List.attach_map_val (l:=s.reads) (f:=fun q => fee q.1 q.2))

private theorem indexed_reads {frame : RootCall} {r : ℕ} (hr : 0<r) (Q : Network 2 r)
    (eu : InnerEuler Q (fun _ => 1))
    (legal : ∀ {H d}, SquareProbe Q (fun _ => 1) eu H d → RootProbe frame H d)
    (fee : ReadFee) :
    letI : NeZero r := ⟨hr.ne'⟩
    ((indexed hr Q eu (@legal)).prices.map (amount (@fee))).sum=
      ((Visits.bankReads Q eu).map (fun q : Query 2 r => fee q.1 q.2)).sum := by
  rw [square_prices]
  unfold SquareSite.reads indexed Visits.bankReads
  by_cases exhausted : ∀e,(DirectPeel.prepare Q (fun _ => 1) 1).value.capacity e=0 <;> simp [exhausted]

private theorem cast_charge {p q : ℕ} (eq : p=2) (pos : 0<q) (H : Network p q)
    (eu : InnerEuler H (fun _ => 1)) (fee : ReadFee) :
    letI : NeZero q := ⟨pos.ne'⟩
    castBill eq pos H eu (fun {_} => fee) =
    ((Visits.bankReads (asTwo eq H) (asTwo_euler eq H eu)).map
      (fun z : Query 2 q => fee z.1 z.2)).sum := by
  subst p
  rfl

section
variable {root : RootCall} {N f : ℕ} {centers : MixedSharp.Classification}
    {p : Invocation root N (f+1)} (x : Component (@centers) p)

theorem rich_charge (cut : BridgeBatchSearch.Cut (reduced x).graph) (side : Bool)
    {r : ℕ} (hr : 0<r) (tag : Terminal (reduced x).red (reduced x).blue → Terminal 2 r) (fee : ReadFee) :
    let T := reduced x
    let c := BridgeRouting.bankCapacity (G:=T.graph) x.leaf.capacity cut.edge cut.side side
    ((richSite x cut side hr tag).prices.map (amount (@fee))).sum=
      RoundedRichBridge.bankCharge hr (Pooling.network T.graph tag) c (fun {_} => fee) := by
  dsimp only [RoundedRichBridge.bankCharge,richSite]
  rw [indexed_reads,cast_charge]
  rfl

theorem canonical_charge (empty : x.data.cut=[]) (mid : (midpoint x).value.hit=false)
    (miss : (BridgeBatchSearch.run (reduced x).graph).hit=none) (fee : ReadFee)
    (eu : ∀b,InnerEuler (reduced x).graph ((CanonicalCuts.ColorTable.prepare (reduced x).graph).value.capacity b)) :
    let d := (CanonicalCuts.ColorTable.prepare (reduced x).graph).value.capacity
    (((canonicalSites x empty mid miss).flatMap SquareSite.prices).map (amount (@fee))).sum=
      RoundedCanonicalLeaf.bankCharge (by have := (dims3 x).1; omega) (d false) (eu false) redTag (fun {_} => fee)+
      RoundedCanonicalLeaf.bankCharge (by have := (dims3 x).2; omega) (d true) (eu true) blueTag (fun {_} => fee) := by
  dsimp only [canonicalSites]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_append,List.sum_append,indexed_reads]
  rfl

end
end Karzanov.DoubleClique.Island.RoundedMixed.FrameVisits

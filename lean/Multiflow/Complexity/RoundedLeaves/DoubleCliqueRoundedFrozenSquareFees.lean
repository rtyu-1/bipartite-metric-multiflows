import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedFrozenBlockFees
import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedLeafSites

/-! The finite physical catalog visits the same projected square inputs that
are charged by its local midpoint and center reports. -/
namespace Multiflow.DoubleClique.Island.RoundedMixed.FrameVisits
open GeneratorRootBits RecursiveInputRegisters Frozen LocalReports
open RoundedMidpointLeaf (AnySquareFee)
open private frozenInstance frozenVertices from Multiflow.Complexity.Registers.DoubleCliqueRecursiveInputRegisters
open private frozenSite from Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedLeafSites
open private sum_finRange flat_sum from Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedCatalogVisits

def SquareSite.fee {frame} (s : SquareSite frame) (φ : AnySquareFee) : ℕ :=
  (s.reads.map (fun q => φ q.1 q.2)).sum

variable {root : RootCall} {N f : ℕ} {centers : MixedSharp.Classification}
    {p : Invocation root N (f+1)} (x : Component (@centers) p)

set_option maxHeartbeats 900000 in
private theorem frozenSite_fee {U fallback} (block : PhysicalBlock (frozenInstance x.data) U fallback)
    (owned : (∀ f∈minimizers x.leaf.graph x.leaf.capacity,f.val U.minVertex=.center) →
      HasOwner block.graph block.caps)
    (φ : AnySquareFee) :
    ((frozenSite x block owned).map (fun s => s.fee (@φ))).sum=
      RoundedFrozenPhysical.blockFee (by have := p.frame.largeRed; omega) (by have := p.frame.largeBlue; omega)
        block owned (@φ) := by
  classical
  rcases block with ⟨a,b,k,l,active⟩
  cases k with
  | center h =>
    let P : PhysicalBlock (frozenInstance x.data) U fallback := ⟨_,_,.center h,l,active⟩
    let T := frozenVertices P
    let one := fun _ : Fin T.graph.nE => 1
    have fit := ActiveTerminals.part_bounds (CompactEdges.graph P.graph P.caps) 1 1
    have red : 0<T.red := (Nat.min_eq_left (by have := p.frame.largeRed; omega : 1≤p.frame.red)).symm.le.trans fit.1
    have blue : 0<T.blue := (Nat.min_eq_left (by have := p.frame.largeBlue; omega : 1≤p.frame.blue)).symm.le.trans fit.2
    have owns : HasOwner T.graph one := T.hasOwner one red blue (CompactEdges.owner (G:=P.graph) P.caps (owned h))
    let even := T.euler one (UnitCopyRead.innerEuler P.graph P.caps P.innerEuler)
    change _ = RoundedFrozenPhysical.centerFee (G:=T.graph) red blue one even owns (@φ)
    unfold frozenSite RoundedFrozenPhysical.centerFee
    dsimp only
    cases hit : chooseOwner one owns <;>
      simp only [hit,SquareSite.fee,SquareSite.reads,RoundedFrozenPhysical.redFee,List.map_cons,
        List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Bool.false_eq_true,if_false,List.nil_append] <;>
      rfl
  | midpoint a b h =>
    simp only [frozenSite,RoundedFrozenPhysical.blockFee,SquareSite.fee,SquareSite.reads,
      RoundedMidpointLeaf.Visits.freshReads,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,
      Nat.add_zero,List.cons_append,List.nil_append,if_true]

theorem frozenSquares_fee (live : x.data.cut≠[]) (φ : AnySquareFee) :
    let B := frozenInstance x.data
    let pn : 0<p.frame.red := by have := p.frame.largeRed; omega
    let pm : 0<p.frame.blue := by have := p.frame.largeBlue; omega
    let fallback : Terminal p.frame.red p.frame.blue := .inl ⟨0,pn⟩
    let cat := RoundedFrozenCatalog.prepare B pn pm x.reach live fallback
    ∀ (owned : ∀ (U : CutParity.Component B.G B.c),
      (∀ f∈minimizers B.G B.c, f.val U.minVertex=.center) → HasOwner (cat.get U).graph (cat.get U).caps),
    ((frozenSquares x live).map (fun s => s.fee (@φ))).sum =
      ∑ i,RoundedFrozenPhysical.blockFee pn pm (cat.get (cat.index.equiv i)) (owned _) (@φ) := by
  dsimp only
  intro owned
  unfold frozenSquares
  rw [flat_sum,sum_finRange]
  exact Finset.sum_congr rfl (fun i _ => frozenSite_fee x _ _ (@φ))

end Multiflow.DoubleClique.Island.RoundedMixed.FrameVisits

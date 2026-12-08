import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedFrozenSquareFees
import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedCatalogDifferential

/-! Both sources of scalar cost in the nonempty frozen branch are determined
by the supplied physical component. The tagged execution returns the same
rows and pays exactly for its catalog lookups and its local square calls. -/
namespace Multiflow.DoubleClique.Island.RoundedMixed.FrameVisits
open GeneratorRootBits RecursiveInputRegisters Frozen LocalReports
open RoundedMidpointLeaf (AnySquareFee)
open private frozenInstance from Multiflow.Complexity.Registers.DoubleCliqueRecursiveInputRegisters
variable {root : RootCall} {N f : ℕ} {centers : MixedSharp.Classification}
    {p : Invocation root N (f+1)} (x : Component (@centers) p)

theorem frozen_fee (live : x.data.cut≠[]) (θ : RoundedSiteQuery.Fee p.frame.red p.frame.blue)
    (φ : AnySquareFee) :
    let a := RoundedFrozenPhysical.read p.frame.largeRed p.frame.largeBlue x.leaf.price x.data x.noDirect x.reach live
    let b := RoundedFrozenPhysical.read p.frame.largeRed p.frame.largeBlue x.leaf.price x.data x.noDirect x.reach live θ (@φ)
    b.value=a.value ∧ b.ops=a.ops+((catalogQueries x).map (fun q => θ q.1 q.2)).sum+
      ((frozenSquares x live).map (fun s => s.fee (@φ))).sum := by
  let B := frozenInstance x.data
  have pn : 0<p.frame.red := by have := p.frame.largeRed; omega
  have pm : 0<p.frame.blue := by have := p.frame.largeBlue; omega
  let fallback : Terminal p.frame.red p.frame.blue := .inl ⟨0,pn⟩
  let old := RoundedFrozenCatalog.prepare B pn pm x.reach live fallback
  let met := RoundedFrozenCatalog.prepare B pn pm x.reach live fallback θ
  have owned (U : CutParity.Component B.G B.c) (center : ∀ f∈minimizers B.G B.c,f.val U.minVertex=.center) :
      HasOwner (old.get U).graph (old.get U).caps := by
    have ready := center_owner B x.data.normal x.reach live (by have := p.frame.largeRed; omega)
      (by have := p.frame.largeBlue; omega) x.noDirect (fun W => (old.get W).specification) U center
    simp only [HasOwner,Tight,redMass,blueMass,Frozen.PhysicalBlock.terminal_degree]
    exact ready
  let catBill := ((catalogQueries x).map (fun q => θ q.1 q.2)).sum
  let sqBill := ((frozenSquares x live).map (fun s => s.fee (@φ))).sum
  have ⟨fields,counts⟩ := RoundedFrozenCatalog.prepare_fee B pn pm x.reach live fallback θ
  change met={old with edgeOps:=met.edgeOps,siteOps:=met.siteOps} at fields
  have cat : met.edgeOps+met.siteOps=old.edgeOps+old.siteOps+catBill := by
    simpa only [catBill,catalogQueries,dif_neg live] using counts
  have square := frozenSquares_fee x live (@φ) owned
  have joined := RoundedFrozenPhysical.sew_fee B x.data.normal x.reach live p.frame.largeRed p.frame.largeBlue
    x.noDirect old met.edgeOps met.siteOps (@φ) owned
  let go (A : PhysicalBlock.Catalog B fallback) (s : AnySquareFee) :=
    RoundedFrozenPhysical.sew B x.data.normal x.reach live p.frame.largeRed p.frame.largeBlue x.noDirect A (@s)
  let zero : AnySquareFee := fun {_} _ _ => 0
  let adjusted := {old with edgeOps:=met.edgeOps,siteOps:=met.siteOps}
  change (go adjusted (@φ)).value=(go old (@zero)).value ∧
    (go adjusted (@φ)).ops+(old.edgeOps+old.siteOps)=(go old (@zero)).ops+(met.edgeOps+met.siteOps)+_ at joined
  change (go met (@φ)).value=(go old (@zero)).value ∧ (go met (@φ)).ops=(go old (@zero)).ops+catBill+sqBill
  have equal : go met (@φ)=go adjusted (@φ) := congrArg (fun A => go A (@φ)) fields
  rw [equal]
  refine ⟨joined.1,?_⟩
  have work := joined.2
  change sqBill=_ at square
  rw [←square,cat] at work
  omega

end Multiflow.DoubleClique.Island.RoundedMixed.FrameVisits

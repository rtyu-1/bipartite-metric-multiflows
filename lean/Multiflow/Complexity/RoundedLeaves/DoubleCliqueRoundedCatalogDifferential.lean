import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedCatalogVisits

/-! Change the price of each queried graph and capacity independently.
Both the per-edge pin table and each tested anchor, including misses before
a successful candidate, carry the fee of their physical input. -/
namespace Multiflow.DoubleClique.Island.RoundedFrozenCatalog

open OptimizedPricing CutParity Frozen EdgePriceQuery
open Frozen.IncidentSites (candidates)
open private off from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenIncidentSites
open private measured fromPins pinIndex blockAt from Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedFrozenCatalog
open private anchorPrefix onIsland pins sum_finRange flat_sum from Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedCatalogVisits
open private RoundedSiteQuery.probe RoundedSiteQuery.priced RoundedSiteQuery.scan RoundedSiteQuery.scan_value RoundedSiteQuery.probe_value
  from Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedSiteQuery
variable {n m : ℕ} {G : Network n m}

private def ticket (c : Fin G.nE→ℕ) (fee : RoundedSiteQuery.Fee n m) (u : Visit G) : ℕ :=
  fee (u.query c).1 (u.query c).2

private theorem probe_fee (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (v : Fin G.nV)
    (a : Fin n) (fee : RoundedSiteQuery.Fee n m) :
    (RoundedSiteQuery.probe hn hm c v a fee).ops =
      (RoundedSiteQuery.probe hn hm c v a).ops+ticket c fee (.anchor v a) := by
  unfold RoundedSiteQuery.probe
  dsimp only
  split <;> rfl

private theorem scan_fee (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (v : Fin G.nV)
    (xs : List (Fin n)) (fee : RoundedSiteQuery.Fee n m) :
    (RoundedSiteQuery.scan hn hm c v xs fee).ops = (RoundedSiteQuery.scan hn hm c v xs).ops +
      ((anchorPrefix hn hm c v xs).map (ticket c fee)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have val := RoundedSiteQuery.probe_value hn hm c v a fee
    have price := probe_fee hn hm c v a fee
    cases hit : (RoundedSiteQuery.probe hn hm c v a).value <;>
      simp only [RoundedSiteQuery.scan,anchorPrefix,val,hit,price,ih,
        List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    omega

private theorem among_fee (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (v : Fin G.nV)
    (xs : List (Fin n)) (cover core) (fee : RoundedSiteQuery.Fee n m) :
    let real := RoundedSiteQuery.among hn hm c v xs cover core
    let seen := RoundedSiteQuery.among hn hm c v xs cover core fee
    seen.value=real.value ∧ seen.ops=real.ops+((anchorPrefix hn hm c v xs).map (ticket c fee)).sum := by
  unfold RoundedSiteQuery.among
  dsimp only
  have er := RoundedSiteQuery.scan_value hn hm c v xs fee
  split <;> rename_i first <;> split <;> rename_i second
  all_goals rw [er,second] at first
  all_goals cases first
  all_goals exact ⟨rfl,scan_fee ..⟩

private theorem measured_fee (B : Frozen.Instance n m) (hn : 0<n) (hm : 0<m) (conn : Connected B)
    (live : B.cut≠[]) (U : Component B.G B.c) (ps : Fin B.G.nE→Pinned B.G)
    (src : ∀ e,ps e ∈ minimizers B.G (EdgePriceQuery.probe B.c e)) (fallback : Terminal n m)
    (fee : RoundedSiteQuery.Fee n m) :
    let real := measured B hn hm conn live U ps src fallback
    let seen := measured B hn hm conn live U ps src fallback fee
    seen.value=real.value ∧ seen.ops=real.ops+((onIsland B hn hm ps fallback U).map (ticket B.c fee)).sum := by
  unfold measured onIsland
  dsimp only
  split
  · rename_i e hit; simp only [hit,List.map_nil,List.sum_nil,Nat.add_zero,and_self]
  · rename_i miss; simp only [miss]; exact among_fee ..

private theorem payload (B : Frozen.Instance n m) (hn : 0<n) (hm : 0<m) (conn : Connected B)
    (live : B.cut≠[]) (fallback : Terminal n m) (ps : Fin B.G.nE→Pinned B.G)
    (src : ∀ e,ps e∈minimizers B.G (EdgePriceQuery.probe B.c e))
    (old new : ℕ) (fee : RoundedSiteQuery.Fee n m) :
    let base := fromPins B hn hm conn live fallback ps src old (fun _ _ => 0)
    let seen := fromPins B hn hm conn live fallback ps src new fee
    seen={base with edgeOps:=seen.edgeOps,siteOps:=seen.siteOps} := by
  unfold fromPins
  dsimp only
  congr 1
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_map,Vector.getElem_ofFn]
  rw [(measured_fee B hn hm conn live _ ps src fallback fee).1]

private theorem site_fee (B : Frozen.Instance n m) (hn : 0<n) (hm : 0<m) (conn : Connected B)
    (live : B.cut≠[]) (fallback : Terminal n m) (ps : Fin B.G.nE→Pinned B.G)
    (src : ∀ e,ps e∈minimizers B.G (EdgePriceQuery.probe B.c e))
    (old new : ℕ) (fee : RoundedSiteQuery.Fee n m) :
    let I := (pinIndex B hn hm ps src).index
    let base := fromPins B hn hm conn live fallback ps src old (fun _ _ => 0)
    let seen := fromPins B hn hm conn live fallback ps src new fee
    seen.siteOps=base.siteOps+∑ i : Fin I.ids.length,
      ((onIsland B hn hm ps fallback (I.equiv i)).map (ticket B.c fee)).sum := by
  dsimp only [fromPins]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Vector.getElem_ofFn,Fin.eta]
  exact (measured_fee ..).2

private theorem pin_optimal (B : Frozen.Instance n m) (hn : 0<n) (hm : 0<m) (e : Fin B.G.nE) :
    pins B hn hm e∈minimizers B.G (EdgePriceQuery.probe B.c e) :=
  RoundedPositiveCalls.labels_minimize hn hm _

private def edgeCost (B : Frozen.Instance n m) (hn : 0<n) (hm : 0<m) (fee : RoundedSiteQuery.Fee n m) : ℕ :=
  ∑ e : Fin B.G.nE, ((RoundedPositiveCalls.labels hn hm (EdgePriceQuery.probe B.c e)).ops+
    fee B.G (EdgePriceQuery.probe B.c e))

private theorem fromPins_congr (B : Frozen.Instance n m) (hn : 0<n) (hm : 0<m) (conn : Connected B)
    (live : B.cut≠[]) (fallback : Terminal n m) (p q : Fin B.G.nE→Pinned B.G)
    (h k) (x y : ℕ) (fee : RoundedSiteQuery.Fee n m) (eq : p=q) (bill : x=y) :
    fromPins B hn hm conn live fallback p h x fee=fromPins B hn hm conn live fallback q k y fee := by
  subst q; subst y; rfl

private theorem prepare_as (B : Frozen.Instance n m) (hn : 0<n) (hm : 0<m) (conn : Connected B)
    (live : B.cut≠[]) (fallback : Terminal n m) (fee : RoundedSiteQuery.Fee n m) :
    prepare B hn hm conn live fallback fee =
      fromPins B hn hm conn live fallback (pins B hn hm) (pin_optimal B hn hm) (edgeCost B hn hm fee) fee := by
  unfold prepare
  apply fromPins_congr
  · funext e
    simp only [Vector.getElem_ofFn,Fin.eta,RoundedSiteQuery.labels,pins]
  · unfold edgeCost
    apply Finset.sum_congr rfl
    intro e _
    simp only [Vector.getElem_ofFn,Fin.eta,RoundedSiteQuery.labels]

/-- Repricing the true pins and anchored candidates preserves every catalog
field used by sewing. Edge and site charges increase by the sum of the fees
of the actual queries, with their original multiplicities. -/
theorem prepare_fee (B : Frozen.Instance n m) (hn : 0<n) (hm : 0<m) (conn : Connected B)
    (live : B.cut≠[]) (fallback : Terminal n m) (fee : RoundedSiteQuery.Fee n m) :
    let A := prepare B hn hm conn live fallback
    let C := prepare B hn hm conn live fallback fee
    C={A with edgeOps:=C.edgeOps,siteOps:=C.siteOps} ∧ C.edgeOps+C.siteOps=A.edgeOps+A.siteOps+
      ((queries B hn hm conn live fallback).map (fun q => fee q.1 q.2)).sum := by
  let p := pins B hn hm
  let h := pin_optimal B hn hm
  let zero : RoundedSiteQuery.Fee n m := fun _ _ => 0
  let old := edgeCost B hn hm zero
  let new := edgeCost B hn hm fee
  let I := (pinIndex B hn hm p h).index
  let cs := fun i : Fin I.ids.length => onIsland B hn hm p fallback (I.equiv i)
  let edgeFees := ∑ e : Fin B.G.nE, fee B.G (EdgePriceQuery.probe B.c e)
  let anchors := ∑ i : Fin I.ids.length, ((cs i).map (ticket B.c fee)).sum
  have edge : new=old+edgeFees := by simp [old,new,edgeCost,edgeFees,zero,Finset.sum_add_distrib]
  have all : ((queries B hn hm conn live fallback).map (fun q => fee q.1 q.2)).sum=edgeFees+anchors := by
    change (((visits B hn hm conn live fallback).map (Visit.query B.c)).map _).sum=_
    rw [List.map_map]
    change ((visits B hn hm conn live fallback).map (ticket B.c fee)).sum=_
    unfold visits
    rw [prepare_as, List.map_append,List.sum_append,List.map_map,flat_sum,sum_finRange,sum_finRange]
    rfl
  dsimp only
  rw [prepare_as B hn hm conn live fallback fee,prepare_as B hn hm conn live fallback zero]
  refine ⟨payload B hn hm conn live fallback p h old new fee,?_⟩
  let base := fromPins B hn hm conn live fallback p h old zero
  have a : (fromPins B hn hm conn live fallback p h new fee).siteOps=base.siteOps+anchors :=
    site_fee B hn hm conn live fallback p h old new fee
  change new+(fromPins B hn hm conn live fallback p h new fee).siteOps = old+base.siteOps+_
  rw [a,all,edge]
  ac_rfl

end Multiflow.DoubleClique.Island.RoundedFrozenCatalog

import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedFrozenCatalog

/-! Each frozen edge pin is priced once. Only the terminal candidates on
the selected component's incident edges enter the anchored site search. -/
namespace Multiflow.DoubleClique.Island.RoundedFrozenCatalog
open EdgePriceQuery CutParity Frozen
open Frozen.IncidentSites (candidate_length)
open private measured pinIndex fromPins from Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedFrozenCatalog
variable {n m : ℕ}

private theorem measured_work (B : Frozen.Instance n m) (hn : 0<n) (hm : 0<m) (conn : Connected B)
    (nonempty : B.cut≠[]) (U : Component B.G B.c) (pins : Fin B.G.nE→Pinned B.G)
    (source : ∀e,pins e∈minimizers B.G (probe B.c e)) (fallback : Terminal n m) :
    (measured B hn hm conn nonempty U pins source fallback).ops ≤
      2*(PortBudget.edges B.G U.val).length*(RoundedPositiveCalls.allowance n m (2+B.G.nV+B.G.nE)+1) := by
  unfold measured
  dsimp only
  split
  · exact Nat.zero_le _
  · rw [← candidate_length hn U.val pins fallback (PortBudget.edges B.G U.val)]
    apply RoundedSiteQuery.among_work hn hm B.c (fun e => (B.one e).le)

set_option maxHeartbeats 800000 in
theorem prepare_work (B : Frozen.Instance n m) (hn : 0<n) (hm : 0<m) (conn : Connected B)
    (nonempty : B.cut≠[]) (fallback : Terminal n m) :
    let C := prepare B hn hm conn nonempty fallback
    C.edgeOps≤B.G.nE*RoundedPositiveCalls.allowance n m (1+B.G.nV+B.G.nE) ∧
    C.siteOps≤4*B.G.nE*(RoundedPositiveCalls.allowance n m (2+B.G.nV+B.G.nE)+1) := by
  have cap (e i : Fin B.G.nE) : probe B.c e i≤4*B.G.nE+1 := by
    have E := e.isLt
    have u := B.one i
    unfold probe
    split <;> omega
  let prices := Vector.ofFn (fun e : Fin B.G.nE => RoundedSiteQuery.labels (G:=B.G) hn hm (probe B.c e) (fun _ _ => 0))
  let pins (e : Fin B.G.nE) := prices[e.val].value
  have src (e) : pins e∈minimizers B.G (probe B.c e) := by
    simpa only [pins,prices,Vector.getElem_ofFn,Fin.eta] using RoundedPositiveCalls.labels_minimize (G:=B.G) hn hm (probe B.c e)
  let I := (pinIndex B hn hm pins src).index
  let unit := RoundedPositiveCalls.allowance n m (2+B.G.nV+B.G.nE)+1
  constructor
  · simp only [prepare,fromPins,Vector.getElem_ofFn,Fin.eta,RoundedSiteQuery.labels,Nat.add_zero]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      Finset.sum_le_sum (s:=Finset.univ) (fun i _ => RoundedPositiveCalls.labels_cost hn hm (probe B.c i) (cap i))
  · let cost (i : Fin I.ids.length) := (measured B hn hm conn nonempty (I.equiv i) pins src fallback).ops
    have per (i : Fin I.ids.length) : cost i≤2*(PortBudget.edges B.G (I.equiv i).val).length*unit :=
      measured_work B hn hm conn nonempty (I.equiv i) pins src fallback
    have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => per i)
    have ends := Nat.mul_le_mul_left 2 (PortBudget.total_edges I)
    have sumPaid : (∑i : Fin I.ids.length,2*(PortBudget.edges B.G (I.equiv i).val).length*unit)≤4*B.G.nE*unit := by
      rw [← Finset.sum_mul,← Finset.mul_sum]
      apply Nat.mul_le_mul_right unit
      omega
    refine le_trans ?_ (total.trans sumPaid)
    unfold prepare fromPins
    dsimp only
    apply Finset.sum_le_sum
    intro i _
    rw [Vector.getElem_ofFn]

end Multiflow.DoubleClique.Island.RoundedFrozenCatalog

import Multiflow.Algorithm.PathRecovery.DoubleCliquePureTagCommute
import Multiflow.Algorithm.PathRecovery.DoubleCliquePureTagValue

/-! A successful pure tag edit cannot release a failed pairing at any other
ordinary vertex. The candidate label for the corner test is pinned also
after a remote split. Its bill can only decrease under the split. -/
namespace Multiflow.DoubleClique.Island.PureTagForkCache
open EdgePriceQuery ForkValueScan OptimizedPricing
open private bill_split_le from Multiflow.Complexity.Recursion.DoubleCliquePersistentScan

variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

/-- If one carried pairing preserves the tagged value, the same pairing
already preserved the parent value. Its two chords may meet a tagged endpoint. -/
theorem remote_release_before (hn : 0<n) (hm : 0<m) (Q : FourFork G c v)
    (e : Fin G.nE) (one : c e=1) (red : Bool→Fin n) (blue : Bool→Fin m)
    (f : Pinned G) (priced : 0<lengthOf (G:=G) f.val e)
    (banks : TagRewards.BankShape red blue (f.val (G.edge e).1) (f.val (G.edge e).2))
    (r : Bool) (allow : TagColorAllowed (!r) (f.val (G.edge e).1) (f.val (G.edge e).2))
    (paid : bill c f+4 ≤ BoundedQuery.value (G:=tagNetwork e red blue) hn hm (cornerCapacity c e r))
    (far : v≠(G.edge e).1 ∧ v≠(G.edge e).2) (i : Fin 3)
    (released : let A := (carry Q e red blue r far).permuted (permutation i)
      BoundedQuery.value (G:=queryGraph A) hn hm (queryCapacity A) =
        BoundedQuery.value (G:=tagNetwork e red blue) hn hm (cornerCapacity c e r)) :
    let P := Q.permuted (permutation i)
    BoundedQuery.value (G:=queryGraph P) hn hm (queryCapacity P) =
      BoundedQuery.value hn hm c := by
  let P := Q.permuted (permutation i)
  let H := queryGraph P
  let d := queryCapacity P
  let j : Fin H.nE := e.castAdd 2
  let T := tagNetwork (G:=H) j red blue
  have endpoints : H.edge j = G.edge e := by simp [H,j,queryGraph]
  have price' : 0 < lengthOf (G:=H) f.val j := by simpa only [lengthOf,endpoints] using priced
  have original := value_of_corner hn hm c e one red blue f priced banks r allow paid
  have swap := remote_value_commute hn hm Q e one red blue r far i
  have same : BoundedQuery.value (G:=T) hn hm (cornerCapacity d j r) =
      BoundedQuery.value (G:=tagNetwork e red blue) hn hm (cornerCapacity c e r) :=
    swap.symm.trans released
  have after : bill d f+4 ≤ BoundedQuery.value (G:=T) hn hm (cornerCapacity d j r) :=
    (Nat.add_le_add_right (bill_split_le P f) 4).trans (paid.trans_eq same.symm)
  have banks' : TagRewards.BankShape red blue (f.val (H.edge j).1) (f.val (H.edge j).2) :=
    endpoints.symm ▸ banks
  have allowed' : TagColorAllowed (!r) (f.val (H.edge j).1) (f.val (H.edge j).2) :=
    endpoints.symm ▸ allow
  obtain ⟨minSplit,tagSplit⟩ := value_of_corner (G:=H) hn hm d j
    (remote_query_unit P e one far) red blue f price' banks' r allowed' after
  change BoundedQuery.value (G:=H) hn hm d = BoundedQuery.value hn hm c
  rw [minSplit,original.1]
  exact Nat.add_right_cancel (tagSplit.symm.trans (same.trans original.2))

/-- All three remote failures survive an actual successful Boolean corner
query at the bill of its priced label. -/
theorem remote_queryScan_none (hn : 0<n) (hm : 0<m) (Q : FourFork G c v)
    (e : Fin G.nE) (one : c e=1) (red : Bool→Fin n) (blue : Bool→Fin m)
    (f : Pinned G) (priced : 0<lengthOf (G:=G) f.val e)
    (banks : TagRewards.BankShape red blue (f.val (G.edge e).1) (f.val (G.edge e).2))
    (r : Bool) (passed : UnitEdgeDecision.test (G:=G) (f.val (G.edge e).1) (f.val (G.edge e).2)
      (bill c f) (BoundedQuery.value (G:=tagNetwork e red blue) hn hm) c e r = true)
    (far : v≠(G.edge e).1 ∧ v≠(G.edge e).2)
    (miss : queryScan (fun T => BoundedQuery.value (G:=T) hn hm) (BoundedQuery.value hn hm c) Q = none) :
    queryScan (fun T => BoundedQuery.value (G:=T) hn hm)
      (BoundedQuery.value (G:=tagNetwork e red blue) hn hm (cornerCapacity c e r))
      (carry Q e red blue r far) = none := by
  obtain ⟨allowed,paid⟩ := Bool.and_eq_true_iff.mp passed
  apply (choose_none _ _).mpr
  intro i released
  exact (choose_none _ _).mp miss i (remote_release_before hn hm Q e one red blue f priced banks
    r ((UnitEdgeDecision.allowed_iff _ _ _).mp allowed) (of_decide_eq_true paid) far i released)

end Multiflow.DoubleClique.Island.PureTagForkCache

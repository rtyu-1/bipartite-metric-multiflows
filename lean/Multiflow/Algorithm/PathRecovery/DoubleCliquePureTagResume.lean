import Multiflow.Algorithm.PathRecovery.DoubleCliquePureTagRemote
import Multiflow.Algorithm.PathRecovery.DoubleCliquePureTagForkPull

/-! Resume the physical pairing loop after a successful pure tag. Each
endpoint gets one queue entry; every previously tested remote vertex
retains all three failed pairings. -/
namespace Multiflow.DoubleClique.Island.PureTagResume
open EdgePriceQuery ForkValueScan PersistentForkLoop PureTagForkCache OptimizedPricing
variable {n m : ℕ} {G : Network n m}

abbrev prices (hn : 0<n) (hm : 0<m) (T : Network n m) := BoundedQuery.value (G:=T) hn hm

def queue (G : Network n m) (e : Fin G.nE) (rest : List (Fin G.nV)) :=
  (G.edge e).1 :: (G.edge e).2 :: rest

theorem cached (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ)
    (e : Fin G.nE) (one : c e=1) (red : Bool→Fin n) (blue : Bool→Fin m)
    (f : Pinned G) (priced : 0<lengthOf (G:=G) f.val e)
    (banks : TagRewards.BankShape red blue (f.val (G.edge e).1) (f.val (G.edge e).2)) (r : Bool)
    (passed : UnitEdgeDecision.test (G:=G) (f.val (G.edge e).1) (f.val (G.edge e).2)
      (bill c f) (prices hn hm (tagNetwork e red blue)) c e r=true)
    (rest : List (Fin G.nV)) (old : Cached (prices hn hm) G c rest) :
    Cached (prices hn hm) (tagNetwork e red blue) (cornerCapacity c e r) (queue G e rest) := by
  intro v absent Q'
  have far : v≠(G.edge e).1 ∧ v≠(G.edge e).2 ∧ v∉rest := by simpa only [queue,
    List.mem_cons,not_or] using absent
  obtain ⟨Q,same⟩ := remote_pull e red blue r ⟨far.1,far.2.1⟩ Q'
  rw [←same]
  exact remote_queryScan_none hn hm Q e one red blue f priced banks r passed _ (old v far.2.2 Q)

/-- The successful test has already fixed the tagged scalar at base+4. -/
def resume (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (e : Fin G.nE)
    (red : Bool→Fin n) (blue : Bool→Fin m) (r : Bool) (base : ℕ) (rest : List (Fin G.nV)) :=
  let H := tagNetwork e red blue
  let d := cornerCapacity c e r
  run (prices hn hm) (base+4) ((∑ j,d j)+1) H d (queue G e rest)

theorem resume_spec (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ)
    (e : Fin G.nE) (one : c e=1) (red : Bool→Fin n) (blue : Bool→Fin m)
    (f : Pinned G) (priced : 0<lengthOf (G:=G) f.val e)
    (banks : TagRewards.BankShape red blue (f.val (G.edge e).1) (f.val (G.edge e).2)) (r : Bool)
    (passed : UnitEdgeDecision.test (G:=G) (f.val (G.edge e).1) (f.val (G.edge e).2)
      (bill c f) (prices hn hm (tagNetwork e red blue)) c e r=true)
    (rest : List (Fin G.nV)) (old : Cached (prices hn hm) G c rest) :
    let out := resume hn hm c e red blue r (bill c f) rest
    prices hn hm out.graph out.capacity=bill c f+4 ∧
      (∀ v, ∀ Q : FourFork out.graph out.capacity v,
        queryScan (prices hn hm) (prices hn hm out.graph out.capacity) Q=none) ∧
      out.calls+3*out.pending.length ≤ 3*rest.length+6+12*out.edits.length := by
  let H := tagNetwork e red blue
  let d := cornerCapacity c e r
  let fuel := (∑ j,d j)+1
  let vs := queue G e rest
  obtain ⟨allowed,paid⟩ := Bool.and_eq_true_iff.mp passed
  have base := (value_of_corner hn hm c e one red blue f priced banks r
    ((UnitEdgeDecision.allowed_iff _ _ _).mp allowed) (of_decide_eq_true paid)).2
  have cache := cached hn hm c e one red blue f priced banks r passed rest old
  refine ⟨run_value (prices hn hm) _ fuel H d vs base,
    run_no_split (prices hn hm) (fun _ => BoundedQuery.exact_value hn hm) _ fuel H d vs base cache
      (Nat.lt_succ_self _),?_⟩
  have calls := run_count (prices hn hm) (bill c f+4) fuel H d vs
  have extra : 3*vs.length = 3*rest.length+6 := by simp only [vs,queue,List.length_cons];omega
  rw [extra] at calls
  exact calls

end Multiflow.DoubleClique.Island.PureTagResume

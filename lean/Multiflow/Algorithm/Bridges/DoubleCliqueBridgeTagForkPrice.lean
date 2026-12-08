import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeShoreRead
import Multiflow.Algorithm.PathRecovery.DoubleCliquePureTagForkPull
import Multiflow.Algorithm.PathRecovery.DoubleCliqueForkCountRead

/-! (pull b far Q localCap) fork off a shore gate uses four original edge slots. Its two new
chords commute with the single gate tag, including their pinned prices. -/
namespace Multiflow.DoubleClique.Island.BridgeTagForkPrice
open ForkValueScan EdgePriceQuery OptimizedPricing
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE→ℕ} {v w : Fin G.nV} {t : Terminal n m}
variable (b : Fin G.nE→ℕ)

def tagged {k : ℕ} (b : Fin k→ℕ) : Fin (k+1)→ℕ := Fin.addCases b (fun _ : Fin 1 => 1)

variable (far : v≠w) (Q : FourFork (BridgeRepair.child G w t) (tagged b) v)
variable (localCap : ∀ j, (G.edge j).1=v ∨ (G.edge j).2=v → b j=c j)

include far Q in
private theorem oldIndex (j : Fin (G.nE+1))
    (inc : (((BridgeRepair.child G w t)).edge j).1=v ∨ (((BridgeRepair.child G w t)).edge j).2=v) : j.val<G.nE := by
  revert inc
  refine Fin.addCases (fun a _ => a.isLt) (fun i => ?_) j
  have no : G.terminal t≠v := (Q.ordinary t).symm
  simp [BridgeRepair.child,far.symm,no]

private def arm (i : Fin 2×Bool) : Fin G.nE :=
  ⟨(Q.arm i).val,oldIndex b far Q _ (by
    rcases Q.joined i with h|h
    · exact Or.inl (congrArg Prod.fst h)
    · exact Or.inr (congrArg Prod.snd h))⟩

private theorem slot (i : Fin 2×Bool) : (arm b far Q i).castAdd 1=Q.arm i := Fin.ext rfl

def pull : FourFork G c v where
  ordinary := Q.ordinary
  neighbor := Q.neighbor
  arm := ⟨arm b far Q, fun i j eq => Q.arm.injective (by rw [←slot b far Q i,←slot b far Q j,eq])⟩
  away := Q.away
  joined i := by
    have h := Q.joined i
    rw [←slot b far Q i] at h
    simpa only [Network.Joins,BridgeRepair.child,Fin.addCases_left] using h
  live i := by
    have h := Q.live i
    have join := Q.joined i
    rw [←slot b far Q i] at h join
    simp only [tagged,Fin.addCases_left] at h
    rw [←localCap _]
    · exact h
    · change (G.edge _).1=v ∨ (G.edge _).2=v
      simp only [Network.Joins,BridgeRepair.child,Fin.addCases_left] at join
      rcases join with E|E <;> simp [E]
  cover j pos inc := by
    have alive : 0<tagged b (j.castAdd 1) := by simpa [tagged,localCap _ inc] using pos
    obtain ⟨i,h⟩ := Q.cover (j.castAdd 1) alive (by simpa [BridgeRepair.child] using inc)
    exact ⟨i,Fin.castAdd_inj.mp ((slot b far Q i).trans h)⟩


def splitSupply (q : FourFork G c v) (a : Fin G.nE→ℕ) : Fin (queryGraph q).nE→ℕ :=
  Fin.addCases (fun j => if ForkRows.kept (v:=v) j then a j else 0) (fun _ => 1)

/-- Swapping the gate tag and the two chords preserves every edge sum
whose elementary price depends only on its endpoints. -/
theorem weight_eq (price : Fin G.nV×Fin G.nV→ℕ) :
    (∑ j : Fin ((G.nE+1)+2),queryCapacity Q j*price ((queryGraph Q).edge j)) =
      ∑ j : Fin ((G.nE+2)+1),tagged (splitSupply (pull b far Q localCap) b) j*
        price ((BridgeRepair.child (queryGraph (pull b far Q localCap)) w t).edge j) := by
  have ord : G.terminal t≠v := (Q.ordinary _).symm
  simp [Fin.sum_univ_add,queryCapacity,queryGraph,BridgeRepair.child,tagged,splitSupply,
    ForkRows.kept,Fin.sum_univ_two,pull,far.symm,ord,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem bill_eq (f : Pinned (queryGraph Q)) :
    bill (queryCapacity Q) f = bill (G:=BridgeRepair.child (queryGraph (pull b far Q localCap)) w t)
      (tagged (splitSupply (pull b far Q localCap) b)) f :=
  weight_eq b far Q localCap (fun z => siteDist (f.val z.1) (f.val z.2))

open private ticks degree_ticks from Multiflow.Existence.Splitting.DoubleCliqueForkRows

theorem degree_comm (u : Fin G.nV) :
    degree (queryGraph Q) (queryCapacity Q) u =
      degree (BridgeRepair.child (queryGraph (pull b far Q localCap)) w t)
        (tagged (splitSupply (pull b far Q localCap) b)) u := by
  rw [degree_ticks,degree_ticks]
  exact weight_eq b far Q localCap (ticks u)

theorem ceiling_comm :
    terminalCeiling (queryGraph Q) (queryCapacity Q)=
      terminalCeiling (BridgeRepair.child (queryGraph (pull b far Q localCap)) w t)
        (tagged (splitSupply (pull b far Q localCap) b)) := by
  exact Finset.sum_congr rfl (fun z _ => congrArg (fun q : ℕ => (q:ℝ)) (degree_comm b far Q localCap (G.terminal z)))

theorem value_eq (hn : 0<n) (hm : 0<m) :
    BoundedQuery.value (G:=queryGraph Q) hn hm (queryCapacity Q) =
      BoundedQuery.value (G:=(BridgeRepair.child (queryGraph (pull b far Q localCap)) w t)) hn hm (tagged (splitSupply (pull b far Q localCap) b)) := by
  let d := tagged (splitSupply (pull b far Q localCap) b)
  let f := BoundedQuery.labels (G:=queryGraph Q) hn hm (queryCapacity Q)
  let g := BoundedQuery.labels (G:=(BridgeRepair.child (queryGraph (pull b far Q localCap)) w t)) hn hm d
  have lo := (minimum_iff _ _).mp (BoundedQuery.labels_minimize (G:=queryGraph Q) hn hm (queryCapacity Q)) g
  have hi := (minimum_iff _ _).mp (BoundedQuery.labels_minimize (G:=(BridgeRepair.child (queryGraph (pull b far Q localCap)) w t)) hn hm d) f
  exact le_antisymm (lo.trans_eq (bill_eq b far Q localCap g))
    (hi.trans_eq (bill_eq b far Q localCap f).symm)

end Multiflow.DoubleClique.Island.BridgeTagForkPrice

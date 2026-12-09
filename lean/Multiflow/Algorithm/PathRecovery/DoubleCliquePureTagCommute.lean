import Multiflow.Algorithm.PathRecovery.DoubleCliquePureTagForkCache

/-! For a remote ordinary fork, both orders of a pure tag edit and a pairing
have the same cost on every pinned label. The arithmetic comparison uses
only the original edge, its two tags, and the four legs of the fork. -/
namespace Multiflow.DoubleClique.Island.PureTagForkCache
open EdgePriceQuery ForkValueScan OptimizedPricing
open private star chords bill_split from Multiflow.Complexity.Recursion.DoubleCliquePersistentScan
open private bill_tag from Multiflow.Algorithm.PathRecovery.DoubleCliquePureTagForkCache
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE→ℕ} {v : Fin G.nV}

/-- At a remote ordinary fork the original unit edge retains its capacity
in every paired query, even if a fork neighbor is one of its endpoints. -/
theorem remote_query_unit (Q : FourFork G c v) (e : Fin G.nE) (one : c e=1)
    (far : v≠(G.edge e).1 ∧ v≠(G.edge e).2) : queryCapacity Q (e.castAdd 2) = 1 := by
  have kept : ForkRows.kept (v:=v) e := ⟨far.1.symm,far.2.symm⟩
  simp [queryCapacity,kept,one]

theorem remote_bill_commute (Q : FourFork G c v) (e : Fin G.nE) (one : c e=1)
    (red : Bool→Fin n) (blue : Bool→Fin m) (r : Bool) (far : v≠(G.edge e).1 ∧ v≠(G.edge e).2)
    (i : Fin 3) (f : Pinned G) :
    let P := Q.permuted (permutation i)
    let A := (carry Q e red blue r far).permuted (permutation i)
    bill (queryCapacity A) f = bill (G:=tagNetwork (G:=queryGraph P) (e.castAdd 2) red blue)
      (cornerCapacity (queryCapacity P) (e.castAdd 2) r) f := by
  let P := Q.permuted (permutation i)
  let A := (carry Q e red blue r far).permuted (permutation i)
  have before := bill_tag e one red blue r f
  have after := bill_tag (G:=queryGraph P) (e.castAdd 2) (remote_query_unit P e one far) red blue r f
  have old := bill_split P f
  have new := bill_split A (tagPin e red blue f)
  have st : star A (tagPin e red blue f) = star P f := rfl
  have ch : chords A (tagPin e red blue f) = chords P f := rfl
  have edge : (queryGraph P).edge (e.castAdd 2) = G.edge e := by simp [queryGraph]
  have len : edgeLength (G:=queryGraph P) f (e.castAdd 2) = edgeLength (G:=G) f e := by simp only [edgeLength,edge]
  have fee : tagFee (G:=queryGraph P) (e.castAdd 2) red blue r f = tagFee (G:=G) e red blue r f := by simp only [tagFee,edge]
  rw [len,fee] at after
  rw [st,ch] at new
  change bill (queryCapacity A) (tagPin e red blue f) =
    bill (cornerCapacity (queryCapacity P) (e.castAdd 2) r) (tagPin (G:=queryGraph P) (e.castAdd 2) red blue f)
  omega

theorem remote_value_commute (hn : 0<n) (hm : 0<m) (Q : FourFork G c v) (e : Fin G.nE) (one : c e=1)
    (red : Bool→Fin n) (blue : Bool→Fin m) (r : Bool) (far : v≠(G.edge e).1 ∧ v≠(G.edge e).2)
    (i : Fin 3) :
    let P := Q.permuted (permutation i)
    let A := (carry Q e red blue r far).permuted (permutation i)
    BoundedQuery.value (G:=queryGraph A) hn hm (queryCapacity A) =
      BoundedQuery.value (G:=tagNetwork (G:=queryGraph P) (e.castAdd 2) red blue) hn hm
        (cornerCapacity (queryCapacity P) (e.castAdd 2) r) := by
  let P := Q.permuted (permutation i)
  let A := (carry Q e red blue r far).permuted (permutation i)
  let T := tagNetwork (G:=queryGraph P) (e.castAdd 2) red blue
  let d := cornerCapacity (queryCapacity P) (e.castAdd 2) r
  let f := BoundedQuery.labels (G:=queryGraph A) hn hm (queryCapacity A)
  let g := BoundedQuery.labels (G:=T) hn hm d
  have lo := (minimum_iff _ _).mp (BoundedQuery.labels_minimize (G:=queryGraph A) hn hm (queryCapacity A)) g
  have hi := (minimum_iff _ _).mp (BoundedQuery.labels_minimize (G:=T) hn hm d) f
  change bill (queryCapacity A) f = bill (G:=T) d g
  exact le_antisymm (lo.trans_eq (remote_bill_commute Q e one red blue r far i g))
    (hi.trans_eq (remote_bill_commute Q e one red blue r far i f).symm)

end Multiflow.DoubleClique.Island.PureTagForkCache

import Multiflow.Algorithm.TerminalCuts.DoubleCliqueOrdinaryBinPins
import Multiflow.Algorithm.TightEdges.DoubleCliqueLiveCoreArchive
import Multiflow.Algorithm.PathRecovery.DoubleCliqueDirectPeelRecovery
import Multiflow.Algorithm.Certificates.DoubleCliqueSmoothForkCache

/-! The failure of every pairing survives peeling direct terminals and
restricting to a component of the ordinary-edge graph. The baseline of
each new query is read from the same minimizing parent labeling. -/
namespace Multiflow.DoubleClique.Island.FrozenForkClosure
open CutParity EdgePriceQuery ForkValueScan LiveCore OptimizedPricing
open private bill_split bill_split_le star chords from Multiflow.Complexity.Recursion.DoubleCliquePersistentScan
open private slice keep_min from Multiflow.Algorithm.TerminalCuts.DoubleCliqueOrdinaryBinPins
open private mem_direct from Multiflow.Existence.InternalEdges.DoubleCliqueDirectTerminalEdges
open private base_eq from Multiflow.Algorithm.UnitReduction.DoubleCliqueForkGridPhase
variable {n m k : ℕ} {G : Network n m} {c d : Fin G.nE→ℕ} {x : Fin G.nV}

private def lift (Q : FourFork G d x) (agrees : ∀ e,((G.edge e).1=x ∨ (G.edge e).2=x) → d e=c e) :
    FourFork G c x where
  ordinary := Q.ordinary
  neighbor := Q.neighbor
  arm := Q.arm
  away := Q.away
  joined := Q.joined
  live i := by
    apply (agrees _ ?_).symm.trans (Q.live i)
    rcases Q.joined i with h|h <;> simp [h]
  cover e pos ends := Q.cover _ ((agrees _ ends).symm ▸ pos) ends

private theorem atVertex (W : (H : Network n m) → (Fin H.nE→ℕ) → ℕ) (law : ∀ H,ExactValue H (W H))
    (f : Pinned G) (Q : FourFork G d x)
    (agrees : ∀ e,((G.edge e).1=x ∨ (G.edge e).2=x) → d e=c e)
    (apart : ∀ g : Pinned G,bill d g+bill c f≤bill c g+bill d f)
    (closed : ∀ D : FourFork G c x,queryScan W (bill c f) D=none) :
    queryScan W (bill d f) Q=none := by
  let D := lift Q agrees
  have old := (choose_none _ _).mp (closed D)
  apply (choose_none _ _).mpr
  intro i same
  let A := D.permuted (permutation i)
  let B := Q.permuted (permutation i)
  obtain ⟨p,mp,ep⟩ := law (queryGraph A) (queryCapacity A)
  obtain ⟨q,mq,eq⟩ := law (queryGraph B) (queryCapacity B)
  change W (queryGraph B) (queryCapacity B)=bill d f at same
  apply old i
  change W (queryGraph A) (queryCapacity A)=bill c f
  rw [ep]
  apply le_antisymm
  · exact ((minimum_iff _ _).mp mp f).trans (bill_split_le A f)
  · have localLe := (minimum_iff _ _).mp mq p
    have oa := bill_split A p
    have ob := bill_split B p
    change bill (queryCapacity A) p+star B p=bill c p+chords B p at oa
    have share := apart p
    rw [eq] at same
    omega

private theorem inner (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (f : Pinned G) (min : f∈minimizers G c) :
    PureTagResume.prices hn hm G c=bill c f := by
  obtain ⟨a,ma,val⟩ := BoundedQuery.exact_value (G:=G) hn hm c
  exact val.trans (((minimum_iff _ _).mp ma f).antisymm ((minimum_iff _ _).mp min a))

theorem direct (hn : 0<n) (hm : 0<m) (a : DirectPeel.Data G c k) {base : ℕ}
    (cost : ∀ J,Optimal G c J → (base:ℝ)=2*value J)
    (closed : ∀ x,∀ Q : FourFork G c x,queryScan (PureTagResume.prices hn hm) base Q=none) :
    ∀ x,∀ Q : FourFork G a.capacity x,queryScan (PureTagResume.prices hn hm) (base-2*a.gain) Q=none := by
  let W := PureTagResume.prices hn hm
  let law := fun H : Network n m => BoundedQuery.exact_value (G:=H) hn hm
  obtain ⟨f,min,eq⟩ := law G c
  have val : base=bill c f := (base_eq hn hm cost).symm.trans eq
  have offset (g : Pinned G) : bill c g=bill a.capacity g+2*a.gain := by
    have h : (bill c g:ℝ)=(bill a.capacity g:ℝ)+2*(a.gain:ℝ) := by rw [bill_cast,bill_cast,a.offset]; ring
    exact_mod_cast h
  have fresh : base-2*a.gain=bill a.capacity f := by rw [val,offset]; omega
  intro x Q
  rw [fresh]
  apply atVertex (c:=c) W law f Q
  · intro e ends
    have off : e∉NoSleeves.directEdges G := by
      intro h
      obtain ⟨s,t,equal⟩ := (mem_direct G e).mp h
      rw [equal] at ends
      exact (ends.elim (fun h => Q.ordinary s h.symm) (fun h => Q.ordinary t h.symm))
    rw [a.residual]; simp [NoSleeves.residual,off]
  · intro g
    rw [offset f,offset g]; omega
  · exact val ▸ closed x

theorem component (hn : 0<n) (hm : 0<m) (B : OrdinaryBins.Bins G c) (f : Pinned G) (min : f∈minimizers G c)
    {base : ℕ} (cost : ∀ J,Optimal G c J → (base:ℝ)=2*value J)
    (closed : ∀ x,∀ Q : FourFork G c x,queryScan (PureTagResume.prices hn hm) base Q=none) (q : Fin G.nV) :
    ∀ x,∀ Q : FourFork G (B.mask q) x,queryScan (PureTagResume.prices hn hm) (bill (B.mask q) f) Q=none := by
  let W := PureTagResume.prices hn hm
  let law := fun H : Network n m => BoundedQuery.exact_value (G:=H) hn hm
  have val : base=bill c f := (base_eq hn hm cost).symm.trans (inner hn hm c f min)
  let rest := slice B (·≠q)
  have complementary (e) : B.mask q e+rest e=c e := by by_cases h : B.owner e=q <;> simp [rest,slice,OrdinaryBins.Bins.mask,h]
  have split (g : Pinned G) : bill (B.mask q) g+bill rest g=bill c g := by
    unfold bill
    rw [←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun e _ => (Nat.add_mul ..).symm.trans (congrArg (·*_) (complementary e)))
  have minRest : f∈minimizers G rest := keep_min B (·≠q) f min
  intro x Q
  have here : B.group x=q := by
    let i : FourPorts := (0,false)
    have h := Q.live i
    simp only [OrdinaryBins.Bins.mask] at h
    split at h
    · next good =>
      have pos : 0<c (Q.arm i) := by omega
      exact (B.incident _ pos x Q.ordinary (by rcases Q.joined i with h|h <;> simp [h])).trans good
    · contradiction
  apply atVertex (c:=c) W law f Q
  · intro e ends
    by_cases pos : 0<c e
    · have own := (B.incident e pos x Q.ordinary ends).symm.trans here
      simp [OrdinaryBins.Bins.mask,own]
    · simp [OrdinaryBins.Bins.mask,Nat.eq_zero_of_not_pos pos]
  · intro g
    have h := (minimum_iff _ _).mp minRest g
    have a := split g
    have b := split f
    omega
  · exact val ▸ closed x

/-- Pull back the original physical fork without changing any pairing
price, using the cached scalar of this mask. -/
theorem compact (hn : 0<n) (hm : 0<m) (T : View G c) {base : ℕ}
    (cost : ∀ J,Optimal G c J → (base:ℝ)=2*value J)
    (closed : ∀ x,∀ Q : FourFork G c x,queryScan (PureTagResume.prices hn hm) base Q=none) :
    ∀ x,∀ Q : FourFork T.graph T.capacity x,queryScan (PureTagResume.prices hn hm) base Q=none := by
  let W := PureTagResume.prices hn hm
  let law := fun H : Network n m => BoundedQuery.exact_value (G:=H) hn hm
  intro x Q
  have compare := T.scan_eq W law Q
  rw [←T.scalar_eq W law,show W G c=base from base_eq hn hm cost] at compare
  exact compare.symm.trans (closed _ _)

theorem compactDirect (hn : 0<n) (hm : 0<m) (hk : 0<k) (a : DirectPeel.Data G c k)
    (T : View G a.capacity) {base : ℕ} (old : FrozenInput G c base)
    (closed : ∀ x,∀ Q : FourFork G c x,queryScan (PureTagResume.prices hn hm) base Q=none) :
    ∀ x,∀ Q : FourFork T.graph T.capacity x,queryScan (PureTagResume.prices hn hm) (base-2*a.gain) Q=none :=
  compact hn hm T (a.cost hn hm hk old.attained) (direct hn hm a old.attained closed)

theorem compactComponent (hn : 0<n) (hm : 0<m) (B : OrdinaryBins.Bins G c) (f : Pinned G) (pin : f∈minimizers G c)
    {base : ℕ} (old : FrozenInput G c base)
    (closed : ∀ x,∀ Q : FourFork G c x,queryScan (PureTagResume.prices hn hm) base Q=none)
    (q : Fin G.nV) (T : View G (B.mask q)) :
    ∀ x,∀ Q : FourFork T.graph T.capacity x,queryScan (PureTagResume.prices hn hm) (bill (B.mask q) f) Q=none :=
  compact hn hm T (B.cached_value q hn hm f pin) (component hn hm B f pin old.attained closed q)

end Multiflow.DoubleClique.Island.FrozenForkClosure

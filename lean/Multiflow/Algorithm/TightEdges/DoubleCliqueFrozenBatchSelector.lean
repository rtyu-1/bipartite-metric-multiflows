import Multiflow.Algorithm.UnitReduction.DoubleCliqueBatchColorClassify

/-! Probe the unclassified physical slots together. One positive witness
leads to an actual red/blue candidate test. A failure permanently retires
one slot and a zero batch clears the whole remaining search. -/
namespace Multiflow.DoubleClique.Island.FrozenBatchSelector
open EdgePriceQuery PositiveSweepWork PositiveTagSelector OptimizedPricing
open PersistentForkLoop ForkTagPhases FrozenColorCache Multiflow.AlgorithmArithmeticSparse
open private marked marked_ops from Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveTagSelector
open private labelsReport labels_cost allowance_mono ordinaryList ordinaryList_spec from Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveSweepWork
variable {n m : ℕ}

private instance (u : Site n m) : Decidable (CoreSite u) := by
  cases u <;> first | exact isTrue (by constructor) | exact isFalse (by intro h; cases h)

structure Exposed (o : Output n m) (U : Finset (Fin o.graph.nE)) where
  edge : Fin o.graph.nE
  inside : edge∈U
  pin : Pinned o.graph
  cheapest : pin∈minimizers o.graph o.capacity
  positive : 0<edgeLength pin edge

/-- A physical positive edge and a minimizing label outside the core. -/
structure Noncore (o : Output n m) where
  edge : Fin o.graph.nE
  eligible : IsOrdinaryEdge o.graph edge ∧ o.capacity edge=1
  pin : Pinned o.graph
  cheapest : pin∈minimizers o.graph o.capacity
  positive : 0<edgeLength pin edge
  outside : ¬(CoreSite (pin.val (o.graph.edge edge).1) ∧ CoreSite (pin.val (o.graph.edge edge).2))

private def discover (hn : 0<n) (hm : 0<m) (o : Output n m) (U : Finset (Fin o.graph.nE))
    (live : ∀ e∈U,0<o.capacity e) :
    Work (Option (Exposed o U)) := by
  let K := BatchPriceQuery.scale U
  let tab := Vector.ofFn fun i => if i∈U then K*o.capacity i-1 else K*o.capacity i
  let d := fun i : Fin o.graph.nE => tab[i.val]
  have eq : d=BatchPriceQuery.probe o.capacity U := funext fun i => Vector.getElem_ofFn i.isLt
  let report := labelsReport (G:=o.graph) hn hm d
  let A := BatchPriceQuery.exposed U report.value
  have min : report.value∈minimizers o.graph (BatchPriceQuery.probe o.capacity U) :=
    eq ▸ BoundedQuery.labels_minimize hn hm d
  have old := (BatchPriceQuery.batch_correct _ (BoundedQuery.exact_value hn hm) o.capacity U live min).1
  let cost := report.ops+8*(o.graph.nE+1)^2
  if nonempty : A.Nonempty then
    let j := A.min' nonempty
    have mem := Finset.mem_filter.mp (A.min'_mem nonempty)
    exact ⟨some ⟨j,mem.1,report.value,old,mem.2⟩,cost⟩
  else exact ⟨none,cost⟩

private theorem discover_stop (hn : 0<n) (hm : 0<m) (o : Output n m) (U : Finset (Fin o.graph.nE))
    (live : ∀ e∈U,0<o.capacity e) (miss : (discover hn hm o U live).value=none) :
    ∀ j∈U,¬0<cutLength o.capacity j := by
  let K := BatchPriceQuery.scale U
  let tab := Vector.ofFn fun i => if i∈U then K*o.capacity i-1 else K*o.capacity i
  let d := fun i : Fin o.graph.nE => tab[i.val]
  let rep := labelsReport (G:=o.graph) hn hm d
  let A := BatchPriceQuery.exposed U rep.value
  have empty : A=∅ := by
    by_contra ne
    have h : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr ne
    dsimp only [A,rep,d,tab,K] at h
    simp only [discover,dif_pos h,reduceCtorEq] at miss
  have eq : d=BatchPriceQuery.probe o.capacity U := funext fun i => Vector.getElem_ofFn i.isLt
  have min : rep.value∈minimizers o.graph (BatchPriceQuery.probe o.capacity U) :=
    eq ▸ BoundedQuery.labels_minimize hn hm d
  have gone := (BatchPriceQuery.batch_support _ (BoundedQuery.exact_value hn hm) o.capacity U live min).2.mp empty
  exact fun j mem pos => Finset.not_mem_empty j (gone ▸ (Finset.mem_filter.mpr ⟨mem,pos⟩ : j∈BatchPriceQuery.support o.capacity U))

private theorem discover_ops (hn : 0<n) (hm : 0<m) (o : Output n m) (unit : ∀ e,o.capacity e≤1)
    (U : Finset (Fin o.graph.nE)) (live : ∀ e∈U,0<o.capacity e) :
    (discover hn hm o U live).ops≤allowance (1+o.graph.nV+o.graph.nE)+8*(o.graph.nE+1)^2 := by
  let K := BatchPriceQuery.scale U
  let tab := Vector.ofFn fun i => if i∈U then K*o.capacity i-1 else K*o.capacity i
  let d := fun i : Fin o.graph.nE => tab[i.val]
  have Kmax : K≤4*o.graph.nE+1 := by
    have n : U.card≤o.graph.nE := (Finset.card_le_univ U).trans_eq (Fintype.card_fin _)
    dsimp only [K,BatchPriceQuery.scale]; omega
  have cap (e : Fin o.graph.nE) : d e≤4*o.graph.nE+1 := by
    change tab[e.val]≤_
    rw [show tab[e.val]=(if e∈U then K*o.capacity e-1 else K*o.capacity e) from Vector.getElem_ofFn e.isLt]
    have := (Nat.mul_le_mul_left K (unit e)).trans_eq (Nat.mul_one _)
    split <;> omega
  have bound := Nat.add_le_add_right (labels_cost (G:=o.graph) hn hm d cap) (8*(o.graph.nE+1)^2)
  unfold discover
  dsimp only
  split <;> exact bound

def visitBudget (S : ℕ) := 4*allowance (S+4)+12*(S+1)^2+12*S+32

private theorem visit_ops (hn : 2≤n) (hm : 2≤m) (o : Output n m) (unit : ∀ e,o.capacity e≤1)
    {S : ℕ} (room : 1+o.graph.nV+o.graph.nE≤S) (U : Finset (Fin o.graph.nE))
    (live : ∀ e∈U,0<o.capacity e) :
    let h := discover (by omega : 0<n) (by omega : 0<m) o U live
    h.ops+3*(o.graph.nE+1)+4≤visitBudget S ∧
      ∀ j (ord : IsOrdinaryEdge o.graph j) (one : o.capacity j=1) (f : Pinned o.graph),h.ops+(marked hn hm o j ord one f).ops+3*(o.graph.nE+1)+4≤visitBudget S := by
  have d := discover_ops (by omega : 0<n) (by omega : 0<m) o unit U live
  have a := allowance_mono (show 1+o.graph.nV+o.graph.nE≤S+4 by omega)
  have b := allowance_mono (show 5+o.graph.nV+o.graph.nE≤S+4 by omega)
  have E : o.graph.nE≤S := by omega
  have sq := Nat.pow_le_pow_left (Nat.add_le_add_right E 1) 2
  unfold visitBudget
  dsimp only
  constructor
  · omega
  · intro j ord one f
    have charge := marked_ops hn hm o unit j ord one f
    omega

abbrev TagAt (hn : 2≤n) (hm : 2≤m) (o : Output n m) := Tag (by omega : 0<n) (by omega : 0<m) o

/-- Every failed test names a previously unclassified positive slot. One
last visit can report a successful tag or the absence of all remaining
positive prices. The numerator counts actual queries on this phase. -/
structure Result (hn : 2≤n) (hm : 2≤m) (o : Output n m) (U : Finset (Fin o.graph.nE)) (S : ℕ) where
  retired : Finset (Fin o.graph.nE)
  tag : Option (TagAt hn hm o)
  noncore : Option (Noncore o)
  batches : ℕ
  ops : ℕ
  inSet : retired⊆U
  safe : ∀ j∈retired,InnerEuler o.graph o.capacity →
    Frozen o.capacity j
  complete : tag=none → noncore=none → ∀ j∈U,0<cutLength o.capacity j → j∈retired
  batch_le : batches≤retired.card+1
  paid : ops≤batches*visitBudget S

/-- Every unsuccessful positive test erases the slot before issuing the
next batch. Both the final all-zero visit and the final hit are charged. -/
def selectAux (hn : 2≤n) (hm : 2≤m) (o : Output n m) (unit : ∀ j,o.capacity j≤1)
    (S : ℕ) (room : 1+o.graph.nV+o.graph.nE≤S) :
    (fuel : ℕ) → (U : Finset (Fin o.graph.nE)) → U.card≤fuel →
      (∀ j∈U,IsOrdinaryEdge o.graph j ∧ o.capacity j=1) → Result hn hm o U S
  | 0,U,enough,_ => by
    have empty : U=∅ := Finset.card_eq_zero.mp (by omega)
    subst U
    exact ⟨∅,none,none,0,0,fun _ h => h,by simp,by simp,by simp,by simp⟩
  | fuel+1,U,enough,elig => by
    have live' (j) (h : j∈U) : 0<o.capacity j := (elig j h).2 ▸ Nat.zero_lt_one
    let found := discover (by omega : 0<n) (by omega : 0<m) o U live'
    have bounds := visit_ops hn hm o unit room U live'
    let overhead :=  3*(o.graph.nE+1)+4
    match hit : found.value with
    | none =>
      exact ⟨∅,none,none,1,found.ops+overhead,by simp,by simp,
        fun _ _ j mem pos => (discover_stop (by omega) (by omega) o U live' hit j mem pos).elim,
        by simp,by simpa [overhead,Nat.add_assoc] using bounds.1⟩
    | some item =>
      let j := item.edge
      have eligible := elig j item.inside
      by_cases core : CoreSite (item.pin.val (o.graph.edge j).1) ∧ CoreSite (item.pin.val (o.graph.edge j).2)
      case neg =>
        exact ⟨∅,none,some ⟨j,eligible,item.pin,item.cheapest,item.positive,core⟩,1,found.ops+overhead,
          by simp,by simp,by simp,by simp,by simpa [overhead,Nat.add_assoc] using bounds.1⟩
      let tested := marked hn hm o j eligible.1 eligible.2 item.pin
      match passed : tested.value with
      | some a => exact ⟨∅,some a,none,1,found.ops+tested.ops+overhead,by simp,by simp,by simp,
          by simp,by simpa [overhead,Nat.add_assoc] using bounds.2 j eligible.1 eligible.2 item.pin⟩
      | none =>
        let V := U.erase j
        have inside : j∈U := item.inside
        have small : V.card≤fuel := by have := Finset.card_erase_add_one inside; dsimp only [V]; omega
        let tail := selectAux hn hm o unit S room fuel V small (fun v hv => elig v (Finset.mem_erase.mp hv).2)
        have fresh : j∉tail.retired := fun mem => Finset.not_mem_erase j U (tail.inSet mem)
        have size := Finset.card_insert_of_not_mem fresh
        refine ⟨insert j tail.retired,tail.tag,tail.noncore,tail.batches+1,found.ops+tested.ops+overhead+tail.ops,
          ?_,?_,?_,?_,?_⟩
        · intro z h
          rcases Finset.mem_insert.mp h with rfl|hm
          · exact inside
          · exact (Finset.mem_erase.mp (tail.inSet hm)).2
        · intro z h eu
          rcases Finset.mem_insert.mp h with rfl|hz
          · exact freeze_at hn hm o j eligible.1 eligible.2 eu item.pin item.cheapest core item.positive passed
          · exact tail.safe z hz eu
        · intro no regular z hz pos
          by_cases same : z=j
          · exact Finset.mem_insert.mpr (.inl same)
          · exact Finset.mem_insert.mpr (.inr (tail.complete no regular z (Finset.mem_erase.mpr ⟨same,hz⟩) pos))
        · rw [size]
          exact Nat.add_le_add_right tail.batch_le 1
        · have step := bounds.2 j eligible.1 eligible.2 item.pin
          calc
            found.ops+tested.ops+overhead+tail.ops ≤ visitBudget S+tail.batches*visitBudget S :=
              Nat.add_le_add (by simpa only [overhead,Nat.add_assoc] using step) tail.paid
            _ = _ := by ring

def select (hn : 2≤n) (hm : 2≤m) (o : Output n m) (unit : ∀ j,o.capacity j≤1)
    (S : ℕ) (room : 1+o.graph.nV+o.graph.nE≤S) (U : Finset (Fin o.graph.nE))
    (elig : ∀ j∈U,IsOrdinaryEdge o.graph j ∧ o.capacity j=1) :=
  selectAux hn hm o unit S room U.card U le_rfl elig

end Multiflow.DoubleClique.Island.FrozenBatchSelector

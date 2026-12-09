import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedWarmInputs
import Multiflow.Algorithm.TerminalCuts.DoubleCliqueActiveEmptySolve

/-! Connected calls made by the ordinary-component dispatcher. Adding an
arbitrary counter to each leaf changes the charge of the real dispatcher by
exactly the sum over its visited leaves, preserving the returned paths. -/
namespace Multiflow.DoubleClique.Island.ScopedFrozenBins.Rounded
open AlgorithmArithmeticSparse (Work)
open OptimizedPricing EdgePriceQuery GeneratorAssembly ForkGridPhase LiveCore
open private one from Multiflow.Algorithm.TightEdges.DoubleCliqueScopedFrozenBins
open private gather Fold.rows Fold.setupOps Fold.childOps Fold.restoreOps from Multiflow.Complexity.Recursion.DoubleCliqueOrdinaryBinWork
open private noDirect splitWithin from Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedPositiveCalls
variable {n m k : ℕ} {G : Network n m} {c : Fin G.nE → ℕ}

/-- The computational fields received by a connected callback. The other
fields of a frozen input and the connectivity and score witnesses are proofs. -/
structure LeafVisit (n m : ℕ) where
  graph : Network n m
  capacity : Fin graph.nE → ℕ
  price : ℕ
  cut : List (Fin graph.nE)
  calls : ℕ

private def visit {price : ℕ} (old : FrozenInput G c price) : LeafVisit n m :=
  ⟨G,c,price,old.cut,old.calls⟩

private def binVisit (B : OrdinaryBins.Bins G c) (pin : Pinned G)
    (cut : List (Fin G.nE)) (q : Fin G.nV) : LeafVisit n m :=
  let T := (prepare G (B.mask q)).value
  ⟨T.graph,T.capacity,bill (B.mask q) pin,T.projectCut (cut.filter fun e => B.owner e=q),0⟩

/-- On a connected input there is one callback on the input itself. A
disconnected input makes a common price query, then visits the compact
subgraph of each ordinary bin, with that bin's price and cut. -/
private def afterDirect (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE → ℕ)
    (base : ℕ) (cut : List (Fin G.nE)) (calls : ℕ) : List (LeafVisit n m) :=
  if (FrozenConnectivity.measured G).value=true then [⟨G,c,base,cut,calls⟩]
  else
    let B := (OrdinaryBins.prepare G c).value
    let pin := (RoundedPositiveCalls.labels hn hm c).value
    B.ids.map (binVisit B pin cut)

def componentVisits (hn : 0<n) (hm : 0<m) (base : ℕ) (old : FrozenInput G c base) :=
  afterDirect hn hm G c base old.cut old.calls

variable {V : Validity n m} [Hereditary V]

/-- Instrument the actual continuation. The observer sees the arguments
already supplied to the call and cannot change its path table. -/
def countLeaves (mark : LeafVisit n m → ℕ) (finish : ConnectedUnder n m k V) :
    ConnectedUnder n m k V := fun H d p data off reach valid =>
  let r := finish H d p data off reach valid
  ⟨r.value,r.ops+mark (visit data)⟩

private theorem gathered_counts (B : OrdinaryBins.Bins G c)
    (a b : ∀ q, DirectWork.Report G (B.mask q) k) (mark : Fin G.nV → ℕ)
    (same : ∀ q, (b q).answer=(a q).answer ∧ (b q).setupOps=(a q).setupOps ∧
      (b q).childOps=(a q).childOps+mark q ∧ (b q).restoreOps=(a q).restoreOps)
    (qs : List (Fin G.nV)) :
    let x := gather B a qs
    let y := gather B b qs
    Fold.rows y=Fold.rows x ∧ Fold.setupOps y=Fold.setupOps x ∧ Fold.childOps y=Fold.childOps x+(qs.map mark).sum ∧
      Fold.restoreOps y=Fold.restoreOps x := by
  induction qs with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons q qs ih =>
    dsimp only [gather,List.map_cons,List.sum_cons] at ih ⊢
    rcases same q with ⟨v,s,cost,r⟩
    exact ⟨congrArg₂ List.append (congrArg Subtype.val v) ih.1,
      congrArg₂ Nat.add s ih.2.1,by rw [cost,ih.2.2.1]; omega,
      congrArg₂ Nat.add r ih.2.2.2⟩

private theorem split_counts (hn : 0<n) (hm : 0<m) (mark : LeafVisit n m → ℕ)
    (finish : ConnectedUnder n m k V) (base : ℕ) (old : FrozenInput G c base)
    (off : NoSleeves.NoDirect c) (bound : V G c) :
    let B := (OrdinaryBins.prepare G c).value
    let pin := (RoundedPositiveCalls.labels hn hm c).value
    let xs := B.ids.map (binVisit B pin old.cut)
    let actual := splitWithin hn hm finish base old off bound
    let marked := splitWithin hn hm (countLeaves mark finish) base old off bound
    marked.value=actual.value ∧ marked.ops=actual.ops+(xs.map mark).sum := by
  let B := (OrdinaryBins.prepare G c).value
  let pin := (RoundedPositiveCalls.labels hn hm c).value
  have win : pin∈minimizers G c := RoundedPositiveCalls.labels_minimize hn hm c
  let a := one hn hm finish B pin win old off bound
  let b := one hn hm (countLeaves mark finish) B pin win old off bound
  let w := fun q => mark (binVisit B pin old.cut q)
  have h := gathered_counts B a b w (fun _ => ⟨rfl,rfl,rfl,rfl⟩) B.ids
  refine ⟨Subtype.ext h.1,?_⟩
  change _+_+Fold.setupOps (gather B b B.ids)+Fold.childOps (gather B b B.ids)+Fold.restoreOps (gather B b B.ids) =
    _+_+Fold.setupOps (gather B a B.ids)+Fold.childOps (gather B a B.ids)+Fold.restoreOps (gather B a B.ids)+_
  rw [h.2.1,h.2.2.1,h.2.2.2,List.map_map]
  change _+_+(Fold.childOps (gather B a B.ids)+(B.ids.map w).sum)+_ =
    _+_+Fold.childOps (gather B a B.ids)+_+(B.ids.map w).sum
  ac_rfl

theorem componentVisits_exact (hn : 0<n) (hm : 0<m) (mark : LeafVisit n m → ℕ)
    (finish : ConnectedUnder n m k V) (base : ℕ) (old : FrozenInput G c base)
    (off : NoSleeves.NoDirect c) (bound : V G c) :
    let actual := noDirect hn hm finish base old off bound
    let marked := noDirect hn hm (countLeaves mark finish) base old off bound
    marked.value=actual.value ∧ marked.ops=actual.ops+((componentVisits hn hm base old).map mark).sum := by
  dsimp only
  by_cases hit : (FrozenConnectivity.measured G).value=true
  · simp only [noDirect,componentVisits,afterDirect,visit,dif_pos hit,if_pos hit,countLeaves,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc,and_self]
  · obtain ⟨same,fees⟩ := split_counts hn hm mark finish base old off bound
    simp only [noDirect,componentVisits,afterDirect,visit,dif_neg hit,if_neg hit]
    exact ⟨same,by rw [fees,Nat.add_assoc]⟩

/-- The component list after the same direct-edge removal and compaction as
the solver. Empty or isolated bins never appear in the branch visiting bin IDs. -/
def frameVisits (hn : 0<n) (hm : 0<m) (k : ℕ) (base : ℕ) (old : FrozenInput G c base) :=
  let first := (DirectPeel.prepare G c k).value
  let T := (prepare G first.capacity).value
  afterDirect hn hm T.graph T.capacity (base-2*first.gain) (T.projectCut old.cut) 0

/-- The arbitrary observer identity holds for the public dispatcher,
including restoration of its final solution on the original edges. -/
theorem frameVisits_exact (hn : 0<n) (hm : 0<m) (hk : 0<k)
    (mark : LeafVisit n m → ℕ) (finish : ConnectedUnder n m k V)
    (base : ℕ) (old : FrozenInput G c base) (valid : V G c) :
    let actual := runUnder hn hm hk G c base old finish valid
    let marked := runUnder hn hm hk G c base old (countLeaves mark finish) valid
    marked.value=actual.value ∧ marked.ops=actual.ops+((frameVisits hn hm k base old).map mark).sum := by
  let a := (DirectPeel.prepare G c k).value
  let T := (prepare G a.capacity).value
  let child := T.transport hn hm (a.unit old.normal.1) (fun v ord =>
    Or.inr ((a.degrees v ord).trans (old.normal.2 v ord)))
    (fun p mp v ord _ => old.core p (a.minimizers_eq ▸ mp) v ord)
    (a.cost hn hm hk old.attained) old.cut (a.frozen hn hm hk old.correct)
      (fun v j p => old.loopless v j (p.trans_le (a.le j)))
      (FrozenForkClosure.direct hn hm a old.attained (old.closed hn hm))
  have good : V T.graph T.capacity := Hereditary.restrict T (Hereditary.reduce a.le valid)
  let off := T.retainedNoDirect a.noDirect
  have h := componentVisits_exact hn hm mark finish _ child off good
  let actual := noDirect hn hm finish _ child off good
  let tagged := noDirect hn hm (countLeaves mark finish) _ child off good
  have eq : tagged.value=actual.value := h.1
  have fee : tagged.ops=actual.ops+((frameVisits hn hm k base old).map mark).sum := h.2
  change a.recover hn hm hk (T.recover hn hm tagged.value) = a.recover hn hm hk (T.recover hn hm actual.value) ∧
    _+tagged.ops+DirectWork.restoreCharge tagged.value.val =
    _+actual.ops+DirectWork.restoreCharge actual.value.val+_
  rw [eq,fee]
  exact ⟨rfl,by ac_rfl⟩

/-- Every recorded input has all of the invariants passed to the real
callback, including its particular frozen cut and the inherited validity.
The statement quantifies only over entries actually selected in this run. -/
theorem frameVisit_input (hn : 0<n) (hm : 0<m) (hk : 0<k)
    (finish : ConnectedUnder n m k V) (base : ℕ) (old : FrozenInput G c base)
    (valid : V G c) (x : LeafVisit n m) (hx : x∈frameVisits hn hm k base old) :
    ∃ data : FrozenInput x.graph x.capacity x.price, data.cut=x.cut ∧ data.calls=x.calls ∧
      NoSleeves.NoDirect x.capacity ∧ ActiveEmptySolve.Reach x.graph x.capacity ∧ V x.graph x.capacity := by
  classical
  let Legal (v : LeafVisit n m) := ∃ data : FrozenInput v.graph v.capacity v.price,
    data.cut=v.cut ∧ data.calls=v.calls ∧ NoSleeves.NoDirect v.capacity ∧
      ActiveEmptySolve.Reach v.graph v.capacity ∧ V v.graph v.capacity
  let mark := fun v => if Legal v then 0 else 1
  have invisible : countLeaves mark finish = finish := by
    funext H d p data off reach bound
    have yes : Legal (visit data) := ⟨data,rfl,rfl,off,reach,bound⟩
    simp [countLeaves,mark,yes]
  have h := (frameVisits_exact hn hm hk mark finish base old valid).2
  rw [invisible] at h
  have zero : ((frameVisits hn hm k base old).map mark).sum=0 := by omega
  have hit : mark x ∈ (frameVisits hn hm k base old).map mark := List.mem_map_of_mem hx
  have le := List.single_le_sum (fun t _ => Nat.zero_le t) _ hit
  by_contra no
  have wrong : mark x=1 := if_neg no
  rw [zero,wrong] at le
  omega

end Multiflow.DoubleClique.Island.ScopedFrozenBins.Rounded

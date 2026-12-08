import Multiflow.Complexity.Recursion.DoubleCliqueOrdinaryBinWork
import Multiflow.Algorithm.UnitReduction.DoubleCliqueCleanupMass
import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenConnectivityWork

/-! Dispatch a connected frozen solve with an inherited ordinary-edge mass
bound. The witness passed to the child's recursion is erased. Peeling,
bin recovery and the selected child's work follow their physical rows. -/
namespace Multiflow.DoubleClique.Island.ScopedFrozenBins
open CutParity EdgePriceQuery OptimizedPricing ForkGridPhase GeneratorAssembly AlgorithmArithmeticSparse LiveCore
open private labelsReport from Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveSweepWork
open private gather rows_eq Fold.rows Fold.setupOps Fold.childOps Fold.restoreOps from Multiflow.Complexity.Recursion.DoubleCliqueOrdinaryBinWork
variable {n m k : ℕ} {G : Network n m} {c : Fin G.nE→ℕ}

abbrev Validity (n m : ℕ) := (G : Network n m) → (Fin G.nE→ℕ) → Prop

class Hereditary (V : Validity n m) : Prop where
  reduce : ∀ {H : Network n m} {d e : Fin H.nE→ℕ},(∀j,d j≤e j) → V H e → V H d
  restrict : ∀ {H : Network n m} {d : Fin H.nE→ℕ} (T : View H d),V H d → V T.graph T.capacity

abbrev ConnectedUnder (n m k : ℕ) (V : Validity n m) := (H : Network n m) → (d : Fin H.nE→ℕ) → (base : ℕ) →
  FrozenInput H d base → NoSleeves.NoDirect d →
  (∀ u v,Ordinary H u → Ordinary H v → Relation.ReflTransGen (OrdinaryLink H d) u v) →
  V H d → Work (Answer H d k)

abbrev MassBound (n m lim : ℕ) : Validity n m := fun H d => ForkTagPotential.mass H d≤lim
abbrev ConnectedWithin (n m k lim : ℕ) := ConnectedUnder n m k (MassBound n m lim)

theorem mass_mono (c d : Fin G.nE→ℕ) (le : ∀ e,c e≤d e) :
    ForkTagPotential.mass G c≤ForkTagPotential.mass G d := by
  unfold ForkTagPotential.mass
  apply Finset.sum_le_sum
  intro i _
  split <;> first | exact le i | exact le_rfl

instance massHereditary (limit : ℕ) : Hereditary (MassBound n m limit) where
  reduce le old := (mass_mono _ _ le).trans old
  restrict T old := by change ForkTagPotential.mass T.graph T.capacity≤_;rw [CleanupMass.compact_mass];exact old

variable {V : Validity n m} [Hereditary V]

private def one (hn : 0<n) (hm : 0<m) (finish : ConnectedUnder n m k V)
    (B : OrdinaryBins.Bins G c) (f : Pinned G) (pin : f∈minimizers G c) {base : ℕ} (old : FrozenInput G c base)
    (off : NoSleeves.NoDirect c) (bound : V G c) (q : Fin G.nV) : DirectWork.Report G (B.mask q) k := by
  let d := B.mask q
  let setup := prepare G d
  let T := setup.value
  let shape := B.normal old.normal.1 old.normal.2 q
  let score := bill d f
  let cut := old.cut.filter (fun e => B.owner e=q)
  let compact := T.transport hn hm shape.1 shape.2
    (fun g min v ord live => B.mask_core q f pin old.core g min v ord (B.group_of_degree q v ord live))
    (base:=score) (B.cached_value q hn hm f pin) cut (B.mask_frozen q hn hm f pin old.cut old.correct)
    (fun v j p => old.loopless v j (p.trans_le (show B.mask q j≤c j by unfold OrdinaryBins.Bins.mask; split <;> omega)))
    (FrozenForkClosure.component hn hm B f pin old.attained (old.closed hn hm) q)
  have lives (v : Fin T.graph.nV) (ord : Ordinary T.graph v) : B.group (T.vertex v)=q := by
    apply B.group_of_degree q _ ((T.ordinary v).mp ord)
    rw [←T.degree_eq,compact.normal.2 v ord]
    decide
  have nodirect : NoSleeves.NoDirect d := by
    intro e s t adj
    simp [d,OrdinaryBins.Bins.mask,off e s t adj]
  have childBound : V T.graph T.capacity := Hereditary.restrict T (Hereditary.reduce (by
    intro e
    change B.mask q e≤c e
    unfold OrdinaryBins.Bins.mask
    split <;> omega) bound)
  let solved := finish T.graph T.capacity score compact (T.retainedNoDirect nodirect)
    (fun u v ou ov => T.liftReach u v (B.path q _ _ (lives u ou) (lives v ov))) childBound
  exact ⟨T.recover hn hm solved.value,setup.ops+DirectWork.cutCharge T cut+4*G.nE+3*old.cut.length+8,
    solved.ops,DirectWork.restoreCharge solved.value.val⟩

private def splitWithin (hn : 0<n) (hm : 0<m)
    (finish : ConnectedUnder n m k V) (base : ℕ) (old : FrozenInput G c base)
    (off : NoSleeves.NoDirect c) (bound : V G c) : Work (Answer G c k) := by
  let bins := OrdinaryBins.prepare G c
  let B := bins.value
  let price := labelsReport hn hm c
  let pin : price.value∈minimizers G c := BoundedQuery.labels_minimize hn hm c
  let a := one hn hm finish B price.value pin old off bound
  let solved := gather B a B.ids
  let good := (B.assemble hn hm price.value pin (fun q => (a q).answer)).property
  exact ⟨⟨Fold.rows solved,(rows_eq hn hm B price.value pin a B.ids) ▸ good⟩,
    bins.ops+price.ops+Fold.setupOps solved+Fold.childOps solved+Fold.restoreOps solved⟩

/-- Keep the physical graph for the connected shortcut and split disconnected
ordinary graphs into their disjoint live bins. -/
private def noDirect (hn : 0<n) (hm : 0<m) (finish : ConnectedUnder n m k V)
    (base : ℕ) (old : FrozenInput G c base) (off : NoSleeves.NoDirect c)
    (bound : V G c) : Work (Answer G c k) :=
  let check := FrozenConnectivity.measured G
  let out := if hit : check.value=true then
    finish G c base old off ((FrozenConnectivity.check_iff c (fun i => by rw [old.one]; decide)).mp
      ((FrozenConnectivity.measured_eq G).symm.trans hit)) bound
  else splitWithin hn hm finish base old off bound
  ⟨out.value,check.ops+out.ops⟩

/-- Peel direct edges once. Every invoked compact connected child's mass is
bounded by the initial physical input, including graphs with parallel edges. -/
def runUnder (hn : 0<n) (hm : 0<m) (hk : 0<k) (G : Network n m) (c : Fin G.nE→ℕ)
    (base : ℕ) (old : FrozenInput G c base) (finish : ConnectedUnder n m k V) (valid : V G c) :
    Work (Answer G c k) :=
  let first := DirectPeel.prepare G c k
  let a := first.value
  let second := prepare G a.capacity
  let T := second.value
  let child := T.transport hn hm (a.unit old.normal.1) (fun v ord =>
    Or.inr ((a.degrees v ord).trans (old.normal.2 v ord)))
    (fun p mp v ord _ => old.core p (a.minimizers_eq ▸ mp) v ord)
    (a.cost hn hm hk old.attained) old.cut (a.frozen hn hm hk old.correct)
      (fun v j p => old.loopless v j (p.trans_le (a.le j)))
      (FrozenForkClosure.direct hn hm a old.attained (old.closed hn hm))
  have bound : V T.graph T.capacity := Hereditary.restrict T (Hereditary.reduce a.le valid)
  let solved := noDirect hn hm finish (base-2*a.gain) child (T.retainedNoDirect a.noDirect) bound
  ⟨a.recover hn hm hk (T.recover hn hm solved.value),
    first.ops+second.ops+DirectWork.cutCharge T old.cut+solved.ops+DirectWork.restoreCharge solved.value.val⟩

def runWithinMass (hn : 0<n) (hm : 0<m) (hk : 0<k) (G : Network n m) (c : Fin G.nE→ℕ)
    (base : ℕ) (old : FrozenInput G c base) (finish : ConnectedWithin n m k (ForkTagPotential.mass G c)) :
    Work (Answer G c k) :=
  runUnder hn hm hk G c base old finish (Nat.le_refl _)

end Multiflow.DoubleClique.Island.ScopedFrozenBins

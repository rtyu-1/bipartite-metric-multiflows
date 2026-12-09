import Multiflow.Algorithm.TerminalCuts.DoubleCliqueOrdinaryBinAssembly
import Multiflow.Algorithm.PathRecovery.DoubleCliqueDirectPeelFinish
import Multiflow.Algorithm.TightEdges.DoubleCliqueLiveCoreReach

/-! Solve disjoint ordinary components on their compact physical supports.
One dual pricing call is shared by all bins. Each connected continuation
receives its cached scalar, the original frozen cut and the pinning invariant. -/
namespace Multiflow.DoubleClique.Island.LiveCore
open CutParity EdgePriceQuery OptimizedPricing ForkGridPhase
open private labelsReport labels_cost from Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveSweepWork
variable {n m k : ℕ} {G : Network n m} {c : Fin G.nE→ℕ}

abbrev ConnectedFinish (n m k : ℕ) := (G : Network n m) → (c : Fin G.nE→ℕ) → (base : ℕ) →
  FrozenInput G c base → NoSleeves.NoDirect c →
  (∀ u v,Ordinary G u → Ordinary G v → Relation.ReflTransGen (OrdinaryLink G c) u v) → Answer G c k

private def part (hn : 0<n) (hm : 0<m) (finish : ConnectedFinish n m k)
    (B : OrdinaryBins.Bins G c) (f : Pinned G) (pin : f∈minimizers G c) {base : ℕ} (old : FrozenInput G c base)
    (off : NoSleeves.NoDirect c) (q : Fin G.nV) : Answer G (B.mask q) k := by
  let d := B.mask q
  let T := (prepare G d).value
  let shape := B.normal old.normal.1 old.normal.2 q
  let score := bill d f
  let compact := T.transport hn hm shape.1 shape.2
    (fun g min v ord live => B.mask_core q f pin old.core g min v ord (B.group_of_degree q v ord live))
    (base:=score) (B.cached_value q hn hm f pin) (old.cut.filter (fun e => B.owner e=q))
    (B.mask_frozen q hn hm f pin old.cut old.correct)
    (fun v j p => old.loopless v j (p.trans_le (show B.mask q j≤c j by unfold OrdinaryBins.Bins.mask; split <;> omega)))
    (FrozenForkClosure.component hn hm B f pin old.attained (old.closed hn hm) q)
  have lives (v : Fin T.graph.nV) (ord : Ordinary T.graph v) : B.group (T.vertex v)=q := by
    apply B.group_of_degree q _ ((T.ordinary v).mp ord)
    rw [←T.degree_eq,compact.normal.2 v ord]
    decide
  have nodirect : NoSleeves.NoDirect d := by
    intro e s t adj
    simp [d,OrdinaryBins.Bins.mask,off e s t adj]
  exact T.recover hn hm (finish T.graph T.capacity score compact (T.retainedNoDirect nodirect)
    fun u v ou ov => T.liftReach u v (B.path q _ _ (lives u ou) (lives v ov)))

/-- The compact children account for exactly the parent's physical slots.
Terminals shared between components do not duplicate any positive edge. -/
theorem component_edges (B : OrdinaryBins.Bins G c) (one : ∀e,c e=1) :
    (B.ids.map (fun q => (prepare G (B.mask q)).value.graph.nE)).sum=G.nE := by
  classical
  rw [←List.sum_toFinset _ B.distinct]
  have counts (q : Fin G.nV) : (prepare G (B.mask q)).value.graph.nE=∑ e,B.mask q e := by
    let T := (prepare G (B.mask q)).value
    have each (i : Fin T.graph.nE) : B.mask q (T.edge i)=1 := by
      have pos := T.pos i
      simp only [OrdinaryBins.Bins.mask,one] at pos ⊢
      split at pos <;> simp_all
    simpa [each] using T.sum_live (B.mask q) (fun _ h => h)
  simp_rw [counts]
  rw [Finset.sum_comm]
  have full (e : Fin G.nE) : ∑ q∈B.ids.toFinset,B.mask q e=1 := by
    simpa only [List.sum_toFinset _ B.distinct,one] using (B.sum_masks e).trans (one e)
  simp [full]

/-- A disconnected compact frozen leaf makes one parent pricing call and
invokes the continuation once per nonempty physical bin. -/
def withConnected (hn : 0<n) (hm : 0<m) (finish : ConnectedFinish n m k) : NoDirectFinish n m k :=
  fun G c _ old noDirect =>
    let B := (OrdinaryBins.prepare G c).value
    let f := (labelsReport hn hm c).value
    let pin : f∈minimizers G c := BoundedQuery.labels_minimize hn hm c
    B.assemble hn hm f pin (part hn hm finish B f pin old noDirect)

end Multiflow.DoubleClique.Island.LiveCore

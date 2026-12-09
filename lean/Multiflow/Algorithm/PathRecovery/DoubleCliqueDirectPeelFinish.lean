import Multiflow.Algorithm.TightEdges.DoubleCliqueLiveCoreArchive
import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenForkClosure

/-! Remove all terminal-terminal edges before invoking a frozen leaf. Transfer
the stored physical cut with a Boolean lookup table and restore the residual
paths and the removed direct paths on the original edge IDs. -/
namespace Multiflow.DoubleClique.Island.LiveCore
open GeneratorAssembly OptimizedPricing ForkGridPhase
open private endpoint₁ endpoint₂ color_eq from Multiflow.Algorithm.TightEdges.DoubleCliqueLiveCoreFrozen
variable {n m k : ℕ} {G : Network n m} {c : Fin G.nE→ℕ}

private def markCut {s : ℕ} (ids : List (Fin s)) (acc : Vector Bool s) : Vector Bool s :=
  ids.foldl (fun a i => a.set i.val true) acc

private theorem markCut_spec {s : ℕ} (ids : List (Fin s)) (a : Vector Bool s) (e : Fin s) :
    (markCut ids a)[e.val]=true ↔ e∈ids ∨ a[e.val]=true := by
  induction ids generalizing a with
  | nil => simp [markCut]
  | cons i ids ih =>
    change (markCut ids (a.set i.val true))[e.val]=true ↔ _
    rw [ih,List.mem_cons,Vector.getElem_set]
    by_cases h : i=e
    · simp [h]
    · have ne : i.val≠e.val := fun eq => h (Fin.ext eq)
      simp [Ne.symm h,ne]

namespace View
variable (T : View G c)

/-- Visit the supplied list once and test each retained physical ID once.
This also deduplicates repeated old IDs. -/
def projectCut (old : List (Fin G.nE)) : List (Fin T.graph.nE) :=
  let table := markCut old (Vector.replicate G.nE false)
  (List.finRange T.graph.nE).filter (fun e => table[(T.edge e).val])

theorem projectCut_mem (old : List (Fin G.nE)) (e : Fin T.graph.nE) :
    e∈T.projectCut old ↔ T.edge e∈old := by
  simp [projectCut,markCut_spec]

private theorem ordinaryEdge_iff (e : Fin T.graph.nE) :
    IsOrdinaryEdge T.graph e ↔ IsOrdinaryEdge G (T.edge e) := by
  rw [IsOrdinaryEdge, IsOrdinaryEdge,←endpoint₁ T,←endpoint₂ T]
  exact and_congr (T.ordinary _) (T.ordinary _)

theorem projectedCorrect (hn : 0<n) (hm : 0<m) (old : List (Fin G.nE))
    (original : PositiveSweep.Correct c (.frozen old)) :
    PositiveSweep.Correct T.capacity (.frozen (T.projectCut old)) := by
  have mem (e) : e∈T.projectCut old ↔ IsOrdinaryEdge T.graph e ∧ 0<T.capacity e ∧ 0<cutLength T.capacity e := by
    rw [T.projectCut_mem,original.1 (T.edge e),T.ordinaryEdge_iff]
    rw [Nat.pos_iff_ne_zero,Nat.pos_iff_ne_zero]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      by simpa only [Nat.pos_iff_ne_zero] using not_congr (T.cut_zero_iff e)
  have half (F : Stock T.graph) (opt : Optimal T.graph T.capacity F) :
      PositiveSweep.HalfOn F (T.projectCut old) := by
    intro j mem
    simpa only [color_eq T] using
      original.2.1 (T.stock F) (T.optimal hn hm opt) (T.edge j) ((T.projectCut_mem old j).mp mem)
  obtain ⟨_,_,F,best,_,slack⟩ := all_minimizers_price T.capacity (pinned_minmax _ hn hm)
  exact ⟨mem,half,F,best,half F best,slack⟩

theorem retainedNoDirect (off : NoSleeves.NoDirect c) : NoSleeves.NoDirect T.capacity := by
  intro e s t join
  apply off (T.edge e) s t
  rcases join with h|h
  · left
    rw [←T.endpoints,h]
    simp [T.terminal]
  · right
    rw [←T.endpoints,h]
    simp [T.terminal]

/-- A compact leaf inherits the minimizer condition only on positive-degree
ordinary vertices; discarded isolated vertices may have arbitrary labels. -/
def transport (hn : 0<n) (hm : 0<m) (unit : ∀ i,c i≤1)
    (degrees : ∀ v,CutParity.Ordinary G v → degree G c v=0 ∨ degree G c v=4)
    (core : ∀ p∈minimizers G c,∀ v,CutParity.Ordinary G v → 0<degree G c v → CoreSite (p.val v))
    {base : ℕ} (cost : ∀ J,Optimal G c J → (base:ℝ)=2*value J)
    (cut : List (Fin G.nE)) (correct : PositiveSweep.Correct c (.frozen cut)) (loops : PhysicalForks.Loopless G c)
    (stops : ∀ x,∀ Q : FourFork G c x,ForkValueScan.queryScan (PureTagResume.prices hn hm) base Q=none) :
    FrozenInput T.graph T.capacity base := by
  let norm := T.normal unit degrees
  refine ⟨norm.1,norm.2,?_,fun J opt => (cost _ (T.optimal hn hm opt)).trans (congrArg (2*·) (T.value_eq J)),
    T.projectCut cut,0,Nat.zero_le _,T.projectedCorrect hn hm cut correct,
    fun _ j p eq => loops _ _ p ((T.endpoints j).symm.trans (congrArg (Prod.map T.vertex T.vertex) eq)),fun _ _ => FrozenForkClosure.compact hn hm T cost stops⟩
  intro p mp v hv
  have live : 0<degree G c (T.vertex v) := by rw [←T.degree_eq,norm.1.2 v hv];decide
  simpa only [T.extend_at] using core (T.extendPin p) (T.extend_min p mp) _ ((T.ordinary _).mp hv) live

/-- A projected cut has at most one entry per compact physical edge. -/
theorem projectCut_length (cut : List (Fin G.nE)) : (T.projectCut cut).length≤T.graph.nE :=
  (List.length_filter_le _ _).trans_eq List.length_finRange

end View

/-- A compact frozen solver may take as input the absence of direct edges. -/
abbrev NoDirectFinish (n m k : ℕ) := (G : Network n m) → (c : Fin G.nE→ℕ) → (base : ℕ) →
  FrozenInput G c base → NoSleeves.NoDirect c → Answer G c k

/-- Direct paths are peeled in one pass. The continuation gets an all-one
compact instance and the inherited cut; it makes zero new boundary queries. -/
def withNoDirect (hn : 0<n) (hm : 0<m) (hk : 0<k) (finish : NoDirectFinish n m k) : Finish n m k :=
  fun H d base old =>
    let a := (DirectPeel.prepare H d k).value
    let T := (prepare H a.capacity).value
    let child := T.transport hn hm (a.unit old.normal.1) (fun v ord =>
      Or.inr ((a.degrees v ord).trans (old.normal.2 v ord)))
      (fun p mp v ord _ => old.core p (a.minimizers_eq ▸ mp) v ord)
      (a.cost hn hm hk old.attained) old.cut (a.frozen hn hm hk old.correct)
      (fun v j p => old.loopless v j (p.trans_le (a.le j)))
      (FrozenForkClosure.direct hn hm a old.attained (old.closed hn hm))
    a.recover hn hm hk (T.recover hn hm (finish T.graph T.capacity (base-2*a.gain) child
      (T.retainedNoDirect a.noDirect)))

end Multiflow.DoubleClique.Island.LiveCore

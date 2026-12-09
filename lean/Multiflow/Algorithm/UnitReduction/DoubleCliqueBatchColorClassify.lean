import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenColorCache

/-! A failed pure-color test at a single exposed label produces a
permanent grid certificate using only the actual two endpoint labels. -/
namespace Multiflow.DoubleClique.Island.FrozenBatchSelector
open EdgePriceQuery PositiveEdgeStep PositiveSweepWork PositiveTagSelector OptimizedPricing
open PersistentForkLoop PureTagResume FrozenColorCache
open private marked colors colors_miss testAt active from Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveTagSelector
open private attempt_value from Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveSweepWork
variable {n m : ℕ}

theorem freeze_at (hn : 2≤n) (hm : 2≤m) (o : Output n m) (e : Fin o.graph.nE)
    (ord : IsOrdinaryEdge o.graph e) (one : o.capacity e=1) (eu : InnerEuler o.graph o.capacity)
    (f : Pinned o.graph) (old : f∈minimizers o.graph o.capacity)
    (cores : CoreSite (f.val (o.graph.edge e).1) ∧ CoreSite (f.val (o.graph.edge e).2))
    (pos : 0<edgeLength f e) (missed : (marked hn hm o e ord one f).value=none) :
    Frozen o.capacity e := by
  let u := f.val (o.graph.edge e).1
  let v := f.val (o.graph.edge e).2
  have ne : u≠v := fun h => pos.ne' ((siteDist_eq_zero _ _).mpr h)
  have hfit : CoreSite u ∧ CoreSite v ∧ siteDist u v≠0 :=
    ⟨cores.1,cores.2,mt (siteDist_eq_zero _ _).mp ne⟩
  have nothing : (colors (testAt hn hm o e f (bill o.capacity f))).value=none := by
    cases h : (colors (testAt hn hm o e f (bill o.capacity f))).value with
    | none => rfl
    | some w => simp [marked,hfit,h,u,v] at missed
  let red := fun b => (tags hn hm u v b).1
  let blue := fun b => (tags hn hm u v b).2
  let H := tagNetwork e red blue
  let W := prices (by omega : 0<n) (by omega : 0<m) H
  let test := UnitEdgeDecision.test (G:=o.graph) u v (bill o.capacity f) W o.capacity e
  have fail (r : Bool) : test r=false :=
    (attempt_value (G:=o.graph) (by omega) (by omega) o.capacity e u v red blue
      (bill o.capacity f) r).symm.trans (colors_miss (testAt hn hm o e f (bill o.capacity f)) nothing r)
  have stop : UnitEdgeDecision.choose test=none := by simp [UnitEdgeDecision.choose,fail]
  have which := UnitEdgeDecision.choose_correct o.capacity e one ord eu red blue f old
    (active f e ne) (tags_fit hn hm cores.1 cores.2 ne) W (BoundedQuery.exact_value (by omega) (by omega))
    (pinned_minmax _ (by omega) (by omega)) (pinned_minmax _ (by omega) (by omega))
  dsimp only at which
  rw [show UnitEdgeDecision.choose (UnitEdgeDecision.test (G:=o.graph) _ _ (bill o.capacity f) W o.capacity e)=none
    from stop] at which
  intro _ _ F opt _ b
  cases b
  · exact (which F opt).1
  · exact (which F opt).2

end Multiflow.DoubleClique.Island.FrozenBatchSelector

import Multiflow.Algorithm.UnitReduction.DoubleCliqueActiveForkQueue
import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeClassifiedEmpty

/-! An empty-cut component can discard isolated terminal names before
its midpoint, bridge and canonical tests. Edge indices and capacities
stay fixed. No scalar query is repeated by the transport. -/
namespace Multiflow.DoubleClique.Island.ActiveTerminals.View
open OptimizedPricing LiveCore ForkValueScan CutParity
open private physicalFork left right from Multiflow.Algorithm.UnitReduction.DoubleCliqueActiveForkQueue
open private base_eq from Multiflow.Algorithm.UnitReduction.DoubleCliqueForkGridPhase
variable {n m : ℕ} {G : Network n m} (T : View G) {c : Fin G.nE→ℕ}

theorem physicalOrdinary (e : Fin G.nE) : IsOrdinaryEdge T.graph e ↔ IsOrdinaryEdge G e := by
  change (Ordinary T.graph _ ∧ Ordinary T.graph _) ↔ (Ordinary G _ ∧ Ordinary G _)
  rw [T.ordinary,T.ordinary,left T e,right T e]

theorem physicalMass (c : Fin G.nE→ℕ) : ordinaryMass T.graph c=ordinaryMass G c := by
  classical
  unfold ordinaryMass
  apply Finset.sum_congr rfl
  intro j _
  rw [T.physicalOrdinary]

theorem physicalScore (c : Fin G.nE→ℕ) : BridgeMassOrder.score T.graph c=BridgeMassOrder.score G c := by
  unfold BridgeMassOrder.score;rw [T.physicalMass];rfl

theorem noDirect (old : NoSleeves.NoDirect (G:=G) c) : NoSleeves.NoDirect (G:=T.graph) c := by
  intro e s t join
  apply old e (T.tag s) (T.tag t)
  rcases join with h|h
  all_goals first
    | exact Or.inl ((T.edges _).symm.trans ((congrArg (Prod.map T.vertex T.vertex) h).trans (Prod.ext (T.commute _) (T.commute _))))
    | exact Or.inr ((T.edges _).symm.trans ((congrArg (Prod.map T.vertex T.vertex) h).trans (Prod.ext (T.commute _) (T.commute _))))

private theorem compactLink (u : Fin T.graph.nV) (v : Fin G.nV) (step : OrdinaryLink G c (T.vertex u) v) :
    ∃ j,T.vertex j=v ∧ OrdinaryLink T.graph c u j := by
  obtain ⟨e,adj,pos,ou,ov⟩ := step
  rcases adj with eq|eq
  · have p := (T.edges e).trans eq
    have l : (T.graph.edge e).1=u := T.vertex.injective (congrArg Prod.fst p)
    have r : T.vertex (T.graph.edge e).2=v := congrArg Prod.snd p
    exact ⟨_,r,e,Or.inl (Prod.ext l rfl),pos,(T.ordinary _).mpr ou,(T.ordinary _).mpr (r ▸ ov)⟩
  · have p := (T.edges e).trans eq
    have l : T.vertex (T.graph.edge e).1=v := congrArg Prod.fst p
    have r : (T.graph.edge e).2=u := T.vertex.injective (congrArg Prod.snd p)
    exact ⟨_,l,e,Or.inr (Prod.ext rfl r),pos,(T.ordinary _).mpr ou,(T.ordinary _).mpr (l ▸ ov)⟩

theorem compactReach (u v : Fin T.graph.nV)
    (path : Relation.ReflTransGen (OrdinaryLink G c) (T.vertex u) (T.vertex v)) :
    Relation.ReflTransGen (OrdinaryLink T.graph c) u v := by
  have lift {w} (h : Relation.ReflTransGen (OrdinaryLink G c) (T.vertex u) w) :
      ∃ x,T.vertex x=w ∧ Relation.ReflTransGen (OrdinaryLink T.graph c) u x := by
    induction h with
    | refl => exact ⟨u,rfl,.refl⟩
    | tail _ step ih =>
      obtain ⟨x,rfl,start⟩ := ih
      obtain ⟨y,eq,link⟩ := T.compactLink x _ step
      exact ⟨y,eq,start.tail link⟩
  obtain ⟨x,h,p⟩ := lift path
  exact T.vertex.injective h ▸ p

theorem positive_cut (pn : 0<n) (pm : 0<m) (pr : 0<T.red) (pb : 0<T.blue)
    (e : Fin G.nE) (pos : 0<c e) : 0<cutLength (G:=T.graph) c e ↔ 0<cutLength (G:=G) c e := by
  let W := PureTagResume.prices pn pm G
  let U := PureTagResume.prices pr pb T.graph
  rw [←EdgePriceQuery.readPrice_positive_iff W (BoundedQuery.exact_value pn pm) c e pos,
    ←EdgePriceQuery.readPrice_positive_iff U (BoundedQuery.exact_value pr pb) c e pos]
  unfold EdgePriceQuery.readPrice
  rw [show W c=U c from T.physical_price pn pm pr pb c,
    show W (EdgePriceQuery.probe c e)=U (EdgePriceQuery.probe c e) from T.physical_price pn pm pr pb _]

def emptyInput (pn : 0<n) (pm : 0<m) (hr : 2≤T.red) (hb : 2≤T.blue) {price : ℕ}
    (old : FrozenInput G c price) (empty : old.cut=[]) : FrozenInput T.graph c price := by
  let pr : 0<T.red := by omega
  let pb : 0<T.blue := by omega
  have normal := T.normal c old.normal
  have loops : PhysicalForks.Loopless T.graph c := by
    intro v e pos eq
    exact old.loopless _ _ pos ((T.edges _).symm.trans (congrArg (Prod.map T.vertex T.vertex) eq))
  have closed (hr' : 0<T.red) (hb' : 0<T.blue) (x) (F : FourFork T.graph c x) :
      queryScan (PureTagResume.prices hr' hb') price F=none := by
    rw [←T.physical_scan pn pm hr' hb']; exact old.closed pn pm _ _
  have attained (J) (best : Optimal T.graph c J) : (price:ℝ)=2*value J :=
    (old.attained (T.stock J) ((T.optimal c J).mpr best)).trans (congrArg (fun z : ℝ => 2*z) (T.score J))
  refine ⟨normal,old.one,?_,attained,[],0,Nat.zero_le _,?_,loops,closed⟩
  · apply ForkCoreScan.core_after_tests hr hb c normal old.one (fun v _ => loops v) (PureTagResume.prices pr pb)
      (fun _ => BoundedQuery.exact_value pr pb)
    intro v ord
    let F := PhysicalForks.atVertex T.graph c normal loops v ord
    have priceEq : PureTagResume.prices pr pb T.graph c=price := base_eq pr pb attained
    exact ⟨F,by rw [priceEq];exact closed pr pb v F⟩
  · have noHit (e : Fin G.nE) (ord : IsOrdinaryEdge T.graph e) (pos : 0<c e) : ¬0<cutLength (G:=T.graph) c e := by
      intro h
      have mem := (old.correct.1 e).mpr ⟨(T.physicalOrdinary e).mp ord,pos,(T.positive_cut pn pm pr pb e pos).mp h⟩
      simp [empty] at mem
    obtain ⟨_,_,F,best,_,slack⟩ := all_minimizers_price (G:=T.graph) c (pinned_minmax _ pr pb)
    refine ⟨fun e => ⟨by simp,fun ⟨o,p,h⟩ => (noHit e o p h).elim⟩,fun _ _ _ h => by simp at h,
      F,best,(fun _ h => by simp at h),slack⟩

end Multiflow.DoubleClique.Island.ActiveTerminals.View

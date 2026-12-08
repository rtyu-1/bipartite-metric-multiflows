import Multiflow.Algorithm.TightEdges.DoubleCliqueLiveCore
import Multiflow.Existence.Reassembly.DoubleCliqueComponentBoundary

/-! Every ordinary walk along positive old edges lifts to a walk on the
compact physical slots, including in the presence of parallel edges. -/
namespace Multiflow.DoubleClique.Island.LiveCore.View
open CutParity
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE→ℕ} (T : View G c)

private theorem liftLink (u : Fin T.graph.nV) (v : Fin G.nV) (step : OrdinaryLink G c (T.vertex u) v) :
    ∃ j,T.vertex j=v ∧ OrdinaryLink T.graph T.capacity u j := by
  obtain ⟨e,adj,pos,ou,ov⟩ := step
  obtain ⟨i,rfl⟩ := T.cover e pos
  rcases adj with eq|eq
  · have p := (T.endpoints i).trans eq
    have l : (T.graph.edge i).1=u := T.vertex.injective (congrArg Prod.fst p)
    have r : T.vertex (T.graph.edge i).2=v := congrArg Prod.snd p
    exact ⟨_,r,i,Or.inl (Prod.ext l rfl),pos,(T.ordinary _).mpr ou,(T.ordinary _).mpr (r ▸ ov)⟩
  · have p := (T.endpoints i).trans eq
    have l : T.vertex (T.graph.edge i).1=v := congrArg Prod.fst p
    have r : (T.graph.edge i).2=u := T.vertex.injective (congrArg Prod.snd p)
    exact ⟨_,l,i,Or.inr (Prod.ext rfl r),pos,(T.ordinary _).mpr ou,(T.ordinary _).mpr (l ▸ ov)⟩

theorem liftReach (u v : Fin T.graph.nV)
    (path : Relation.ReflTransGen (OrdinaryLink G c) (T.vertex u) (T.vertex v)) :
    Relation.ReflTransGen (OrdinaryLink T.graph T.capacity) u v := by
  have lift {w} (h : Relation.ReflTransGen (OrdinaryLink G c) (T.vertex u) w) :
      ∃ x,T.vertex x=w ∧ Relation.ReflTransGen (OrdinaryLink T.graph T.capacity) u x := by
    induction h with
    | refl => exact ⟨u,rfl,.refl⟩
    | tail _ step ih =>
      obtain ⟨x,rfl,start⟩ := ih
      obtain ⟨y,eq,link⟩ := T.liftLink x _ step
      exact ⟨y,eq,start.tail link⟩
  obtain ⟨x,h,p⟩ := lift path
  exact T.vertex.injective h ▸ p

end Multiflow.DoubleClique.Island.LiveCore.View

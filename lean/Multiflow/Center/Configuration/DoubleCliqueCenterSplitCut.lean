import Multiflow.Center.Configuration.DoubleCliqueCenterSplitPrice
import Multiflow.Existence.Reassembly.DoubleCliquePhysicalIsland

/-! Cut an original simple route at a four-port vertex. The exterior
segments retain the physical edge list, in its original order. -/
namespace Multiflow.DoubleClique.Island.CenterSplit
variable {n m : ℕ} {G : Network n m}

structure Ports (G : Network n m) where
  center : Fin G.nV
  edge : Fin 4 → Fin G.nE
  neighbor : Fin 4 → Fin G.nV
  joins : ∀ i, G.Joins (edge i) center (neighbor i)

def Outside (P : Ports G) (s : PhysicalSteps G) : Prop := ∀ e ∈ s.map Prod.fst, e ∉ Set.range P.edge

private theorem outside_of_avoid (P : Ports G) {s t} {xs : PhysicalSteps G}
    (h : G.WalksTo s xs t) (avoid : P.center ∉ s :: xs.map Prod.snd) : Outside P xs := by
  intro e he
  rintro ⟨i,rfl⟩
  obtain ⟨l,r⟩ := endpoints_visited xs h he
  rcases P.joins i with eq | eq
  · exact avoid (by simpa only [eq] using l)
  · exact avoid (by simpa only [eq] using r)

private theorem head_outside (P : Ports G) {e u v} (h : G.Joins e u v)
    (hu : u ≠ P.center) (hv : v ≠ P.center) : e ∉ Set.range P.edge := by
  rintro ⟨i,rfl⟩
  rcases P.joins i with hi | hi <;> rcases h with hh | hh <;> rw [hi] at hh <;>
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hh <;> simp_all

private theorem tag {P : Ports G} (all : ∀ f w, G.Joins f P.center w → f ∈ Set.range P.edge)
    {e u} (h : G.Joins e P.center u) : ∃ i, e = P.edge i ∧ u = P.neighbor i := by
  obtain ⟨i,rfl⟩ := all _ _ h
  refine ⟨i,rfl,?_⟩
  rcases h with hh | hh <;> rcases P.joins i with hi | hi <;> rw [hi] at hh <;>
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hh <;> simp_all

/-- The two physical arms of a through path. Its orientation is retained. -/
structure Through {P : Ports G} {s t} (xs : PhysicalSteps G) (i j : Fin 4) where
  head : PhysicalSteps G
  tail : PhysicalSteps G
  left : G.WalksTo s head (P.neighbor i)
  right : G.WalksTo (P.neighbor j) tail t
  leftOutside : Outside P head
  rightOutside : Outside P tail
  list_eq : xs.map Prod.fst = head.map Prod.fst ++ [P.edge i,P.edge j] ++ tail.map Prod.fst

theorem decompose (P : Ports G) (all : ∀ f w, G.Joins f P.center w → f ∈ Set.range P.edge)
    {s t} (xs : PhysicalSteps G) (h : G.WalksTo s xs t) (simple : (s :: xs.map Prod.snd).Nodup)
    (start : s ≠ P.center) (last : t ≠ P.center) :
    Outside P xs ∨ ∃ i j, i ≠ j ∧ Nonempty (Through (P:=P) (s:=s) (t:=t) xs i j) := by
  induction xs generalizing s with
  | nil => left; intro e he; simp at he
  | cons st xs ih =>
    obtain ⟨e,w⟩ := st
    obtain ⟨first,rest⟩ := h
    by_cases hit : w = P.center
    · subst w
      cases xs with
      | nil => change P.center = t at rest; exact False.elim (last rest.symm)
      | cons st ys =>
        obtain ⟨f,y⟩ := st
        obtain ⟨second,tail⟩ := rest
        obtain ⟨i,rfl,si⟩ := tag all first.symm
        obtain ⟨j,rfl,yj⟩ := tag all second
        have simpTail := (List.nodup_cons.mp simple).2
        have hold : P.center ∉ y :: ys.map Prod.snd := (List.nodup_cons.mp simpTail).1
        have distinct : i ≠ j := by
          intro eq
          subst j
          have sy : s = y := si.trans yj.symm
          apply (List.nodup_cons.mp simple).1
          suffices s ∈ P.center :: y :: ys.map Prod.snd from this
          rw [sy]; exact .tail _ (.head _)
        refine Or.inr ⟨i,j,distinct,⟨⟨[],ys,si,?_,?_,outside_of_avoid P tail hold,rfl⟩⟩⟩
        · rw [← yj]; exact tail
        · intro e he; simp at he
    · have out := head_outside P first start hit
      rcases ih rest (List.nodup_cons.mp simple).2 hit with ho | ⟨i,j,di,⟨a⟩⟩
      · left; intro f hf
        rcases List.mem_cons.mp hf with rfl | old
        · exact out
        · exact ho _ old
      · refine Or.inr ⟨i,j,di,⟨⟨(e,w)::a.head,a.tail,⟨first,a.left⟩,a.right,?_,a.rightOutside,?_⟩⟩⟩
        · intro f hf
          rcases List.mem_cons.mp hf with rfl|old
          · exact out
          · exact a.leftOutside _ old
        · exact congrArg (e :: ·) a.list_eq

end Multiflow.DoubleClique.Island.CenterSplit

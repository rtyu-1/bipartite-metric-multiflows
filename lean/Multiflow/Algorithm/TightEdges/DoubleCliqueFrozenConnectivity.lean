import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenComponentIndex
import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenRounding

/-! Decide connectedness of the ordinary physical support before invoking the
connected frozen solver. The uncut component labels are materialized once. -/
namespace Multiflow.DoubleClique.Island.FrozenConnectivity
open CutParity
open private pass label links preserves ordinaryVertices from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenComponentIndex
variable {n m : ℕ} {G : Network n m}

private def keys (G : Network n m) :=
  let t := (pass G (PositiveSweep.ordinaryEdges G)).1
  (ordinaryVertices G).map (label t)

private def uniform {α} [BEq α] : List α → Bool
  | [] => true
  | x::xs => xs.all fun y => y == x

private theorem uniform_iff {α} [BEq α] [LawfulBEq α] (xs : List α) :
    uniform xs=true ↔ ∀ x∈xs,∀ y∈xs,x=y := by
  cases xs with
  | nil => simp [uniform]
  | cons a xs =>
    simp only [uniform,List.all_eq_true,beq_iff_eq]
    constructor
    · intro all x hx y hy
      have atRoot : ∀ z∈a::xs,z=a := by simpa using all
      exact (atRoot x hx).trans (atRoot y hy).symm
    · intro all y hy
      exact all y (List.mem_cons_of_mem a hy) a List.mem_cons_self

def check (G : Network n m) := uniform (keys G)

theorem check_iff (c : Fin G.nE → ℕ) (live : ∀ e,0<c e) :
    check G=true ↔ ∀ u v, Ordinary G u → Ordinary G v → Relation.ReflTransGen (OrdinaryLink G c) u v := by
  let es := PositiveSweep.ordinaryEdges G
  let t := (pass G es).1
  have mem (x : Fin G.nV) : x∈ordinaryVertices G ↔ Ordinary G x := by simp [ordinaryVertices,Ordinary]
  have inKeys (x : Fin G.nV) (ord : Ordinary G x) : label t x∈keys G :=
    List.mem_map.mpr ⟨x,(mem x).mpr ord,rfl⟩
  rw [check, uniform_iff]
  constructor
  · intro h u v ou ov
    let reach := fun w => Relation.ReflTransGen (OrdinaryLink G c) u w
    have edge (e : Fin G.nE) (he : e∈es) : reach (G.edge e).1 = reach (G.edge e).2 := by
      obtain ⟨oa,ob⟩ := (PositiveSweep.mem_ordinaryEdges e).mp he
      apply propext
      exact ⟨fun r => r.tail ⟨e,Or.inl rfl,live e,oa,ob⟩,fun r => r.tail ⟨e,Or.inr rfl,live e,ob,oa⟩⟩
    have same : label t u=label t v := h _ (inKeys u ou) _ (inKeys v ov)
    have connected : reach u=reach v := (preserves reach es edge u).symm.trans
      ((congrArg reach same).trans (preserves reach es edge v))
    exact Eq.mp connected (Relation.ReflTransGen.refl : reach u)
  · intro h a ha b hb
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
    have stable {x y} (path : Relation.ReflTransGen (OrdinaryLink G c) x y) : label t x=label t y := by
      induction path with
      | refl => rfl
      | tail _ adj ih =>
        obtain ⟨e,join,_,ou,ov⟩ := adj
        have ord : IsOrdinaryEdge G e := by
          rcases join with j|j
          · unfold IsOrdinaryEdge; rw [j]; exact ⟨ou,ov⟩
          · unfold IsOrdinaryEdge; rw [j]; exact ⟨ov,ou⟩
        have eq := links es e ((PositiveSweep.mem_ordinaryEdges e).mpr ord)
        apply ih.trans
        rcases join with j|j <;> simp only [j,Prod.fst,Prod.snd] at eq <;> first | exact eq | exact eq.symm
    exact stable (h u v ((mem u).mp hu) ((mem v).mp hv))

end Multiflow.DoubleClique.Island.FrozenConnectivity

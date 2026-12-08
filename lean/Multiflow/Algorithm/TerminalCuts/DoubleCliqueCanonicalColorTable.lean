import Multiflow.Existence.Reassembly.DoubleCliqueCanonicalRounding

/-! Read both canonical color budgets directly from physical incidences.
A vertex uses the color of its terminal arm. Edges between unlike colors
contribute one unit to each bank. -/
namespace Karzanov.DoubleClique.CanonicalCuts.ColorTable
open Island
variable {n m : ℕ} {G : Network n m}

private def rootBlue (G : Network n m) (v : Fin G.nV) : Bool :=
  (List.finRange m).any fun b => decide (v=G.terminal (.inr b))

private theorem rootBlue_iff (G : Network n m) (v : Fin G.nV) :
    rootBlue G v=true ↔ ∃ b,v=G.terminal (.inr b) := by simp [rootBlue]

private def neighborBlue (G : Network n m) (blues : Fin G.nV→Bool) (v : Fin G.nV) : Bool :=
  (List.finRange G.nE).any fun e =>
    let ends := G.edge e
    (decide (v=ends.1) && blues ends.2) || (decide (v=ends.2) && blues ends.1)

private theorem neighbor_iff (G : Network n m) (v : Fin G.nV) :
    neighborBlue G (rootBlue G) v=true ↔ ∃ b e,G.Joins e v (G.terminal (.inr b)) := by
  simp only [neighborBlue,List.any_eq_true,List.mem_finRange,true_and,Bool.or_eq_true,
    Bool.and_eq_true,decide_eq_true_eq,rootBlue_iff]
  constructor
  · rintro ⟨e,⟨u,b,w⟩|⟨u,b,w⟩⟩
    · exact ⟨b,e,Or.inl (Prod.ext u.symm w)⟩
    · exact ⟨b,e,Or.inr (Prod.ext w u.symm)⟩
  · rintro ⟨b,e,eq|eq⟩
    · exact ⟨e,Or.inl ⟨by rw [eq],b,by rw [eq]⟩⟩
    · exact ⟨e,Or.inr ⟨by rw [eq],b,by rw [eq]⟩⟩

def colors (G : Network n m) : Vector Bool G.nV :=
  let blues := Vector.ofFn (rootBlue G)
  Vector.ofFn fun v => blues[v.val] || neighborBlue G (fun w => blues[w.val]) v

private theorem color_iff (v : Fin G.nV) :
    (colors G)[v.val]=true ↔ (∃ b,v=G.terminal (.inr b)) ∨ ∃ b e,G.Joins e v (G.terminal (.inr b)) := by
  simp only [colors,Vector.getElem_ofFn,Bool.or_eq_true,rootBlue_iff]
  exact or_congr_right (neighbor_iff G v)

def slot (a b side : Bool) : ℕ := if a=b then (if a=side then 2 else 0) else 1

def budgets (G : Network n m) : Bool → Fin G.nE → ℕ :=
  let signs := colors G
  let red := Vector.ofFn fun e : Fin G.nE => slot signs[(G.edge e).1.val] signs[(G.edge e).2.val] false
  fun blue e => if blue then 2-red[e.val] else red[e.val]

private theorem color_budget (b : Bool) (e : Fin G.nE) :
    budgets G b e=slot (colors G)[(G.edge e).1.val] (colors G)[(G.edge e).2.val] b := by
  simp only [budgets,Vector.getElem_ofFn]
  cases (colors G)[(G.edge e).1.val] <;> cases (colors G)[(G.edge e).2.val] <;> cases b <;> decide

theorem shared (e : Fin G.nE) : budgets G false e+budgets G true e=2 := by
  rw [color_budget,color_budget]
  cases (colors G)[(G.edge e).1.val] <;> cases (colors G)[(G.edge e).2.val] <;> decide

variable {A B E : Type*} [Fintype A] [Fintype B] [Fintype E] [DecidableEq A] [DecidableEq B]
variable (L : Layout G A B E)

private theorem sameEnds {e : Fin G.nE} {x y u v : Fin G.nV} (a : G.Joins e x y) (b : G.Joins e u v) :
    (x=u ∧ y=v) ∨ (x=v ∧ y=u) := by
  rcases a with h|h <;> rcases b with j|j <;> have eq := h.symm.trans j <;> simp_all

omit [Fintype A] [Fintype B] in
private theorem arm_unique {v : A ⊕ B} {t : Terminal n m} {e : Fin G.nE}
    (j : G.Joins e (L.site v) (G.terminal t)) : L.root v=t := by
  rcases L.edge.surjective e with ⟨i,rfl⟩
  rcases i with w|a|b
  · rcases sameEnds (L.armEdge w) j with ⟨h,r⟩|⟨h,_⟩
    · exact L.site.injective h ▸ G.terminal_injective r
    · exact (L.ordinary w t h).elim
  · rcases sameEnds (L.activeEdge a) j with ⟨_,h⟩|⟨h,_⟩ <;> exact (L.ordinary _ t h).elim
  · rcases sameEnds (L.cycleEdge b) j with ⟨_,h⟩|⟨h,_⟩ <;> exact (L.ordinary _ t h).elim

omit [Fintype A] [Fintype B] in
include L in
private theorem no_direct {s t : Terminal n m} {e : Fin G.nE} (j : G.Joins e (G.terminal s) (G.terminal t)) : False := by
  rcases L.edge.surjective e with ⟨i,rfl⟩
  rcases i with w|a|b
  · rcases sameEnds (L.armEdge w) j with ⟨h,_⟩|⟨h,_⟩ <;> exact L.ordinary _ _ h
  · rcases sameEnds (L.activeEdge a) j with ⟨h,_⟩|⟨h,_⟩ <;> exact L.ordinary _ _ h
  · rcases sameEnds (L.cycleEdge b) j with ⟨h,_⟩|⟨h,_⟩ <;> exact L.ordinary _ _ h

omit [Fintype A] [Fintype B] in
private theorem site_color (v : A ⊕ B) : (colors G)[(L.site v).val]=terminalBlue (L.root v) := by
  cases eq : L.root v with
  | inr b => apply (color_iff _).mpr; exact Or.inr ⟨b,_,eq ▸ L.armEdge v⟩
  | inl a =>
    apply Bool.eq_false_iff.mpr
    rintro h
    rcases (color_iff _).mp h with ⟨b,w⟩|⟨b,e,j⟩
    · exact L.ordinary v _ w
    · have other := arm_unique L j; rw [eq] at other; contradiction

omit [Fintype A] [Fintype B] in
include L in
private theorem root_color (t : Terminal n m) : (colors G)[(G.terminal t).val]=terminalBlue t := by
  cases t with
  | inr b => apply (color_iff _).mpr; exact Or.inl ⟨_,rfl⟩
  | inl a =>
    apply Bool.eq_false_iff.mpr
    intro h
    rcases (color_iff _).mp h with ⟨b,w⟩|⟨b,e,j⟩
    · exact Sum.noConfusion (G.terminal_injective w)
    · exact no_direct L j

/-- No cyclic ordering, matching or port numbering is evaluated to build
the budgets. Any canonical layout certifies the two computed tables. -/
theorem exact_budget (side : Bool) : budgets G side=L.budget side := by
  funext e
  rcases L.edge.surjective e with ⟨i,rfl⟩
  rw [color_budget]
  rcases i with v|a|b
  · rcases L.armEdge v with j|j <;> simp [j,site_color L,root_color L,slot,Layout.budget,Layout.units]
  · rcases L.activeEdge a with j|j <;> simp [j,site_color L,L.same a,slot,Layout.budget,Layout.units]
  · rcases L.cycleEdge b with j|j <;> simp [j,site_color L,L.alternate b,slot,Layout.budget,Layout.units]

end Karzanov.DoubleClique.CanonicalCuts.ColorTable

import Multiflow.Center.Configuration.DoubleCliqueUniqueCenterObstruction

/-! Count true terminal arms of the unit-capacity center obstruction.
Parallel arms retain their physical edge identifiers. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island
open CutParity
open scoped Classical
variable {n m : ℕ}

def TerminalArmEdge (G : Network n m) (e : Fin G.nE) : Prop :=
  ∃ v t, Ordinary G v ∧ G.Joins e v (G.terminal t)

theorem TerminalArmEdge.unique_site {G : Network n m} {e : Fin G.nE} {v w : Fin G.nV}
    {s t : Terminal n m} (ov : Ordinary G v) (ow : Ordinary G w)
    (h : G.Joins e v (G.terminal s)) (k : G.Joins e w (G.terminal t)) : v = w ∧ s = t := by
  rcases h with h | h <;> rcases k with k | k
  · exact ⟨congrArg Prod.fst (h.symm.trans k),G.terminal_injective (congrArg Prod.snd (h.symm.trans k))⟩
  · exact (ov t (congrArg Prod.fst (h.symm.trans k))).elim
  · exact (ow s (congrArg Prod.fst (k.symm.trans h))).elim
  · exact ⟨congrArg Prod.snd (h.symm.trans k),G.terminal_injective (congrArg Prod.fst (h.symm.trans k))⟩

/-- Terminal degrees count each ordinary-to-terminal edge once. The
obstruction has unit capacities and no terminal-to-terminal edge. -/
theorem CenterCase.terminal_count (B : CenterCase n m centerOrigin) :
    terminalCeiling B.G B.c = (Fintype.card {e : Fin B.G.nE // TerminalArmEdge B.G e} : ℝ) := by
  classical
  rw [terminalCeiling,← Nat.cast_sum]
  congr 1
  simp only [degree,B.one]
  rw [Finset.sum_comm,Fintype.card_subtype,Finset.card_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases arm : TerminalArmEdge B.G e
  · obtain ⟨v,s,ov,join⟩ := arm
    have flag : TerminalArmEdge B.G e := ⟨v,s,ov,join⟩
    have off : ∀ t, v ≠ B.G.terminal t := ov
    rcases join with h | h <;> simp [flag,h,off,B.G.terminal_injective.eq_iff]
  · let a := (B.G.edge e).1
    let b := (B.G.edge e).2
    have edge : B.G.edge e = (a,b) := rfl
    have direct (s t : Terminal n m) (ha : a = B.G.terminal s) (hb : b = B.G.terminal t) : False := by
      have h := B.noDirect e s t (Or.inl (edge.trans (by rw [ha,hb])))
      rw [B.one] at h
      contradiction
    have left : Ordinary B.G a := by
      intro s hs
      exact arm ⟨b,s,fun t ht => direct s t hs ht,Or.inr (edge.trans (by rw [hs]))⟩
    have right : Ordinary B.G b := by
      intro t ht
      exact arm ⟨a,t,left,Or.inl (edge.trans (by rw [ht]))⟩
    change (∑ t, ((if a = B.G.terminal t then 1 else 0) +
      (if b = B.G.terminal t then 1 else 0))) = _
    have ha : ∀ t, a ≠ B.G.terminal t := left
    have hb : ∀ t, b ≠ B.G.terminal t := right
    simp [ha,hb,arm]

end Multiflow.DoubleClique.Island

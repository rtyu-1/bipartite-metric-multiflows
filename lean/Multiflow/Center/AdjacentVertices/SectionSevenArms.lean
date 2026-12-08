import Multiflow.Center.AdjacentVertices.DoubleStarPhysicalExclusion

namespace Multiflow.DoubleClique
open Island Island.ExteriorPrice Island.ExteriorPrice.SingleArm

variable {n m : ℕ} {origin : CenterOrigin}

/-- Every profile allowed by Lemma C.5 has a split whose repeated label
is at distance two from the terminal on the single arm. -/
private theorem same_side_port {s : Terminal n m} {t : Fin 3 → Terminal n m}
    (pattern : NaturalArmPattern s t) : ∃ i, dist s (t i) = 2 := by
  cases pattern with
  | aaa c same labels =>
    exact ⟨0, (congrArg (dist s) (labels 0)).trans same⟩
  | aab c b k same _ _ others =>
    have ne : k + 1 ≠ k := (by decide : ∀ j : Fin 3, j + 1 ≠ j) k
    exact ⟨k + 1, (congrArg (dist s) (others (k + 1) ne)).trans same⟩
  | abb c b d k same _ _ _ atK _ _ =>
    exact ⟨k, (congrArg (dist s) atK).trans same⟩

/-- Section 7 excludes a vertex with just one terminal arm. A split
guaranteed by Lemma C.5 would violate the adjacent-star comparison C.6. -/
theorem Island.CenterCase.no_single_arm (B : CenterCase n m origin)
    (hn : 3 ≤ n) (hm : 3 ≤ m) {v : Fin B.G.nV}
    {D : FourFork B.G B.c v} {s : Terminal n m} (S : SingleArm D s) : False := by
  obtain ⟨W⟩ := naturalArmWitnesses_nonempty S hn hm
    (fun H => pinned_minmax H (by omega) (by omega))
  obtain ⟨i, same⟩ := same_side_port W.pattern
  have sameColor (x y : Terminal n m) (h : dist x y = 2) : x.isLeft = y.isLeft := by
    cases x <;> cases y <;> simp_all [dist, Sum.isLeft]
  exact W.opposite_at_internal_edge hn hm i (sameColor _ _ same)

/-- Each ordinary vertex has a fork with its two terminal arms listed first.
The terminals have reward two and the other two arms lead to ordinary vertices. -/
theorem Island.CenterCase.two_terminal_arms (B : CenterCase n m origin)
    (hn : 3 ≤ n) (hm : 3 ≤ m) (v : Fin B.G.nV) (ov : CutParity.Ordinary B.G v) :
    ∃ (D : FourFork B.G B.c v) (s t : Terminal n m),
      D.neighbor (0,false) = B.G.terminal s ∧ D.neighbor (0,true) = B.G.terminal t ∧
      dist s t = 2 ∧ ∀ b : Bool, CutParity.Ordinary B.G (D.neighbor (1,b)) := by
  have dual (H : Network n m) : PinnedDuality H := pinned_minmax H (by omega) (by omega)
  let seed : Terminal n m := .inl ⟨0, by omega⟩
  let paired (w : Fin B.G.nV) : Prop :=
    ∃ (H : FourFork B.G B.c w) (s t : Terminal n m),
      H.neighbor (0,false) = B.G.terminal s ∧ H.neighbor (0,true) = B.G.terminal t ∧
      dist s t = 2 ∧ ∀ b : Bool, CutParity.Ordinary B.G (H.neighbor (1,b))
  have atNeighbor {w : Fin B.G.nV} (E : FourFork B.G B.c w) (i : FourPorts)
      (ordinary : CutParity.Ordinary B.G (E.neighbor i)) : paired (E.neighbor i) := by
    obtain ⟨H, back, _, shape⟩ :=
      E.receiver_cases_at seed (by omega) (by omega) dual i ordinary
    rcases shape with ⟨s, S⟩ | ⟨s, t, hs, ht, far, last⟩
    · exact (B.no_single_arm hn hm S).elim
    · refine ⟨H, s, t, hs, ht, far, ?_⟩
      intro b
      cases b with
      | false => rw [back]; exact E.ordinary
      | true => exact last
  obtain ⟨D⟩ := B.at_vertex dual seed v ov
  obtain ⟨i, oi⟩ := B.ordinary_neighbor D dual
  obtain ⟨E, back, _, _⟩ := D.receiver_cases_at seed (by omega) (by omega) dual i oi
  have hit := atNeighbor E (1,false) (by rw [back]; exact ov)
  exact Eq.mp (congrArg paired back) hit

end Multiflow.DoubleClique

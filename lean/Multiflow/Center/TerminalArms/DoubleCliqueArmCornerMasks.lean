import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorTwoCornerStock
import Multiflow.Center.NeighborLabels.DoubleCliqueABBCorner

/-! The feasible masks among the eight choices of half or zero capacity on
the three ordinary ports of a star, with the original terminal arm intact. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique
open Island Island.ExteriorPrice Island.ExteriorPrice.SingleArm
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v : Fin B.G.nV}
  {D : FourFork B.G B.c v} {s : Terminal n m} {S : SingleArm D s}

/-- AAA permits any two retained ports. AAB requires the two active ones,
and ABB requires all three. Any additional retained port is allowed. -/
theorem NaturalArmWitnesses.half_corner_iff (W : NaturalArmWitnesses S)
    (hn : 3 ≤ n) (hm : 3 ≤ m) (dual : ∀ H : Network n m, PinnedDuality H)
    (keep : Fin 3 → Bool) :
    (∃ F : Stock B.G, Feasible B.G B.c F ∧ SaturatedPairing B.G B.c F ∧
      ∀ i, load F (D.arm (port i)) ≤ if keep i then 1/2 else 0) ↔
    (∃ i j, i ≠ j ∧ keep i = true ∧ keep j = true) ∧
      ∀ i, dist s (W.root i) = 1 → ∀ j, j ≠ i → keep j = true := by
  constructor
  · rintro ⟨F,valid,sat,caps⟩
    obtain ⟨pair,opp,_⟩ := S.half_corner_necessary_ports W keep F valid sat caps
    exact ⟨pair,opp⟩
  rintro ⟨⟨a,b,ab,ka,kb⟩,forced⟩
  have two (c : Terminal n m) (sc : dist s c = 2) (k : Fin 3)
      (names : ∀ h, h ≠ k → W.root h = c) (others : ∀ h, h ≠ k → keep h = true) :
      ∃ F : Stock B.G, Feasible B.G B.c F ∧ SaturatedPairing B.G B.c F ∧
        ∀ h, load F (D.arm (port h)) ≤ if keep h then 1/2 else 0 := by
    obtain ⟨F,valid,sat,caps⟩ := W.same_side_pair_corner_stock hn hm dual c sc k names
    refine ⟨F,valid,sat,fun h => (caps h).trans ?_⟩
    by_cases eq : h = k
    · rw [if_pos eq]; cases keep h <;> norm_num
    · simp [eq,others h eq]
  cases W.pattern with
  | aaa c same label =>
    obtain ⟨k,cover⟩ := (by decide +kernel :
      ∀ a b : Fin 3, a ≠ b → ∃ k, ∀ j, j≠k → j=a ∨ j=b) a b ab
    apply two c same k (fun j _ => label j)
    intro j jk
    rcases cover j jk with rfl|rfl <;> assumption
  | aab c t k same op tk others =>
    exact two c same k others (forced k (tk ▸ op))
  | abb c t u i same st su tu xi xt xu =>
    have all (j : Fin 3) : keep j = true := by
      by_cases eq : j = i+1
      · exact forced (i+2) (xu ▸ su) j (eq ▸ (by decide +kernel : ∀ k : Fin 3, k+1 ≠ k+2) i)
      · exact forced (i+1) (xt ▸ st) j eq
    apply S.half_corner_stock (dual B.G) keep
    intro U z
    have row := ABBCorner.inequality S hn hm dual i c t u same st su tu
      (xi ▸ W.price i) (xt ▸ W.price (i+1)) (xu ▸ W.price (i+2)) U z
    have sum (g : Fin 3 → ℤ) : (∑ j, g j) = g i + g (i+1) + g (i+2) := by
      fin_cases i <;> simp [Fin.sum_univ_three] <;> ring
    simp only [all,ite_true,sum]
    push_cast at row
    linarith only [row]

end Multiflow.DoubleClique

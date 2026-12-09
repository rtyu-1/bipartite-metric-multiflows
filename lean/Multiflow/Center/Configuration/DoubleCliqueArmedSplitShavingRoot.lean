import Multiflow.Center.Configuration.DoubleCliqueArmedSplitShaving

/-! If an early three-port shave meets a midpoint, the whole old star
is maximal at the center. Its four neighbors then carry natural labels.
At a midpoint between two natural sites the star cost is their average,
so the pin can instead be placed at the actual terminal root. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.CenterCase
noncomputable section
open Finset
open scoped Classical
variable {n m : ℕ}

private theorem midpoint_on_naturals (a : Fin n) (b : Fin m) (u : Terminal n m) :
    2 * siteDist (.midpoint a b) (natural u) =
      siteDist (.left a) (natural u) + siteDist (.right b) (natural u) := by
  cases u <;> simp [natural,siteDist,leftPrice,rightPrice,eq_comm] <;> split_ifs <;> decide

private theorem neighbor_of_natural (p : Site n m) (s : Terminal n m)
    (near : siteDist p (natural s) ≤ 1) :
    p = natural s ∨ (siteDist p (natural s) = 1 ∧ ∃ t : Terminal n m, ∀ u : Terminal n m,
      2 * siteDist p (natural u) = siteDist (natural s) (natural u) + siteDist (natural t) (natural u)) := by
  cases p with
  | center => cases s <;> simp [siteDist,natural] at near
  | left a =>
    left
    cases s <;> simp_all [siteDist,natural,leftPrice] <;> split_ifs at near <;> simp_all
  | right b =>
    left
    cases s <;> simp_all [siteDist,natural,rightPrice] <;> split_ifs at near <;> simp_all
  | midpoint a b =>
    right
    cases s with
    | inl i =>
      have eq : i = a := by by_contra diff; simp [natural,siteDist,leftPrice,diff] at near
      subst i
      exact ⟨by simp [natural,siteDist,leftPrice],.inr b,midpoint_on_naturals a b⟩
    | inr j =>
      have eq : j = b := by by_contra diff; simp [natural,siteDist,rightPrice,diff] at near
      subst j
      exact ⟨by simp [natural,siteDist,rightPrice],.inl a,fun u => (midpoint_on_naturals a b u).trans (Nat.add_comm ..)⟩

variable (B : CenterCase n m centerOrigin) {v : Fin B.G.nV} (D : FourFork B.G B.c v)

/-- Either early slope has a witness whose internal vertex is the actual
own root. A midpoint can occur only at total doubled price eight, and
in this case the rooted representative has selected doubled price eight. -/
theorem root_early_shave_witness (i : Fin 2 × Bool) (s : Terminal n m)
    (own : D.neighbor i = B.G.terminal s) (f : Pinned B.G)
    (price : pinnedCost B.c f = terminalCeiling B.G B.c + 1)
    (slopes : 2 * D.selectedScore (univ.erase i) f = 7 ∨ 2 * D.selectedScore (univ.erase i) f = 8)
    (near : siteDist (f.val v) (natural s) ≤ 1)
    (best : ∀ z, D.starScore f ≤ D.starScore (D.atSite f z)) :
    ∃ g : Pinned B.G, g.val v = natural s ∧ pinnedCost B.c g = terminalCeiling B.G B.c + 1 ∧
      (2 * D.selectedScore (univ.erase i) g = 7 ∨ 2 * D.selectedScore (univ.erase i) g = 8) ∧
      D.selectedScore (univ.erase i) f ≤ D.selectedScore (univ.erase i) g := by
  rcases neighbor_of_natural _ _ near with atRoot|⟨one,t,average⟩
  · exact ⟨f,atRoot,price,slopes,le_rfl⟩
  have parts (g : Pinned B.G) : D.selectedScore (univ.erase i) g + lengthOf g.val (D.arm i) = D.starScore g :=
    sum_erase_add _ _ (mem_univ i)
  have ownPrice := parts f
  rw [D.length_arm,own,f.property,one] at ownPrice
  have bound := (best .center).trans (D.center_star_le f)
  have four : D.starScore f = 4 := by rcases slopes with h|h <;> norm_num at ownPrice <;> linarith only [h,ownPrice,bound]
  have centerFour : D.starScore (D.atSite f .center) = 4 := (D.center_star_le f).antisymm (four ▸ best .center)
  let g := D.atSite f (natural s)
  let h := D.atSite f (natural t)
  have avg : 2 * D.starScore f = D.starScore g + D.starScore h := by
    unfold FourFork.starScore
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    obtain ⟨u,hu⟩ := D.recover_naturals f centerFour j
    change 2 * lengthOf f.val (D.arm j) = lengthOf (D.atSite f (natural s)).val (D.arm j) +
      lengthOf (D.atSite f (natural t)).val (D.arm j)
    rw [D.length_arm,D.atSite_arm,D.atSite_arm,hu]
    have same : (2:ℝ) * siteDist (f.val v) (natural u) =
      siteDist (natural s) (natural u) + siteDist (natural t) (natural u) := by exact_mod_cast average u
    linarith only [same]
  have same : D.starScore f = D.starScore g := by
    have lo : D.starScore f ≤ D.starScore g := best (natural s)
    have hi : D.starScore f ≤ D.starScore h := best (natural t)
    linarith
  have rooted : g.val v = natural s := D.atSite_here .. 
  have op := parts g
  rw [D.length_arm,rooted,own,g.property,natural_self] at op
  norm_num at op
  refine ⟨g,rooted,?_,Or.inr ?_,?_⟩
  · change pinnedCost B.c (D.atSite f (natural s)) = _
    rw [D.oldPrice_eq,D.exterior_unchanged]
    linarith only [D.oldPrice_eq f,price,same]
  · linarith only [op,same,four]
  · rcases slopes with w|w <;> linarith only [op,same,four,w]

end
end Multiflow.DoubleClique.Island.CenterCase

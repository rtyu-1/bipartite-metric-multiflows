import Multiflow.Model.TerminalMetrics.DoubleCliqueStarPrices
import Multiflow.Existence.Reductions.DoubleCliqueNaturalReductionParallel

/-! Terminal arms of a four-valent unique-center obstruction. Two or
more arms at the same site have pairwise distinct roots of one color.
The center perturbation uses the two remaining physical arms without
any assumption on the types of their other endpoints. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island
noncomputable section
open scoped Classical
open private incident neighbor_unique from Multiflow.Existence.Reductions.DoubleCliqueNaturalReductionParallel
variable {n m : ℕ} (B : CenterCase n m centerOrigin)

private theorem unique_star (D : FourFork B.G B.c v) (p : Site n m) (different : p ≠ .center) :
    (∑ i, siteDist .center ((SaturatedCenter.pin B.G).val (D.neighbor i))) <
      ∑ i, siteDist p ((SaturatedCenter.pin B.G).val (D.neighbor i)) := by
  let f := SaturatedCenter.pin B.G
  have hz := SaturatedCenter.pin_ordinary (G := B.G) D.ordinary
  change f.val v = .center at hz
  have diff : D.atSite f p ≠ f := by
    intro eq
    apply different
    exact (D.atSite_here f p).symm.trans ((congrArg (fun a : Pinned B.G => a.val v) eq).trans hz)
  have gap := B.price_gap _ diff
  obtain ⟨F,valid,sat⟩ := B.saturated
  have top : pinnedCost B.c f = terminalCeiling B.G B.c := (SaturatedCenter.pin_minimum F valid sat).2
  rw [← top,D.oldPrice_eq,D.oldPrice_eq,D.exterior_unchanged] at gap
  have h : D.starScore f < D.starScore (D.atSite f p) := by linarith
  simp only [FourFork.starScore,D.atSite_arm,D.length_arm,hz,← Finset.sum_div] at h
  change (∑ i, siteDist .center (f.val (D.neighbor i))) < ∑ i, siteDist p (f.val (D.neighbor i))
  exact_mod_cast (show (∑ i, (siteDist .center (f.val (D.neighbor i)) : ℝ)) <
    ∑ i, (siteDist p (f.val (D.neighbor i)) : ℝ) by linarith)

theorem CenterCase.terminal_arm_pair (D : FourFork B.G B.c v)
    {s t : Terminal n m} (a : D.neighbor (0,false) = B.G.terminal s)
    (b : D.neighbor (0,true) = B.G.terminal t) : dist s t = 2 := by
  by_contra bad
  have common : ∃ p : Site n m, p ≠ .center ∧
      siteDist p (natural s) + siteDist p .center = 2 ∧
      siteDist p (natural t) + siteDist p .center = 2 := by
    cases s with
    | inl i =>
      cases t with
      | inl j =>
        by_cases eq : i = j
        · subst j
          exact ⟨.left i,by simp,by simp [natural,siteDist,leftPrice],by simp [natural,siteDist,leftPrice]⟩
        · simp [dist,eq] at bad
      | inr j => exact ⟨.midpoint i j,by simp,by simp [natural,siteDist,leftPrice],by simp [natural,siteDist,rightPrice]⟩
    | inr j =>
      cases t with
      | inr k =>
        by_cases eq : j = k
        · subst k
          exact ⟨.right j,by simp,by simp [natural,siteDist,rightPrice],by simp [natural,siteDist,rightPrice]⟩
        · simp [dist,eq] at bad
      | inl i => exact ⟨.midpoint i j,by simp,by simp [natural,siteDist,rightPrice],by simp [natural,siteDist,leftPrice]⟩
  obtain ⟨p,np,h₁,h₂⟩ := common
  let f := SaturatedCenter.pin B.G
  have h := unique_star B D p np
  have cent (u : Terminal n m) : siteDist .center (natural u) = 2 := by cases u <;> rfl
  simp only [Fintype.sum_prod_type,Fin.sum_univ_two,Fintype.sum_bool,a,b,
    (SaturatedCenter.pin B.G).property,cent] at h
  have u := siteDist_triangle p .center (f.val (D.neighbor (1,true)))
  have w := siteDist_triangle p .center (f.val (D.neighbor (1,false)))
  dsimp only [f] at u w
  omega

/-- The conclusion concerns the root labels of actual distinct physical
edge records. Their other two incident records may have any endpoints. -/
theorem CenterCase.distinct_same_color_arms (dual : ∀ H : Network n m, PinnedDuality H)
    {v : Fin B.G.nV} (ordinary : CutParity.Ordinary B.G v)
    (e f : Fin B.G.nE) (different : e ≠ f) (s t : Terminal n m)
    (a : B.G.Joins e v (B.G.terminal s)) (b : B.G.Joins f v (B.G.terminal t)) : dist s t = 2 := by
  obtain ⟨D,x,y⟩ := fourFork_starting_at B.normal ordinary
    (B.loopScan (by decide) dual s v ordinary)
    e f different (by rw [B.one]; decide) (by rw [B.one]; decide) (incident a) (incident b)
  apply B.terminal_arm_pair D
  · exact neighbor_unique (D.joined _) (x ▸ a)
  · exact neighbor_unique (D.joined _) (y ▸ b)

end
end Multiflow.DoubleClique.Island

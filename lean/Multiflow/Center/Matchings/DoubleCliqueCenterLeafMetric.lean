import Multiflow.Existence.InternalEdges.DoubleCliqueCutRoutes

/-! Three equidistant natural gates beyond a bridge give an admissible
mean edge length even after its bridge length is set to zero. -/
namespace Multiflow.DoubleClique.Island.LeafMetric
noncomputable section
open scoped Classical
open private twice_prices from Multiflow.Existence.InternalEdges.DoubleCliqueCutRoutes
variable {n m : ℕ} {G : Network n m}

def skip (e : Fin G.nE) (f : Pinned G) (j : Fin G.nE) : ℝ :=
  if j=e then 0 else lengthOf f.val j

def mean (e : Fin G.nE) (f g h : Pinned G) (j : Fin G.nE) : ℝ :=
  (skip e f j + skip e g j + skip e h j)/3

private theorem walk_bound (f : Pinned G) (s : PhysicalSteps G) {a b} (w : G.WalksTo a s b) :
    (siteDist (f.val a) (f.val b) : ℝ) ≤ 2*(s.map (fun z => lengthOf f.val z.1)).sum := by
  rw [← twice_prices]
  exact_mod_cast distance_le_siteCost f.val s w

theorem arm_price {e : Fin G.nE} {a b} (join : G.Joins e a b) (f : Pinned G) :
    lengthOf f.val e = (siteDist (f.val a) (f.val b) : ℝ)/2 := by
  rcases join with j|j
  · simp [lengthOf,j]
  · simp [lengthOf,j,siteDist_symm (f.val b) (f.val a)]

private theorem to_center (r : Terminal n m) : siteDist (natural r) .center = 2 := by
  cases r <;> rfl

private theorem from_center (r : Terminal n m) : siteDist .center (natural r) = 2 :=
  (siteDist_symm _ _).trans (to_center r)

private theorem skip_account (e : Fin G.nE) (f : Pinned G) (p : Route G) :
    pathLength (skip e f) p + (if p.uses e then lengthOf f.val e else 0) =
      pathLength (lengthOf f.val) p := by
  have one : (if p.uses e then lengthOf f.val e else 0) =
      ∑ j : Fin G.nE, if j=e then (if p.uses e then lengthOf f.val e else 0) else 0 := by simp
  unfold pathLength
  rw [one,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hit : j=e
  · subst j
    cases uses : p.uses e <;> simp [skip,uses]
  · simp [skip,hit]

/-- The terminal chosen here depends only on the two ends of the
physical bridge in this traversal, so all three pins charge the same end. -/
private theorem across {e : Fin G.nE} {v w} (join : G.Joins e v w)
    (p : Route G) (hit : p.uses e = true) :
    ∃ r : Terminal n m, ∀ (z : Terminal n m) (f : Pinned G),
      f.val v = .center → f.val w = natural z →
        1 + (siteDist (natural z) (natural r) : ℝ)/2 ≤ pathLength (skip e f) p := by
  obtain ⟨a,b,i,j,eq,left,crossing,right⟩ := factor_used_edge p.steps p.walksTo
    (e := e) (List.contains_iff_mem.mp hit)
  have oriented : (i=v ∧ j=w) ∨ (i=w ∧ j=v) := by
    rcases join with edge|edge <;> rcases crossing with h|h <;> rw [edge] at h <;>
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj h <;> aesop
  have bound (f : Pinned G) :
      (siteDist (natural p.src) (f.val i) : ℝ) + siteDist (f.val j) (natural p.dst) ≤
        2*pathLength (skip e f) p := by
    have la := walk_bound f a left
    have lb := walk_bound f b right
    rw [f.property] at la lb
    have whole := skip_account e f p
    rw [if_pos hit,pathLength_eq_steps (lengthOf f.val),eq] at whole
    simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons] at whole
    linarith
  rcases oriented with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨p.dst,fun z f hc hz => ?_⟩
    have H := bound f
    rw [hc,hz,to_center] at H
    push_cast at H
    linarith
  · refine ⟨p.src,fun z f hc hz => ?_⟩
    have H := bound f
    rw [hc,hz,from_center,siteDist_symm (natural p.src)] at H
    push_cast at H
    linarith

private theorem mean_route (e : Fin G.nE) (f g h : Pinned G) (p : Route G) :
    3*pathLength (mean e f g h) p =
      pathLength (skip e f) p + pathLength (skip e g) p + pathLength (skip e h) p := by
  simp only [pathLength,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  cases hit : p.uses j <;> simp [hit,mean] <;> ring

private theorem trio {s t u : Terminal n m}
    (st : dist s t=2) (su : dist s u=2) (tu : dist t u=2) (r : Terminal n m) :
    6 ≤ siteDist (natural s) (natural r) + siteDist (natural t) (natural r) +
      siteDist (natural u) (natural r) := by
  have pair (a b : Terminal n m) (d : dist a b=2) :=
    siteDist_triangle (natural a) (natural r) (natural b)
  have x := pair s t st
  have y := pair s u su
  have z := pair t u tu
  rw [natural_distance,st,siteDist_symm (natural r)] at x
  rw [natural_distance,su,siteDist_symm (natural r)] at y
  rw [natural_distance,tu,siteDist_symm (natural r)] at z
  omega

theorem admissible {e : Fin G.nE} {v w} (join : G.Joins e v w)
    {s t u : Terminal n m} (st : dist s t=2) (su : dist s u=2) (tu : dist t u=2)
    (f g h : Pinned G) (fc : f.val v=.center) (gc : g.val v=.center) (hc : h.val v=.center)
    (fs : f.val w=natural s) (gt : g.val w=natural t) (hu : h.val w=natural u) :
    Admissible G (mean e f g h) := by
  have pos (p : Pinned G) (j) : 0 ≤ skip e p j := by
    unfold skip
    split
    · rfl
    · exact (pinned_admissible p.val p.property).1 j
  refine ⟨fun j => div_nonneg (add_nonneg (add_nonneg (pos f j) (pos g j)) (pos h j)) (by norm_num),?_⟩
  intro p
  have tally := mean_route e f g h p
  cases hit : p.uses e with
  | false =>
    have one (z : Pinned G) : (dist p.src p.dst : ℝ) ≤ pathLength (skip e z) p := by
      have free := skip_account e z p
      simp only [hit,Bool.false_eq_true,if_false,add_zero] at free
      rw [free]
      exact (pinned_admissible z.val z.property).2 p
    linarith [one f,one g,one h]
  | true =>
    obtain ⟨r,bound⟩ := across join p hit
    have span : (6 : ℝ) ≤ siteDist (natural s) (natural r) +
        (siteDist (natural t) (natural r) : ℝ) + siteDist (natural u) (natural r) := by
      exact_mod_cast trio st su tu r
    have upper : (dist p.src p.dst : ℝ) ≤ 2 := by
      have z : dist p.src p.dst ≤ 2 := by
        rcases p.src with a|a <;> rcases p.dst with b|b <;> simp [dist] <;> split <;> decide
      exact_mod_cast z
    linarith [bound s f fc fs,bound t g gc gt,bound u h hc hu]

theorem skip_cost (c : Fin G.nE → ℕ) (e : Fin G.nE) (f : Pinned G) :
    dualCost G c (skip e f) = pinnedCost (fun j => if j=e then 0 else c j) f := by
  apply Finset.sum_congr rfl
  intro j _
  by_cases hit : j=e <;> simp [skip,hit]

theorem mean_cost (c : Fin G.nE → ℕ) (e : Fin G.nE) (f g h : Pinned G) :
    3*dualCost G c (mean e f g h) =
      dualCost G c (skip e f) + dualCost G c (skip e g) + dualCost G c (skip e h) := by
  simp only [dualCost,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold mean
  ring

end
end Multiflow.DoubleClique.Island.LeafMetric

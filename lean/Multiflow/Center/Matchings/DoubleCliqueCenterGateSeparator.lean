import Multiflow.Center.Configuration.DoubleCliqueCenterDualUnique
import Multiflow.Center.Matchings.DoubleCliqueCenterLeafShore

/-! Two equal-price pins at the reduced capacity of a physical edge
identify a separator and constrain every terminal on its opposite shore.
The edge need not be known to be a bridge in advance. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.LeafMetric
noncomputable section
open scoped Classical
open private across skip_account from Multiflow.Center.Matchings.DoubleCliqueCenterLeafMetric
variable {n m : ℕ} {G : Network n m}

def pairMean (e : Fin G.nE) (f g : Pinned G) (j : Fin G.nE) : ℝ := (skip e f j + skip e g j)/2

private theorem mean_pair_route (e : Fin G.nE) (f g : Pinned G) (p : Route G) :
    2 * pathLength (pairMean e f g) p = pathLength (skip e f) p + pathLength (skip e g) p := by
  simp only [pathLength,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  cases hit : p.uses j <;> simp [hit,pairMean] <;> ring

theorem two_pins_admissible {e : Fin G.nE} {v w} (join : G.Joins e v w)
    {s t : Terminal n m} (apart : dist s t=2) (f g : Pinned G)
    (fc : f.val v=.center) (gc : g.val v=.center) (fs : f.val w=natural s) (gt : g.val w=natural t) :
    Admissible G (pairMean e f g) := by
  refine ⟨fun j => ?_,?_⟩
  · by_cases eq : j=e
    · simp [pairMean,skip,eq]
    · exact div_nonneg (add_nonneg (by simpa [skip,eq] using (pinned_admissible f.val f.property).1 j)
          (by simpa [skip,eq] using (pinned_admissible g.val g.property).1 j)) (by norm_num)
  intro p
  have account := mean_pair_route e f g p
  cases hit : p.uses e with
  | false =>
    have old (a : Pinned G) : (dist p.src p.dst : ℝ) ≤ pathLength (skip e a) p := by
      have eq := skip_account e a p
      simp only [hit,Bool.false_eq_true,if_false,add_zero] at eq
      rw [eq]
      exact (pinned_admissible a.val a.property).2 p
    linarith [old f,old g]
  | true =>
    obtain ⟨r,bound⟩ := across join p hit
    have triangle := siteDist_triangle (natural s) (natural r) (natural t)
    rw [natural_distance,apart,siteDist_symm (natural r)] at triangle
    have far : (4 : ℝ) ≤ siteDist (natural s) (natural r) + (siteDist (natural t) (natural r) : ℝ) := by
      exact_mod_cast triangle
    have small : (dist p.src p.dst : ℝ) ≤ 2 := by
      have hi : dist p.src p.dst ≤ 2 := by
        rcases p.src with a|a <;> rcases p.dst with b|b <;> simp [dist] <;> split <;> decide
      exact_mod_cast hi
    linarith [bound s f fc fs,bound t g gc gt]

theorem pair_cost (c : Fin G.nE → ℕ) (e : Fin G.nE) (f g : Pinned G) :
    2 * dualCost G c (pairMean e f g) = dualCost G c (skip e f) + dualCost G c (skip e g) := by
  simp only [dualCost,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold pairMean
  ring

end
end Multiflow.DoubleClique.Island.LeafMetric

namespace Multiflow.DoubleClique.Island
noncomputable section
open scoped Classical
open LeafMetric
open private along from Multiflow.Center.Matchings.DoubleCliqueCenterLeafShore
variable {n m : ℕ}

/-- The Boolean shore cut crosses exactly the designated ordinary edge.
Every terminal arm reached from its natural-labelled end along other
ordinary edges has its root on the metric interval between the two pins. -/
theorem CenterCase.two_gate_separator (B : CenterCase n m centerOrigin)
    (dual : PinnedDuality B.G) (e : Fin B.G.nE) (v w : Fin B.G.nV) (join : B.G.Joins e v w)
    (s t : Terminal n m) (apart : dist s t=2) (f g : Pinned B.G)
    (fc : f.val v=.center) (gc : g.val v=.center) (fs : f.val w=natural s) (gt : g.val w=natural t)
    (ftight : pinnedCost (fun j => if j=e then 0 else B.c j) f = terminalCeiling B.G B.c)
    (gtight : pinnedCost (fun j => if j=e then 0 else B.c j) g = terminalCeiling B.G B.c) :
    (∃ side : Fin B.G.nV → Bool, side v ≠ side w ∧
      ∀ j, j ≠ e → IsOrdinaryEdge B.G j → side (B.G.edge j).1 = side (B.G.edge j).2) ∧
    ∀ (x : Fin B.G.nV) (xs : PhysicalSteps B.G), B.G.WalksTo w xs x →
      (∀ j ∈ xs.map Prod.fst, j ≠ e ∧ IsOrdinaryEdge B.G j) → CutParity.Ordinary B.G x →
      ∀ (j : Fin B.G.nE) (r : Terminal n m), j ≠ e → B.G.Joins j x (B.G.terminal r) →
        dist s r + dist t r = 2 := by
  classical
  have price := pair_cost B.c e f g
  rw [skip_cost,skip_cost,ftight,gtight] at price
  have unique := B.dual_unique dual _ (two_pins_admissible join apart f g fc gc fs gt) (by linarith)
  have flat (j) (ne : j ≠ e) (oj : IsOrdinaryEdge B.G j) :
      f.val (B.G.edge j).1 = f.val (B.G.edge j).2 ∧ g.val (B.G.edge j).1 = g.val (B.G.edge j).2 := by
    have H := congrFun unique j
    change (skip e f j + skip e g j)/2 = _ at H
    simp only [skip,if_neg ne] at H
    have zero : lengthOf (SaturatedCenter.pin B.G).val j = 0 := by
      simp [lengthOf,SaturatedCenter.pin_ordinary oj.1,SaturatedCenter.pin_ordinary oj.2,siteDist]
    rw [zero] at H
    have label (p : Pinned B.G) (len : lengthOf p.val j=0) : p.val (B.G.edge j).1 = p.val (B.G.edge j).2 := by
      apply (siteDist_eq_zero _ _).mp
      unfold lengthOf at len
      exact_mod_cast (show (siteDist (p.val (B.G.edge j).1) (p.val (B.G.edge j).2) : ℝ)=0 by linarith)
    have pn := (pinned_admissible f.val f.property).1 j
    have qn := (pinned_admissible g.val g.property).1 j
    exact ⟨label f (by linarith),label g (by linarith)⟩
  constructor
  · let side (x : Fin B.G.nV) := decide (f.val x=.center)
    have noncenter : natural s ≠ (Site.center : Site n m) := by cases s <;> simp [natural]
    exact ⟨side,by simp [side,fc,fs,noncenter],fun j ne oj => by simp [side,(flat j ne oj).1]⟩
  intro x xs walk clean xo j r ne arm
  have fx := along (f := f.val) xs walk (fun k hk => (flat k (clean k hk).1 (clean k hk).2).1)
  have gx := along (f := g.val) xs walk (fun k hk => (flat k (clean k hk).1 (clean k hk).2).2)
  have H := congrFun unique j
  change (skip e f j + skip e g j)/2 = _ at H
  simp only [skip,if_neg ne,arm_price arm,← fx,← gx,fs,gt,f.property,g.property,
    SaturatedCenter.pin_ordinary xo,(SaturatedCenter.pin B.G).property,natural_distance] at H
  have cr : siteDist .center (natural r)=2 := by cases r <;> rfl
  rw [cr] at H
  push_cast at H
  exact_mod_cast (show (dist s r : ℝ) + dist t r=2 by linarith)

end
end Multiflow.DoubleClique.Island

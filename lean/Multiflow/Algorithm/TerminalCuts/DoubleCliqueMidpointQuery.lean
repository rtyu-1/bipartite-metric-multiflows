import Multiflow.Optimization.Pricing.DoubleCliqueEdgePriceQuery
import Multiflow.Center.Configuration.DoubleCliqueSaturatedCenterUnique
import Multiflow.Algorithm.TerminalCuts.DoubleCliqueMidpointSquare
import Mathlib.Data.List.MinMax

/-! Test for an optimal constant midpoint by looking only at terminal
degrees and a previously computed optimum. This is the four-terminal
pooling test in the normalized component solver. -/
namespace Multiflow.DoubleClique.Island.MidpointQuery
open EdgePriceQuery NoSleeves
open private squareTag square_metric square_separates from Multiflow.Algorithm.TerminalCuts.DoubleCliqueMidpointSquare
variable {n m : ℕ} {G : Network n m}

def red (G : Network n m) (c : Fin G.nE → ℕ) (a : Fin n) : ℕ :=
  degree G c (G.terminal (.inl a))

def blue (G : Network n m) (c : Fin G.nE → ℕ) (b : Fin m) : ℕ :=
  degree G c (G.terminal (.inr b))

def arms (G : Network n m) (c : Fin G.nE → ℕ) : ℕ :=
  (∑ i, red G c i) + ∑ j, blue G c j

/-- Ties are resolved by the ordering of terminals in the scan. -/
def heaviest {k : ℕ} (degree : Fin k → ℕ) (first : Fin k) : Fin k :=
  ((List.finRange k).argmax degree).getD first

theorem le_heaviest {k : ℕ} (d : Fin k → ℕ) (first i : Fin k) :
    d i ≤ d (heaviest d first) := by
  unfold heaviest
  cases h : (List.finRange k).argmax d with
  | none =>
    have empty := List.argmax_eq_none.mp h
    have mem := List.mem_finRange i
    rw [empty] at mem
    contradiction
  | some j =>
    exact List.le_of_mem_argmax (List.mem_finRange i) (by simp [h] : j ∈ _)

noncomputable def label (G : Network n m) (a : Fin n) (b : Fin m) : Pinned G := by
  classical
  refine ⟨fun v => if CutParity.Ordinary G v then .midpoint a b else (SaturatedCenter.pin G).val v, ?_⟩
  intro t
  have hn : ¬ CutParity.Ordinary G (G.terminal t) := fun h => h t rfl
  simp [hn, (SaturatedCenter.pin G).property]

theorem label_ordinary (a : Fin n) (b : Fin m) (v : Fin G.nV) (h : CutParity.Ordinary G v) :
    (label G a b).val v = .midpoint a b := by simp [label, h]

/-- Twice the dual cost plus twice the owner's two terminal degrees
equals three times the number of arms (counted with capacity). -/
theorem bill_add_owners (c : Fin G.nE → ℕ) (nd : NoDirect c) (a : Fin n) (b : Fin m) :
    bill c (label G a b) + 2 * (red G c a + blue G c b) = 3 * arms G c := by
  have gap := SaturatedCenter.constant_cost_gap nd (label G a b) (.midpoint a b) (label_ordinary a b)
  have ceil : terminalCeiling G c = (arms G c : ℝ) := by
    simp [terminalCeiling, arms, red, blue, Fintype.sum_sum_type]
  dsimp only [dominance] at gap
  rw [ceil] at gap
  have sumcast : (arms G c : ℝ) =
      (∑ i, (degree G c (G.terminal (.inl i)) : ℝ)) + ∑ j, (degree G c (G.terminal (.inr j)) : ℝ) := by
    simp [arms, red, blue]
  have eq : (bill c (label G a b) : ℝ) + 2 * ((red G c a : ℝ) + (blue G c b : ℝ)) =
      3 * (arms G c : ℝ) := by
    rw [bill_cast]
    dsimp only [red, blue]
    linarith
  exact_mod_cast eq

def accepts (G : Network n m) (c : Fin G.nE → ℕ) (a₀ : Fin n) (b₀ : Fin m) (base : ℕ) : Bool :=
  let a := heaviest (red G c) a₀
  let b := heaviest (blue G c) b₀
  base + 2 * (red G c a + blue G c b) == 3 * arms G c

private theorem bill_heaviest (c : Fin G.nE → ℕ) (nd : NoDirect c) (a₀ : Fin n) (b₀ : Fin m)
    (i : Fin n) (j : Fin m) :
    bill c (label G (heaviest (red G c) a₀) (heaviest (blue G c) b₀)) ≤
      bill c (label G i j) := by
  have h₁ := le_heaviest (red G c) a₀ i
  have h₂ := le_heaviest (blue G c) b₀ j
  have := bill_add_owners c nd i j
  have := bill_add_owners c nd (heaviest (red G c) a₀) (heaviest (blue G c) b₀)
  omega

/-- The actual two owners selected by the executable test give a minimizing
labeling whenever the equality is accepted. -/
theorem selected_minimizer (W : (Fin G.nE → ℕ) → ℕ) (hW : ExactValue G W) (c : Fin G.nE → ℕ)
    (nd : NoDirect c) (a₀ : Fin n) (b₀ : Fin m) (hit : accepts G c a₀ b₀ (W c) = true) :
    label G (heaviest (red G c) a₀) (heaviest (blue G c) b₀) ∈ minimizers G c := by
  obtain ⟨best, hbest, val⟩ := hW c
  apply (minimum_iff c _).mpr
  intro f
  have least := (minimum_iff c best).mp hbest f
  have formula := bill_add_owners c nd (heaviest (red G c) a₀) (heaviest (blue G c) b₀)
  simp only [accepts, beq_iff_eq] at hit
  omega

/-- The predicate tests for any optimal constant midpoint, even if the
maximal degree is tied in either color. -/
theorem accepts_iff (W : (Fin G.nE → ℕ) → ℕ) (hW : ExactValue G W) (c : Fin G.nE → ℕ)
    (nd : NoDirect c) (a₀ : Fin n) (b₀ : Fin m) :
    accepts G c a₀ b₀ (W c) = true ↔ ∃ a b, label G a b ∈ minimizers G c := by
  obtain ⟨best, hbest, val⟩ := hW c
  let a := heaviest (red G c) a₀
  let b := heaviest (blue G c) b₀
  have least := (minimum_iff c best).mp hbest
  have cost := bill_add_owners c nd a b
  change (_ == _) = true ↔ _
  rw [beq_iff_eq]
  change W c + 2*(red G c a + blue G c b) = 3*arms G c ↔ _
  constructor
  · intro accept
    refine ⟨a,b,(minimum_iff c _).mpr (fun f => ?_)⟩
    have h := least f
    omega
  · rintro ⟨i,j,h⟩
    have ah := bill_heaviest c nd a₀ b₀ i j
    change bill c (label G a b) ≤ _ at ah
    have lh := (minimum_iff c _).mp h best
    have rh := least (label G a b)
    omega

/-- The four terminal banks for the selected midpoint. -/
def bankTag (G : Network n m) (c : Fin G.nE → ℕ) (a₀ : Fin n) (b₀ : Fin m) :
    Terminal n m → Terminal 2 2 :=
  squareTag (heaviest (red G c) a₀) (heaviest (blue G c) b₀)

/-- Every optimum returned on this particular pooled square lifts to an
original optimum with exactly the same edge loads, value and grid. -/
theorem lift_pooled_optimum (W : (Fin G.nE → ℕ) → ℕ) (hW : ExactValue G W)
    (c : Fin G.nE → ℕ) (nd : NoDirect c) (a₀ : Fin n) (b₀ : Fin m)
    (hit : accepts G c a₀ b₀ (W c) = true) (dual : PinnedDuality G)
    (H : Stock (Pooling.network G (bankTag G c a₀ b₀)))
    (hH : Optimal (Pooling.network G (bankTag G c a₀ b₀)) c H) :
    ∃ F : Stock G, Optimal G c F ∧ value F = value H ∧ (∀ e, load F e = load H e) ∧
      ∀ k, OnGrid k H → OnGrid k F := by
  let a := heaviest (red G c) a₀
  let b := heaviest (blue G c) b₀
  let tag := bankTag G c a₀ b₀
  have metric : ∀ s t, tag s ≠ tag t → dist (tag s) (tag t) = dist s t := square_metric a b
  have best := selected_minimizer W hW c nd a₀ b₀ hit
  obtain ⟨_,_,F,opt,_⟩ := all_minimizers_price c dual
  have tight := tight_at_minimizer c dual opt best
  have sep (x) (mem : x ∈ F) (pos : 0 < x.2) : tag x.1.src ≠ tag x.1.dst :=
    square_separates a b _ _ x.1.distinct
      (positive_midpoint_interval c nd _ a b (label_ordinary a b) opt.1 tight mem pos)
  obtain ⟨P, hn, bud, score⟩ := Pooling.project_stock tag F opt.1.1
    (fun x hx hp => ⟨sep x hx hp, metric _ _ (sep x hx hp)⟩)
  obtain ⟨L, ok⟩ := Pooling.lift_stock tag metric H
  obtain ⟨nn, edge, val, grid⟩ := ok hH.1.1
  refine ⟨L, ⟨⟨nn, fun e => (edge e).le.trans (hH.1.2 e)⟩, ?_⟩, val, edge, grid⟩
  intro J hj
  have bound := hH.2 P ⟨hn, fun e => (bud e).trans (opt.1.2 e)⟩
  exact (opt.2 J hj).trans (score ▸ val ▸ bound)

/-- On an inner-Eulerian normalized component, an accepted midpoint feeds
the existing four-bank square reduction and gives an integral original optimum. -/
theorem grid_of_accepts (W : (Fin G.nE → ℕ) → ℕ) (hW : ExactValue G W)
    (c : Fin G.nE → ℕ) (nd : NoDirect c) (a₀ : Fin n) (b₀ : Fin m)
    (hit : accepts G c a₀ b₀ (W c) = true) (even : InnerEuler G c)
    (dual : PinnedDuality G) (square : EulerBound 2 2 1) : GridOpt G c 1 := by
  obtain ⟨a, b, hm⟩ := (accepts_iff W hW c nd a₀ b₀).mp hit
  exact midpoint_square square c even dual nd _ hm a b (label_ordinary a b)

end Multiflow.DoubleClique.Island.MidpointQuery

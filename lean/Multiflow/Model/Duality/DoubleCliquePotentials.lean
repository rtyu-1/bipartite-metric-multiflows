import Multiflow.Existence.InternalEdges.DoubleCliqueIslandRows
import Multiflow.Optimization.Pricing.DoubleCliqueZeroPrice

/-! Naturally pinned Γ potentials for every complete bipartite terminal
metric, and the geodesic restriction on mixed-color paths in the ordinary
center/midpoint core. -/
namespace Multiflow.DoubleClique.Island

variable {n m : ℕ}

def natural : Terminal n m → Site n m
  | .inl a => .left a
  | .inr b => .right b

def siteDist : Site n m → Site n m → ℕ
  | .center, .center => 0
  | .center, .left _ | .center, .right _ => 2
  | .center, .midpoint _ _ => 1
  | .left a, q => leftPrice a q
  | .right b, q => rightPrice b q
  | .midpoint _ _, .center => 1
  | .midpoint a b, .left i => leftPrice i (.midpoint a b)
  | .midpoint a b, .right j => rightPrice j (.midpoint a b)
  | .midpoint a b, .midpoint c d => if a = c ∧ b = d then 0 else 2

theorem siteDist_symm (p q : Site n m) : siteDist p q = siteDist q p := by
  cases p <;> cases q <;> simp [siteDist, leftPrice, rightPrice, eq_comm]

set_option maxHeartbeats 1000000 in
theorem siteDist_triangle (p q r : Site n m) :
    siteDist p r ≤ siteDist p q + siteDist q r := by
  cases p <;> cases q <;> cases r <;>
    simp only [siteDist, leftPrice, rightPrice] <;>
    (try split_ifs) <;> simp_all

theorem siteDist_eq_zero (p q : Site n m) : siteDist p q = 0 ↔ p = q := by
  cases p <;> cases q <;> simp [siteDist, leftPrice, rightPrice] <;>
    split <;> decide

theorem natural_distance (s t : Terminal n m) :
    siteDist (natural s) (natural t) = 2 * dist s t := by
  cases s <;> cases t <;> simp [siteDist, natural, leftPrice, rightPrice, dist]

theorem natural_self (s : Terminal n m) : siteDist (natural s) (natural s) = 0 := by
  cases s <;> simp [natural, siteDist, leftPrice, rightPrice]

variable {G : Network n m}

noncomputable def lengthOf (f : Fin G.nV → Site n m) (e : Fin G.nE) : ℝ :=
  (siteDist (f (G.edge e).1) (f (G.edge e).2) : ℝ) / 2

/-- Every pinned Γ potential gives a physical dual feasible price.
Together with `optimal_of_dual`, equality of the two objective values
certifies a stock without an LP oracle. -/
theorem pinned_admissible (f : Fin G.nV → Site n m)
    (pins : ∀ s, f (G.terminal s) = natural s) :
    Admissible G (lengthOf (G := G) f) := by
  apply admissible_of_potentials _ (fun e => by unfold lengthOf; positivity)
    (fun t v => (siteDist (natural t) (f v) : ℝ) / 2)
  · intro t e u v joins
    have tri := siteDist_triangle (natural t) (f u) (f v)
    have cast : (siteDist (natural t) (f v) : ℝ) ≤
        (siteDist (natural t) (f u) : ℝ) + (siteDist (f u) (f v) : ℝ) := by
      exact_mod_cast tri
    rcases joins with h | h
    · simp only [lengthOf, h]
      linarith
    · simp only [lengthOf, h]
      rw [siteDist_symm (f v) (f u)]
      linarith
  · intro s t
    simp only [pins]
    rw [natural_self, natural_distance]
    push_cast
    linarith

/-- A slack physical edge cannot change label under a potential attaining
the stock's value. Thus the constant-row calculation applies throughout a
connected region of such edges. -/
theorem labels_equal_of_slack (f : Fin G.nV → Site n m)
    (pins : ∀ s, f (G.terminal s) = natural s) {c : Fin G.nE → ℕ}
    {F : Stock G} (feas : Feasible G c F)
    (tight : value F = dualCost G c (lengthOf (G := G) f)) {e : Fin G.nE}
    (slack : load F e < (c e : ℝ)) :
    f (G.edge e).1 = f (G.edge e).2 := by
  apply (siteDist_eq_zero _ _).mp
  by_contra h
  have hp := Nat.pos_of_ne_zero h
  have pos : 0 < lengthOf (G := G) f e := by
    unfold lengthOf
    positivity
  exact slack.ne (full_of_positive_price (pinned_admissible f pins) feas tight pos)

theorem constant_on_slack_walk (f : Fin G.nV → Site n m)
    (pins : ∀ s, f (G.terminal s) = natural s) {c : Fin G.nE → ℕ}
    {F : Stock G} (feas : Feasible G c F) (tight : value F = dualCost G c (lengthOf (G := G) f))
    (steps : List (Fin G.nE × Fin G.nV)) {u v : Fin G.nV} (walk : G.WalksTo u steps v)
    (slack : ∀ e ∈ steps.map Prod.fst, load F e < (c e : ℝ)) : f u = f v := by
  induction steps generalizing u with
  | nil =>
    change u = v at walk
    exact congrArg f walk
  | cons t rest ih =>
    rcases t with ⟨e,w⟩
    obtain ⟨joins,tail⟩ := walk
    have edge := labels_equal_of_slack f pins feas tight (slack e (by simp))
    have restEq := ih tail (fun j hj => slack j (List.mem_cons_of_mem _ hj))
    refine Eq.trans ?_ restEq
    rcases joins with h | h
    · simpa [h] using edge
    · simpa [h] using edge.symm

/-- A geodesic between opposite colors visits a midpoint only if both
endpoint labels are the two owners of that particular midpoint. -/
theorem cross_midpoint_iff (a i : Fin n) (b j : Fin m) :
    siteDist (.left i) (.midpoint a b) + siteDist (.midpoint a b) (.right j) = 2 ↔
      i = a ∧ j = b := by
  simp only [siteDist, leftPrice, rightPrice]
  split_ifs <;> simp_all

theorem cross_center_impossible (a : Fin n) (b : Fin m) :
    siteDist (m := m) (.left a) .center + siteDist (n := n) .center (.right b) >
      siteDist (.left a) (.right b) := by change 2 + 2 > 2; decide

end Multiflow.DoubleClique.Island

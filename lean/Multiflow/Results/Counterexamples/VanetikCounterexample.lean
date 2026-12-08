import Multiflow.Results.Counterexamples.VanetikFlowNetwork
import Multiflow.Model.Duality.DoubleCliquePrice
import Mathlib.Tactic.NormNum

/-! An integral stock attaining the unrestricted real optimum on the seven-edge
network. The complete bipartite terminal metric is twice Vanetik's reward.
A zero length on the two parallel edges and a unit length on each remaining
edge certify the optimum by weak duality. -/
namespace Multiflow.DoubleClique.Vanetik

noncomputable def reward {n m : ℕ} {G : Network n m} (F : Stock G) : ℝ :=
  value F / 2

noncomputable def endpointAmount {n m : ℕ} {G : Network n m} (F : Stock G)
    (T : Finset (Terminal n m)) : ℝ :=
  (F.map fun row => if row.1.src ∈ T ∧ row.1.dst ∈ T then row.2 else 0).sum

private def through : Route graph where
  src := b1
  dst := b2
  distinct := by decide
  steps := ([(2,6), (3,4)] : List (Fin 7 × Fin 7))
  walksTo := by simp only [Network.WalksTo, Network.Joins]; decide
  simple := by decide
  interior := by decide

private def link (s t : Terminal 3 3) (e : Fin graph.nE) (distinct : s ≠ t)
    (joins : graph.Joins e (graph.terminal s) (graph.terminal t)) : Route graph where
  src := s
  dst := t
  distinct := distinct
  steps := [(e, graph.terminal t)]
  walksTo := ⟨joins, rfl⟩
  simple := by simpa using fun eq => distinct (graph.terminal_injective eq)
  interior := by simp

private def leftLink : Route graph := link b2 a2 (4 : Fin 7) (by decide) (Or.inl rfl)
private def middleLink : Route graph := link a2 b3 (5 : Fin 7) (by decide) (Or.inl rfl)
private def rightLink : Route graph := link b3 a3 (6 : Fin 7) (by decide) (Or.inl rfl)

noncomputable def flow : Stock graph :=
  [(through,1), (leftLink,1), (middleLink,1), (rightLink,1)]

theorem flow_integral : OnGrid 1 flow := by
  intro row mem
  simp only [flow, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> exact ⟨1, by norm_num⟩

theorem flow_value : value flow = 5 := by
  norm_num [value, flow, through, leftLink, middleLink, rightLink, link, dist]

theorem flow_reward : reward flow = 5/2 := by rw [reward, flow_value]

theorem flow_pair : endpointAmount flow {a1, b1} = 0 := by
  let T : Finset (Terminal 3 3) := {a1, b1}
  have absent : ∀ p ∈ [through, leftLink, middleLink, rightLink], ¬(p.src ∈ T ∧ p.dst ∈ T) := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    decide
  change endpointAmount flow T = 0
  simp only [endpointAmount, flow, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    if_neg (absent through (by simp)), if_neg (absent leftLink (by simp)),
    if_neg (absent middleLink (by simp)), if_neg (absent rightLink (by simp)), add_zero]

theorem flow_feasible : Feasible graph capacity flow := by
  constructor
  · intro row mem
    simp only [flow, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> norm_num
  · intro e
    let one (p : Route graph) := if p.uses e then 1 else 0
    have count : ∀ i : Fin 7, (if through.uses i then 1 else 0) +
        ((if leftLink.uses i then 1 else 0) + ((if middleLink.uses i then 1 else 0) +
          (if rightLink.uses i then 1 else 0))) ≤ (1 : ℕ) := by decide
    have castOne (p : Route graph) : (if p.uses e then (1 : ℝ) else 0) = (one p : ℝ) := by
      dsimp [one]
      split <;> norm_num
    simp only [load, flow, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, castOne]
    exact_mod_cast count e

private def labels : Fin 7 → Terminal 3 3 := ![a1, a2, a3, b1, b2, b3, a1]
private def toll : Fin 7 → ℕ := ![0, 0, 1, 1, 1, 1, 1]

noncomputable def price (e : Fin graph.nE) : ℝ := (toll e : ℝ)

private theorem edges : ∀ s : Terminal 3 3, ∀ e : Fin 7,
    dist s (labels (ends e).2) ≤ toll e + dist s (labels (ends e).1) ∧
    dist s (labels (ends e).1) ≤ toll e + dist s (labels (ends e).2) := by decide

private theorem pins : ∀ s t : Terminal 3 3,
    dist s t + dist s (labels (site s)) ≤ dist s (labels (site t)) := by decide

theorem price_admissible : Admissible graph price := by
  apply admissible_of_potentials price (fun e => Nat.cast_nonneg _)
    (fun t v => (dist t (labels v) : ℝ))
  · intro t e u v joins
    rw [sub_le_iff_le_add]
    change (dist t (labels v) : ℝ) ≤ (toll e : ℝ) + (dist t (labels u) : ℝ)
    obtain h | h := joins
    · have bound := (edges t e).1
      rw [show ends e = (u,v) from h] at bound
      exact_mod_cast bound
    · have bound := (edges t e).2
      rw [show ends e = (v,u) from h] at bound
      exact_mod_cast bound
  · intro s t
    rw [le_sub_iff_add_le]
    exact_mod_cast pins s t

theorem price_cost : dualCost graph capacity price = 5 := by
  have total : ∑ e : Fin 7, toll e = 5 := by decide
  simpa only [dualCost, price, capacity, Nat.cast_one, one_mul, mul_one, Nat.cast_sum, Nat.cast_ofNat]
    using (show ((∑ e : Fin 7, toll e : ℕ) : ℝ) = 5 by exact_mod_cast total)

theorem flow_optimal : Optimal graph capacity flow :=
  optimal_of_dual price_admissible flow_feasible (flow_value.trans price_cost.symm)

theorem reward_le {F : Stock graph} (feasible : Feasible graph capacity F) : reward F ≤ 5/2 := by
  unfold reward
  exact div_le_div_of_nonneg_right ((flow_optimal.2 F feasible).trans_eq flow_value) (by norm_num)

end Multiflow.DoubleClique.Vanetik

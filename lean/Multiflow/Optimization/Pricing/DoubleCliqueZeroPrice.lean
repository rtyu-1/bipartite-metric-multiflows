import Multiflow.Existence.InternalEdges.DoubleCliqueInteriorStock
import Multiflow.Model.Duality.DoubleCliquePrice
import Multiflow.Existence.Reassembly.IslandBalance

/-! Sensitivity of the free optimum to lowering one physical capacity. This
uses the finite-potential primal/dual equality at real capacities, including
the perturbed capacity. -/
namespace Multiflow.DoubleClique

variable {n m : ℕ} {G : Network n m} {Q : Type*} [Fintype Q]

/-- The finite potential duality input. A real stock and a finite-family
potential have equal value at every nonnegative real capacity vector. -/
def FinitePriceDuality (G : Network n m) (l : Q → Fin G.nE → ℝ) : Prop :=
  ∀ C : Fin G.nE → ℝ, (∀ j, 0 ≤ C j) →
    ∃ (F : Stock G) (q : Q), (∀ p ∈ F, 0 ≤ p.2) ∧
      (∀ j, load F j ≤ C j) ∧ value F = ∑ j, l q j * C j

/-- If every minimizing potential gives a positive-capacity edge price
zero, at least one optimal real stock leaves that edge strictly slack. -/
theorem slack_of_all_minimizers_zero (c : Fin G.nE → ℕ) (l : Q → Fin G.nE → ℝ)
    (adm : ∀ q, Admissible G (l q)) (duality : FinitePriceDuality G l)
    (e : Fin G.nE) (pos : 0 < c e)
    (zero : ∀ q, (∀ j, dualCost G c (l q) ≤ dualCost G c (l j)) → l q e = 0) :
    ∃ F : Stock G, Optimal G c F ∧ load F e < (c e : ℝ) := by
  classical
  obtain ⟨F,q,nn,cap,tight⟩ := duality (fun j => (c j : ℝ)) (fun _ => Nat.cast_nonneg _)
  have feasible : Feasible G c F := ⟨nn,cap⟩
  have lower (j : Q) := weakDuality (adm j) feasible
  change value F = dualCost G c (l q) at tight
  let S := Finset.univ.filter (fun j => value F < dualCost G c (l j))
  obtain ⟨t,ht,bound⟩ := IslandBalance.small_step S
    (fun j => dualCost G c (l j) - value F) (fun j => - l j e)
    (fun j h => sub_pos.mpr (Finset.mem_filter.mp h).2)
  let a : ℝ := min t (c e : ℝ)
  have cp : (0 : ℝ) < c e := by exact_mod_cast pos
  have ha : 0 < a := lt_min ht cp
  let C (j : Fin G.nE) : ℝ := (c j : ℝ) - if j = e then a else 0
  have small (j) : C j ≤ (c j : ℝ) := by
    by_cases h : j = e <;> simp [C,h,ha.le]
  have posC (j) : 0 ≤ C j := by
    by_cases h : j = e
    · subst j
      simp [C,a]
    · simp [C,h]
  obtain ⟨H,r,hn,hc,heq⟩ := duality C posC
  have cost (j : Q) : (∑ k, l j k * C k) = dualCost G c (l j) - a * l j e := by
    simp [C, dualCost, mul_sub, mul_ite, Finset.sum_sub_distrib, mul_comm]
  have preserved : value F ≤ value H := by
    rw [heq,cost]
    rcases (lower r).eq_or_lt with eq | strict
    · have hr := zero r (fun j => eq ▸ lower j)
      simp [hr,eq]
    · have hs := bound a ha.le (min_le_left _ _) r (Finset.mem_filter.mpr ⟨Finset.mem_univ _,strict⟩)
      linarith
  have fh : Feasible G c H := ⟨hn, fun j => (hc j).trans (small j)⟩
  refine ⟨H, ⟨fh, fun U hu => ((weakDuality (adm q) hu).trans_eq tight.symm).trans preserved⟩, ?_⟩
  have hs := hc e
  simp [C] at hs
  linarith

/-- The restriction to all zero-price edges admits a single strictly slack
optimum, as needed to identify constant tight rows on every island. -/
theorem simultaneous_zero_price_slack (c : Fin G.nE → ℕ) (l : Q → Fin G.nE → ℝ)
    (adm : ∀ q, Admissible G (l q)) (duality : FinitePriceDuality G l)
    (S : Finset (Fin G.nE)) (pos : ∀ e ∈ S, 0 < c e)
    (zero : ∀ e ∈ S, ∀ q, (∀ j, dualCost G c (l q) ≤ dualCost G c (l j)) → l q e = 0) :
    ∃ F, Optimal G c F ∧ ∀ e ∈ S, load F e < (c e : ℝ) := by
  obtain ⟨F,q,hn,hc,eq⟩ := duality (fun j => (c j : ℝ)) (fun _ => Nat.cast_nonneg _)
  exact exists_optimal_simultaneously_slack c
    ⟨F, optimal_of_dual (adm q) ⟨hn,hc⟩ eq⟩ S
    (fun e he => slack_of_all_minimizers_zero c l adm duality e (pos e he) (zero e he))

end Multiflow.DoubleClique

import Multiflow.Optimization.Pricing.DoubleCliqueEdgePriceQuery
import Multiflow.Complexity.Arithmetic.DoubleCliqueZeroComponents

/-! The bridge-shore routine pins an ordinary gate to a natural root by
redirecting its incident physical edges to the corresponding terminal. The
value on this contracted graph is the exact constrained pinned minimum. -/
namespace Multiflow.DoubleClique.Island.GateQuery
open EdgePriceQuery
variable {n m : ℕ} {G : Network n m}

def redirect (G : Network n m) (gate : Fin G.nV) (t : Terminal n m) (v : Fin G.nV) : Fin G.nV :=
  if v = gate then G.terminal t else v

/-- Retain every physical edge ID and terminal. The old gate becomes
isolated. Parallel edges and loops created by the identification are allowed. -/
def contract (G : Network n m) (gate : Fin G.nV) (t : Terminal n m) : Network n m where
  nV := G.nV
  nE := G.nE
  edge e := (redirect G gate t (G.edge e).1, redirect G gate t (G.edge e).2)
  terminal := G.terminal
  terminal_injective := G.terminal_injective

def pull (gate : Fin G.nV) (t : Terminal n m) (ord : CutParity.Ordinary G gate)
    (f : Pinned (contract G gate t)) : Pinned G := by
  refine ⟨fun v => f.val (redirect G gate t v), ?_⟩
  intro s
  simpa [redirect, (ord s).symm] using f.property s

theorem pull_gate (gate : Fin G.nV) (t : Terminal n m) (ord : CutParity.Ordinary G gate)
    (f : Pinned (contract G gate t)) : (pull gate t ord f).val gate = natural t := by
  simpa [pull, redirect] using f.property t

theorem bill_pull (c : Fin G.nE → ℕ) (gate : Fin G.nV) (t : Terminal n m)
    (ord : CutParity.Ordinary G gate) (f : Pinned (contract G gate t)) :
    bill c (pull gate t ord f) = bill (G := contract G gate t) c f := rfl

private theorem pull_fixed (gate : Fin G.nV) (t : Terminal n m) (ord : CutParity.Ordinary G gate)
    (f : Pinned G) (atGate : f.val gate = natural t) :
    pull gate t ord f = f := by
  apply Subtype.ext
  funext v
  by_cases eq : v = gate
  · subst v
    exact (pull_gate gate t ord f).trans atGate.symm
  · simp [pull, redirect, eq]

/-- The optimum of the contracted graph is attained on the original shore
with the specified gate label, and is minimal among all such labels. -/
theorem pinned_minimum (c : Fin G.nE → ℕ) (gate : Fin G.nV) (t : Terminal n m)
    (ord : CutParity.Ordinary G gate) {g : Pinned (contract G gate t)}
    (hg : g ∈ minimizers (contract G gate t) c) :
    (pull gate t ord g).val gate = natural t ∧
      ∀ f : Pinned G, f.val gate = natural t → bill c (pull gate t ord g) ≤ bill c f := by
  refine ⟨pull_gate gate t ord g, ?_⟩
  intro f hf
  have h := (minimum_iff (G := contract G gate t) c g).mp hg f
  rw [← bill_pull c gate t ord g, ← bill_pull c gate t ord f, pull_fixed gate t ord f hf] at h
  exact h

/-- Equality of two scalar values decides membership in the shore's tight
root set. It works for any exact value oracle and all integer capacities. -/
theorem tight_iff (c : Fin G.nE → ℕ) (gate : Fin G.nV) (t : Terminal n m)
    (ord : CutParity.Ordinary G gate) (W P : (Fin G.nE → ℕ) → ℕ)
    (hW : ExactValue G W) (hP : ExactValue (contract G gate t) P) :
    P c = W c ↔ ∃ f ∈ minimizers G c, f.val gate = natural t := by
  obtain ⟨f, hf, base⟩ := hW c
  obtain ⟨g, hg, pin⟩ := hP c
  obtain ⟨atGate, best⟩ := pinned_minimum c gate t ord hg
  have least := (minimum_iff c f).mp hf
  rw [← bill_pull c gate t ord g] at pin
  constructor
  · intro eq
    exact ⟨pull gate t ord g, (minimum_iff c _).mpr (fun h => by
      have le := least h
      omega), atGate⟩
  · rintro ⟨h, mh, hh⟩
    have lo := least (pull gate t ord g)
    have hi := best h hh
    have same := (minimum_iff c _).mp mh f
    omega

private def roots (n m : ℕ) : List (Terminal n m) :=
  (List.finRange n).map Sum.inl ++ (List.finRange m).map Sum.inr

/-- The input baseline can be shared across every query on this shore. -/
def tightRoots (G : Network n m) (gate : Fin G.nV) (c : Fin G.nE → ℕ) (base : ℕ)
    (oracle : (H : Network n m) → (Fin H.nE → ℕ) → ℕ) : List (Terminal n m) :=
  (roots n m).filter fun t => oracle (contract G gate t) c == base

theorem mem_tightRoots (c : Fin G.nE → ℕ) (gate : Fin G.nV) (ord : CutParity.Ordinary G gate)
    (oracle : (H : Network n m) → (Fin H.nE → ℕ) → ℕ) (correct : ∀ H, ExactValue H (oracle H))
    (t : Terminal n m) :
    t ∈ tightRoots G gate c (oracle G c) oracle ↔ ∃ f ∈ minimizers G c, f.val gate = natural t := by
  have mem : t ∈ roots n m := by cases t <;> simp [roots]
  simp only [tightRoots, List.mem_filter, mem, true_and, beq_iff_eq]
  exact tight_iff c gate t ord (oracle G) (oracle (contract G gate t)) (correct _) (correct _)

end Multiflow.DoubleClique.Island.GateQuery

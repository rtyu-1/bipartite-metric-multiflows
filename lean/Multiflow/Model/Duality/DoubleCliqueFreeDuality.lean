import Multiflow.Model.Duality.DoubleCliquePotentials
import Mathlib.Data.Fintype.Pi

/-! The finite duality input specialized to naturally pinned Γ-potentials.
Every edge in an all-zero-price region is simultaneously slack in one
optimal real stock. Every optimal potential is constant on a walk in that
region. -/
namespace Multiflow.DoubleClique.Island

variable {n m : ℕ} {G : Network n m}

private def fromCode : Unit ⊕ (Fin n ⊕ (Fin m ⊕ (Fin n × Fin m))) → Site n m
  | .inl _ => .center
  | .inr (.inl a) => .left a
  | .inr (.inr (.inl b)) => .right b
  | .inr (.inr (.inr (a,b))) => .midpoint a b

private instance finiteSite : Finite (Site n m) := Finite.of_surjective fromCode fun s => by
  cases s with
  | center => exact ⟨.inl (), rfl⟩
  | left a => exact ⟨.inr (.inl a), rfl⟩
  | right b => exact ⟨.inr (.inr (.inl b)), rfl⟩
  | midpoint a b => exact ⟨.inr (.inr (.inr (a,b))),rfl⟩

abbrev Pinned (G : Network n m) :=
  {f : Fin G.nV → Site n m // ∀ s, f (G.terminal s) = natural s}

/-- Hirai's free-metric primal/dual equality, with the standard metric
divided by two to agree with the physical objective `DoubleClique.value`. -/
def PinnedDuality (G : Network n m) : Prop :=
  FinitePriceDuality G (fun f : Pinned G => lengthOf (G := G) f.val)

noncomputable def pinnedCost (c : Fin G.nE → ℕ) (f : Pinned G) : ℝ :=
  dualCost G c (lengthOf (G := G) f.val)

/-- Derive the common interior stock and constancy along every interior
walk directly from the published duality input on this topology. -/
theorem zero_price_region (c : Fin G.nE → ℕ) (dual : PinnedDuality G)
    (S : Finset (Fin G.nE)) (pos : ∀ e ∈ S, 0 < c e)
    (zero : ∀ e ∈ S, ∀ f : Pinned G,
      (∀ h, pinnedCost c f ≤ pinnedCost c h) → lengthOf (G := G) f.val e = 0) :
    ∃ F : Stock G, Optimal G c F ∧ (∀ e ∈ S, load F e < (c e : ℝ)) ∧
      ∀ f : Pinned G, (∀ h, pinnedCost c f ≤ pinnedCost c h) →
        ∀ (steps : List (Fin G.nE × Fin G.nV)) (u v : Fin G.nV),
        G.WalksTo u steps v → (∀ e ∈ steps.map Prod.fst, e ∈ S) → f.val u = f.val v := by
  classical
  letI : Fintype (Pinned G) := Fintype.ofFinite _
  obtain ⟨F,hF,hs⟩ := simultaneous_zero_price_slack c
    (fun f : Pinned G => lengthOf (G := G) f.val)
    (fun f => pinned_admissible f.val f.property) dual S pos zero
  refine ⟨F,hF,hs,?_⟩
  intro f minim steps u v walk inside
  obtain ⟨H,g,hn,hc,hg⟩ := dual (fun e => (c e : ℝ)) (fun _ => Nat.cast_nonneg _)
  have feas : Feasible G c H := ⟨hn,hc⟩
  have bound := weakDuality (pinned_admissible f.val f.property) hF.1
  have lo := hF.2 H feas
  have hi := minim g
  change value H = pinnedCost c g at hg
  change value F ≤ pinnedCost c f at bound
  have tight : value F = pinnedCost c f := by linarith
  exact constant_on_slack_walk f.val f.property hF.1 tight steps walk
    (fun e he => hs e (inside e he))

end Multiflow.DoubleClique.Island

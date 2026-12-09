import Multiflow.Existence.Splitting.DoubleCliqueForkRows

/-! Full degree-four splitting on indexed physical edges. -/
namespace Multiflow.DoubleClique.Island
open Sewing

variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

/-- The two arms in each row form one fork. Parallel spokes have distinct
edge identifiers. Positive loops at the vertex must be cleared first. -/
structure FourFork (G : Network n m) (c : Fin G.nE → ℕ) (v : Fin G.nV) where
  ordinary : ∀ t, v ≠ G.terminal t
  arm : (Fin 2 × Bool) ↪ Fin G.nE
  neighbor : Fin 2 × Bool → Fin G.nV
  live : ∀ i, c (arm i) = 1
  away : ∀ i, neighbor i ≠ v
  joined : ∀ i, G.Joins (arm i) v (neighbor i)
  cover : ∀ e, 0 < c e → ((G.edge e).1 = v ∨ (G.edge e).2 = v) → ∃ i, arm i = e

namespace FourFork
variable (D : FourFork G c v)

/-- A four-arm split has two paired rows. -/
def asRows : ForkRows 2 G c v where
  fallback := ⟨_,D.away (0,false)⟩
  ordinary := D.ordinary
  arm := D.arm
  neighbor := D.neighbor
  live := D.live
  away := D.away
  joined := D.joined
  cover := D.cover

noncomputable def network : Network n m := D.asRows.network
def capacity : Fin D.network.nE → ℕ := D.asRows.capacity
noncomputable def expansion : WalkExpansion G D.network := D.asRows.expansion

theorem fewer_vertices : D.network.nV < G.nV := D.asRows.fewer_vertices

theorem lift_grid {k : ℕ} (hk : 0 < k) (l : Fin G.nE → ℝ) (adm : Admissible G l)
    (S : Stock D.network) (valid : Feasible D.network D.capacity S)
    (lossless : dualCost G c l ≤ value S) (child : GridOpt D.network D.capacity k) :
    GridOpt G c k :=
  D.asRows.lift_grid hk l adm S valid lossless child

theorem degree_preserved (u : Fin D.network.nV) :
    degree D.network D.capacity u = degree G c (D.expansion.vertex u) :=
  D.asRows.degree_preserved u

theorem unitFour (h : UnitFour G c) : UnitFour D.network D.capacity :=
  D.asRows.unitFour h.1 (fun u _ => h.2 u)

theorem ordinaryMass_le : ordinaryMass D.network D.capacity ≤ ordinaryMass G c := D.asRows.ordinaryMass_le

end FourFork

/-- The real lossless-fork input at a naturally labeled ordinary vertex.
The child must attain the parent dual price with a feasible real stock;
there is no grid or parent integral-flow premise in this input. -/
def NaturalForkLossless (G : Network n m) (c : Fin G.nE → ℕ) : Prop :=
  ∀ f ∈ minimizers G c, ∀ v, (∀ t, v ≠ G.terminal t) →
    (∃ t, f.val v = natural t) →
    ∃ D : FourFork G c v, ∃ S : Stock D.network, Feasible D.network D.capacity S ∧
      pinnedCost c f ≤ value S

/-- Minimality in ordinary capacity and then vertex count forces every
ordinary label in every minimizer into the center/midpoint core. -/
theorem core_of_minimal_natural_forks {k : ℕ} (hk : 0 < k) (normal : UnitFour G c)
    (fails : ¬ GridOpt G c k) (forks : NaturalForkLossless G c)
    (smaller : ∀ (H : Network n m) (d : Fin H.nE → ℕ), UnitFour H d →
      (ordinaryMass H d < ordinaryMass G c ∨
        (ordinaryMass H d = ordinaryMass G c ∧ H.nV < G.nV)) → GridOpt H d k) :
    ∀ f ∈ minimizers G c, ∀ v, (∀ t, v ≠ G.terminal t) → CoreSite (f.val v) := by
  intro f min v ordinary
  have impossible (hn : ∃ t, f.val v = natural t) : False := by
    obtain ⟨D,S,valid,lossless⟩ := forks f min v ordinary hn
    apply fails
    apply D.lift_grid hk _ (pinned_admissible f.val f.property) S valid lossless
    apply smaller _ _ (D.unitFour normal)
    exact (lt_or_eq_of_le D.ordinaryMass_le).imp id (fun eq => ⟨eq,D.fewer_vertices⟩)
  cases lab : f.val v with
  | center => exact .center
  | midpoint a b => exact .midpoint a b
  | left a => exact (impossible ⟨.inl a,lab⟩).elim
  | right b => exact (impossible ⟨.inr b,lab⟩).elim

end Multiflow.DoubleClique.Island

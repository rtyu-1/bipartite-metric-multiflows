import Multiflow.Center.Forks.DoubleCliqueNaturalForkColors
import Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourMarginals

/-! A priced arm outside every geodesic to an opposite root can turn only
to a zero-price arm. When just one arm is available, unit capacity forces
the two arms to carry exactly the same positive routes. -/
namespace Multiflow.DoubleClique.Island.NaturalFork
open CenterSplit PriceFour.Mixed
open private use_iff from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourLocked
open private equal_on measure_port from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourMarginals
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

/-- A positive arm with no opposite-root continuation is paired in all
positive traffic with the sole possible zero-price arm. -/
theorem forced_pair (D : FourFork G c v) (one : ∀ e, c e = 1) (f : Pinned G) (s : Terminal n m)
    (center : f.val v = natural s) (blocked spare : Fin 4) (different : blocked ≠ spare)
    (positive : ∀ k, k ≠ spare → 0 < lengthOf f.val ((ports D).edge k))
    (exceptional : ¬ ∃ t, OppositeLeg s t (f.val ((ports D).neighbor blocked)))
    (F : Stock G) (feas : Feasible G c F) (tight : value F = pinnedCost c f) :
    load F ((ports D).edge blocked) = 1 ∧ load F ((ports D).edge spare) = 1 ∧
      ∀ z ∈ F, 0 < z.2 → (z.1.uses ((ports D).edge blocked) = true ↔ z.1.uses ((ports D).edge spare) = true) := by
  let P := ports D
  have cover (z) (hz : z ∈ F) (wp : 0 < z.2) (used : z.1.uses (P.edge blocked) = true) :
      z.1.uses (P.edge spare) = true := by
    rcases decompose P (covers_ports D one) _ z.1.walksTo z.1.simple (D.ordinary _).symm
      (D.ordinary _).symm with outside | ⟨i,j,_,⟨T⟩⟩
    · exact (outside _ (List.contains_iff_mem.mp used) ⟨blocked,rfl⟩).elim
    have hit := use_iff (D.arm.injective.comp slot_bijective.1) z.1 T
    apply (hit spare).mpr
    by_contra! absent
    have legs := positive_turn D f s center F feas tight z hz wp i j T
      (positive _ (Ne.symm absent.1)) (positive _ (Ne.symm absent.2))
    rcases (hit blocked).mp used with rfl|rfl
    · exact exceptional ⟨_,legs.1⟩
    · exact exceptional ⟨_,legs.2⟩
  have full : load F (P.edge blocked) = 1 := by
    simpa only [one,Nat.cast_one] using full_of_positive_price
      (pinned_admissible f.val f.property) feas tight (positive blocked different)
  have cap : load F (P.edge spare) ≤ 1 := by simpa only [one,Nat.cast_one] using feas.2 (P.edge spare)
  let flag (i : Fin 4) (p : Route G) := single (mark P p) i
  have bound (z) (hz : z ∈ F) (wp : 0 < z.2) : flag blocked z.1 ≤ flag spare z.1 := by
    have implication := cover z hz wp
    cases hb : z.1.uses (P.edge blocked) <;> cases hs : z.1.uses (P.edge spare) <;>
      simp_all [flag,single,mark]
  have sum (i : Fin 4) : bill F (flag i) = load F (P.edge i) := measure_port P F i
  have le := bill_mono_on F feas.1 _ _ bound
  rw [sum,sum,full] at le
  have exactFee := equal_on F feas.1 _ _ bound (by rw [sum,sum,full]; exact cap)
  refine ⟨full,cap.antisymm le,?_⟩
  intro z hz wp
  have h := exactFee z hz wp
  change (z.1.uses (P.edge blocked) = true ↔ z.1.uses (P.edge spare) = true)
  cases hb : z.1.uses (P.edge blocked) <;> cases hs : z.1.uses (P.edge spare) <;>
    norm_num [flag,single,mark,hb,hs] at h ⊢

end Multiflow.DoubleClique.Island.NaturalFork

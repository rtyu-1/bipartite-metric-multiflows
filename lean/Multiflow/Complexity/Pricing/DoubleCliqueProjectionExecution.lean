import Multiflow.Complexity.Pricing.DoubleCliqueRawPriceProjection

/-! The lists of physical rays actually presented to the original-price projector.
The observer follows the same decision and oracle reply as the measured run. -/
namespace Multiflow.DoubleClique.ProjectionExecution

open CapacityRays RawPriceProgress RawPriceLoop
open private step run Outcome Outcome.done Outcome.add space_lt rank_le from Multiflow.Optimization.Pricing.DoubleCliqueRawPriceLoop

variable {n m : ℕ} {G : Network n m}

theorem space_eq (rs : List (Ray G)) :
    space rs = Submodule.span ℚ (Set.range (fun i : Fin rs.length => column (rs.get i))) := by
  unfold space
  congr 1
  ext x
  constructor
  · rintro ⟨r,hr,rfl⟩
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hr
    exact ⟨i,congrArg column hi⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,List.get_mem rs i,rfl⟩

theorem independent_of_budget (rs : List (Ray G)) (fuel : ℕ)
    (len : rs.length + fuel ≤ G.nE) (budget : G.nE ≤ Module.finrank ℚ (space rs) + fuel) :
    LinearIndependent ℚ (fun i : Fin rs.length => column (rs.get i)) := by
  apply linearIndependent_iff_card_le_finrank_span.mpr
  change Fintype.card (Fin rs.length) ≤ Module.finrank ℚ (Submodule.span ℚ _)
  rw [←space_eq, Fintype.card_fin]
  omega

/-- Each node records the exact list passed to the direction routine before its
one oracle call. The measured run already maintains the rank information needed
to certify that the physical columns are independent. -/
structure Visit (G : Network n m) where
  rays : List (Ray G)
  independent : LinearIndependent ℚ (fun i : Fin rays.length => column (rays.get i))
  dimension : rays.length ≤ G.nE

private def observe (c : Fin G.nE → ℕ) (H : ℕ)
    (project : ∀ rs, Direction G c rs × ℕ) (bounded : Oracle G H) :
    (fuel : ℕ) → (rs : List (Ray G)) → Kept c rs →
    rs.length + fuel ≤ G.nE → G.nE ≤ Module.finrank ℚ (space rs) + fuel → List (Visit G)
  | 0, rs, _, len, budget => [⟨rs, independent_of_budget rs 0 len budget, by omega⟩]
  | fuel+1, rs, kept, len, budget =>
    let here := Visit.mk rs (independent_of_budget rs _ len budget) (by omega)
    here :: match step c H rs kept (by omega) (project rs).1 bounded with
      | .done _ _ => []
      | .add r fresh next => observe c H project bounded fuel (r::rs) next (by simp; omega) (by
          have increase := Submodule.finrank_lt_finrank_of_lt (space_lt rs r fresh)
          omega)

private theorem observe_length (c : Fin G.nE → ℕ) (H : ℕ)
    (project : ∀ rs, Direction G c rs × ℕ) (bounded : Oracle G H) (fuel : ℕ)
    (rs : List (Ray G)) (kept : Kept c rs)
    (len : rs.length + fuel ≤ G.nE) (budget : G.nE ≤ Module.finrank ℚ (space rs) + fuel) :
    (observe c H project bounded fuel rs kept len budget).length =
      (run c H project bounded fuel rs kept len budget).2.1 := by
  induction fuel generalizing rs with
  | zero =>
    unfold observe run
    dsimp only
    split
    · rfl
    · contradiction
  | succ fuel ih =>
    unfold observe run
    dsimp only
    split
    · rename_i eqn
      rw [eqn]
      rfl
    · rename_i eqn
      rw [eqn]
      simp only [List.length_cons, ih]

def visited (c : Fin G.nE → ℕ) (H : ℕ) (bounded : Oracle G H) : List (Visit G) :=
  observe c H (RawPriceProjection.directionWithWork c) bounded G.nE [] (by simp [Kept]) (by simp) (by omega)

theorem visited_length (c : Fin G.nE → ℕ) (H : ℕ) (bounded : Oracle G H) :
    (visited c H bounded).length = (RawPriceProjection.solveMeasured c H bounded).2.1 :=
  observe_length .. 

end Multiflow.DoubleClique.ProjectionExecution

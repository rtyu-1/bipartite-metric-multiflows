import Multiflow.Existence.Splitting.DoubleCliqueShavingInterpolation

/-! Complementary slackness for two pins and their meet on the same
saturated stock under simultaneous real capacity reductions. -/
namespace Multiflow.DoubleClique.Island.ShavingRegion
open SitePrice
open private value_le_weighted weightedLength interchange tight_of_weighted_eq from Multiflow.Model.Duality.DoubleCliquePrice
open private zero_price_of_slack from Multiflow.Existence.InternalEdges.DoubleCliqueTightIsland
variable {n m : ℕ}

theorem saturated_meet (G : Network n m) (c : Fin G.nE → ℕ) (δ : Fin G.nE → ℝ) (F : Stock G)
    (valid : Feasible G c F) (sat : SaturatedPairing G c F)
    (caps : ∀ e, load F e ≤ (c e : ℝ)-δ e) (nn : ∀ e, 0≤(c e : ℝ)-δ e)
    (f g : Pinned G) (paidF : fee (fun e => (c e : ℝ)-δ e) f=terminalCeiling G c)
    (paidG : fee (fun e => (c e : ℝ)-δ e) g=terminalCeiling G c)
    (k : Pinned G) (hk : k=g ∨ k=pinMeet f g) :
    fee (fun e => (c e : ℝ)-δ e) k=terminalCeiling G c ∧
    (∀ z∈F, 0<z.2 → pathLength (lengthOf k.val) z.1=dist z.1.src z.1.dst) ∧
    ∀ e, 0<lengthOf k.val e → load F e=(c e : ℝ)-δ e := by
  let cap e := (c e : ℝ)-δ e
  have opt := (ceiling_iff_saturated valid).mpr sat
  have lower (p : Pinned G) : terminalCeiling G c ≤ fee cap p := by
    rw [←opt]
    exact realWeakDuality _ (pinned_admissible p.val p.property) F valid.1 cap caps
  have paid : fee cap k=terminalCeiling G c := by
    rcases hk with rfl|rfl
    · exact paidG
    · exact (tight_uncross cap nn f g _ lower paidF paidG).1
  have adm := pinned_admissible k.val k.property
  have eq := opt.trans paid.symm
  have weighted : value F=weightedLength (lengthOf k.val) F := by
    apply (value_le_weighted adm F valid.1).antisymm
    rw [interchange,eq]
    exact Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (caps e) (adm.1 e))
  refine ⟨paid,tight_of_weighted_eq adm F valid.1 weighted,fun e pos => (caps e).eq_of_not_lt ?_⟩
  exact fun less => pos.ne' (zero_price_of_slack _ adm F valid.1 cap caps eq less)
end Multiflow.DoubleClique.Island.ShavingRegion

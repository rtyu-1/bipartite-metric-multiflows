import Multiflow.Existence.Splitting.DoubleCliqueShavingInterpolation

/-! First tight price on a real capacity segment. The endpoint can
remove more than one unit in total when both ends of a bridge-free
price-four edge are shaved. All original pins participate. -/
namespace Multiflow.DoubleClique.Island.ShavingRegion
noncomputable section
open scoped Classical
open Finset
open private first_row from Multiflow.Existence.Splitting.DoubleCliqueShavingInterpolation
variable {n m : ℕ} (G : Network n m) (c : Fin G.nE → ℕ)

def FullStock (δ : Fin G.nE → ℝ) : Prop :=
  ∃ F : Stock G, Feasible G c F ∧ SaturatedPairing G c F ∧ ∀ j, load F j ≤ (c j : ℝ) - δ j

def loss (δ : Fin G.nE → ℝ) (f : Pinned G) := ∑ j, lengthOf f.val j * δ j

theorem full_iff_prices (dual : PinnedDuality G) (δ : Fin G.nE → ℝ) (lo : ∀ j, 0 ≤ δ j)
    (hi : ∀ j, δ j ≤ c j) : FullStock G c δ ↔
    ∀ f : Pinned G, loss G δ f ≤ pinnedCost c f - terminalCeiling G c := by
  let C j := (c j : ℝ) - δ j
  have price (f : Pinned G) : (∑ j, lengthOf f.val j * C j) = pinnedCost c f - loss G δ f := by
    simp [C,loss,pinnedCost,dualCost,mul_sub,Finset.sum_sub_distrib]
  constructor
  · rintro ⟨F,valid,sat,cap⟩ f
    have w := realWeakDuality _ (pinned_admissible f.val f.property) F valid.1 C cap
    rw [price,(ceiling_iff_saturated valid).mpr sat] at w
    linarith
  · intro rows
    obtain ⟨F,f,nn,cap,eq⟩ := dual C (fun j => sub_nonneg.mpr (hi j))
    have valid : Feasible G c F := ⟨nn,fun j => (cap j).trans (sub_le_self _ (lo j))⟩
    have w := rows f
    rw [price] at eq
    exact ⟨F,valid,(ceiling_iff_saturated valid).mp ((value_le_ceiling valid).antisymm (by linarith)),cap⟩

open private zero_price_of_slack from Multiflow.Existence.InternalEdges.DoubleCliqueTightIsland
open private value_le_weighted weightedLength interchange tight_of_weighted_eq from Multiflow.Model.Duality.DoubleCliquePrice

theorem saturated_geodesics (δ : Fin G.nE → ℝ) (F : Stock G) (feas : Feasible G c F)
    (sat : SaturatedPairing G c F) (caps : ∀ j, load F j ≤ (c j : ℝ) - δ j) (f : Pinned G)
    (paid : loss G δ f = pinnedCost c f - terminalCeiling G c) :
    (∀ z ∈ F, 0 < z.2 → pathLength (lengthOf f.val) z.1 = dist z.1.src z.1.dst) ∧
    ∀ j, 0 < lengthOf f.val j → load F j = (c j : ℝ)-δ j := by
  have adm := pinned_admissible f.val f.property
  have tight : value F = ∑ j, lengthOf f.val j * ((c j : ℝ)-δ j) := by
    simp only [mul_sub,Finset.sum_sub_distrib]
    change value F = pinnedCost c f - loss G δ f
    rw [paid,(ceiling_iff_saturated feas).mpr sat]; ring
  have eq : value F = weightedLength (lengthOf f.val) F := by
    apply (value_le_weighted adm F feas.1).antisymm
    rw [interchange,tight]
    exact sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (caps j) (adm.1 j))
  exact ⟨tight_of_weighted_eq adm F feas.1 eq,fun j pos => eq_of_le_of_not_lt (caps j)
    (fun less => pos.ne' (zero_price_of_slack _ adm F feas.1 _ caps tight less))⟩

theorem first_tight_pin (dual : PinnedDuality G) (a d : Fin G.nE → ℝ) (an : ∀ j, 0 ≤ a j)
    (dn : ∀ j, 0 ≤ d j) (bounded : ∀ j, a j + d j ≤ c j) (start : FullStock G c a) :
    FullStock G c (interpolate (G:=G) a d 1) ∨
    ∃ (t : ℝ) (f : Pinned G), 0 ≤ t ∧ t < 1 ∧ 0 < loss G d f ∧
      loss G (interpolate (G:=G) a d t) f = pinnedCost c f - terminalCeiling G c ∧
      FullStock G c (interpolate (G:=G) a d t) := by
  classical
  let gap (f : Pinned G) := pinnedCost c f - terminalCeiling G c
  let base (f : Pinned G) := 1 + loss G a f - gap f
  have affine (f : Pinned G) (t : ℝ) : loss G (interpolate (G:=G) a d t) f = loss G a f + t * loss G d f := by
    simp [loss,interpolate,mul_add,Finset.sum_add_distrib,Finset.mul_sum,mul_left_comm]
  have orig := (full_iff_prices G c dual a an (fun j => by linarith [dn j,bounded j])).mp start
  have admissible (t : ℝ) (tn : 0 ≤ t) (hi : t ≤ 1) :
      FullStock G c (interpolate (G:=G) a d t) ↔ ∀ f, base f + t * loss G d f ≤ 1 := by
    rw [full_iff_prices G c dual (interpolate (G:=G) a d t) (fun j => add_nonneg (an j) (mul_nonneg tn (dn j))) (fun j =>
      (add_le_add_left (by simpa using mul_le_mul_of_nonneg_right hi (dn j)) _).trans (bounded j))]
    simp_rw [affine]
    constructor <;> intro h f <;> specialize h f <;> dsimp [base,gap] at * <;> linarith
  by_cases ok : FullStock G c (interpolate (G:=G) a d 1)
  · exact Or.inl ok
  right
  have bad : ¬ ∀ f, base f + loss G d f ≤ 1 := by
    intro h; apply ok; apply (admissible 1 (by norm_num) le_rfl).mpr; simpa using h
  push_neg at bad
  obtain ⟨t,f,tn,lt,_,sl,eq,rows⟩ := first_row (fun _ : Pinned G => True) base (loss G d)
    (fun g _ => by have h := orig g; dsimp [base,gap]; linarith)
    (fun g => sum_nonneg (fun j _ => mul_nonneg ((pinned_admissible g.val g.property).1 j) (dn j)))
    (by obtain ⟨g,hg⟩ := bad; exact ⟨g,trivial,hg⟩)
  refine ⟨t,f,tn,lt,sl,?_,(admissible t tn lt.le).mpr (fun g => rows g trivial)⟩
  dsimp [base,gap] at eq
  rw [affine]
  linarith

end
end Multiflow.DoubleClique.Island.ShavingRegion

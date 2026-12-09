import Multiflow.Center.Configuration.DoubleCliqueArmedSplitShavingRoot

/-! An actual common primal-dual witness at either early wall.
Positive-price ports are saturated in the same stock in which every
positive route is geodesic. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.CenterCase
noncomputable section
open Finset
open scoped Classical
open private zero_price_of_slack from Multiflow.Existence.InternalEdges.DoubleCliqueTightIsland
open private tight_of_weighted_eq weightedLength interchange value_le_weighted from Multiflow.Model.Duality.DoubleCliquePrice
variable {n m : ℕ} (B : CenterCase n m centerOrigin) {v : Fin B.G.nV} (D : FourFork B.G B.c v)

structure EarlyWall (i : Fin 2 × Bool) (s : Terminal n m) where
  rate : ℝ
  exact_rate : rate = 1/4 ∨ rate = 2/7
  pin : Pinned B.G
  root : pin.val v = natural s
  slack : pinnedCost B.c pin = terminalCeiling B.G B.c + 1
  stock : Stock B.G
  feasible : Feasible B.G B.c stock
  saturated : SaturatedPairing B.G B.c stock
  caps : ∀ e, load stock e ≤ D.shavedArmCapacity (univ.erase i) rate e
  geodesic : ∀ z ∈ stock, 0 < z.2 → pathLength (lengthOf pin.val) z.1 = dist z.1.src z.1.dst
  long : ∃ j, j ≠ i ∧ 3 ≤ siteDist (pin.val v) (pin.val (D.neighbor j)) ∧ load stock (D.arm j) = 1-rate

private theorem at_wall (i : Fin 2 × Bool) (s : Terminal n m) (f : Pinned B.G)
    (root : f.val v = natural s) (price : pinnedCost B.c f = terminalCeiling B.G B.c + 1)
    (a : ℝ) (rates : a = 1/4 ∨ a = 2/7) (paid : a * D.selectedScore (univ.erase i) f = 1)
    (F : Stock B.G) (feas : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (cap : ∀ e, load F e ≤ D.shavedArmCapacity (univ.erase i) a e) : Nonempty (EarlyWall B D i s) := by
  let S := (univ : Finset (Fin 2 × Bool)).erase i
  have card : S.card = 3 := by simp [S,card_erase_of_mem]
  have tight : value F = ∑ e, lengthOf f.val e * D.shavedArmCapacity S a e := by
    rw [D.partial_price,(ceiling_iff_saturated feas).mpr sat]
    linarith only [paid,price]
  have adm := pinned_admissible f.val f.property
  have equal : value F = weightedLength (lengthOf f.val) F := by
    apply (value_le_weighted adm F feas.1).antisymm
    rw [interchange,tight]
    exact Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (cap e) (adm.1 e))
  have big : ∃ j ∈ S, 3 ≤ siteDist (f.val v) (f.val (D.neighbor j)) := by
    by_contra! no
    have le (j) (mem : j ∈ S) : lengthOf f.val (D.arm j) ≤ 1 := by
      rw [D.length_arm]
      have hi : siteDist (f.val v) (f.val (D.neighbor j)) ≤ 2 := by have := no j mem; omega
      have hr : (siteDist (f.val v) (f.val (D.neighbor j)) : ℝ) ≤ 2 := by exact_mod_cast hi
      linarith
    have small : D.selectedScore S f ≤ S.card := (sum_le_sum le).trans_eq (by simp)
    rw [card] at small
    change a * D.selectedScore S f = 1 at paid
    rcases rates with rfl|rfl <;> norm_num at small <;> linarith
  obtain ⟨j,mem,long⟩ := big
  have fee : 0 < lengthOf f.val (D.arm j) := by
    rw [D.length_arm]
    have pos : 0 < siteDist (f.val v) (f.val (D.neighbor j)) := by omega
    positivity
  have edge := cap (D.arm j)
  have paid_edge : load F (D.arm j) = D.shavedArmCapacity S a (D.arm j) := by
    apply eq_of_le_of_not_lt edge
    intro less
    exact fee.ne' (zero_price_of_slack _ adm F feas.1 _ cap tight less)
  have marked : D.arm j ∈ S.map D.arm := mem_map.mpr ⟨j,mem,rfl⟩
  rw [FourFork.shavedArmCapacity,if_pos marked] at paid_edge
  exact ⟨a,rates,f,root,price,F,feas,sat,cap,
    tight_of_weighted_eq adm F feas.1 equal,⟨j,(mem_erase.mp mem).1,long,paid_edge⟩⟩

/-- If one third is infeasible, one of the two earlier rates supplies a
rooted tight potential and a real complete stock with a saturated long
ordinary port, of load three quarters or five sevenths. -/
theorem one_arm_first_wall (i : Fin 2 × Bool) (s : Terminal n m)
    (own : D.neighbor i = B.G.terminal s)
    (ordinary : ∀ j, j ≠ i → CutParity.Ordinary B.G (D.neighbor j))
    (dual : PinnedDuality B.G) :
    (∃ F : Stock B.G, Feasible B.G B.c F ∧ SaturatedPairing B.G B.c F ∧
      ∀ e, load F e ≤ D.shavedArmCapacity (univ.erase i) (1/3) e) ∨ Nonempty (EarlyWall B D i s) := by
  let S := (univ : Finset (Fin 2 × Bool)).erase i
  have ord (j) (hj : j ∈ S) := ordinary j (mem_erase.mp hj).1
  have possible := one_arm_third_alternative B D i s own ordinary dual
  rcases possible with ok|⟨f,price,slopes,near,best⟩
  · exact Or.inl ok
  right
  by_cases eight : ∃ g : Pinned B.G, g.val v = natural s ∧ pinnedCost B.c g = terminalCeiling B.G B.c + 1 ∧
      2 * D.selectedScore S g = 8
  · obtain ⟨g,root,p,h⟩ := eight
    obtain ⟨F,feas,sat,cap⟩ := partial_quarter_stock B D S ord dual
    exact at_wall B D i s g root p (1/4) (Or.inl rfl) (by change (1/4)*D.selectedScore S g = 1; linarith) F feas sat cap
  have two_sevenths (h : Pinned B.G) : terminalCeiling B.G B.c ≤ pinnedCost B.c h - (2/7)*D.selectedScore S h := by
    by_contra! bad
    have nn : 0 ≤ D.selectedScore S h := sum_nonneg (fun j _ => by unfold lengthOf; positivity)
    have bad' : pinnedCost B.c h - (1/3)*D.selectedScore S h < terminalCeiling B.G B.c := by linarith
    obtain ⟨p,sl,nr,bst⟩ := one_arm_obstruction B D i s own ordinary h bad'
    obtain ⟨g,rt,pr,sl',more⟩ := root_early_shave_witness B D i s own h p sl nr bst
    change D.selectedScore S h ≤ D.selectedScore S g at more
    change 2*D.selectedScore S g=7 ∨ 2*D.selectedScore S g=8 at sl'
    rcases sl' with lo|hi
    · linarith
    · exact eight ⟨g,rt,pr,hi⟩
  obtain ⟨g,root,p,slopes',more⟩ := root_early_shave_witness B D i s own f price slopes near best
  change 2*D.selectedScore S g=7 ∨ 2*D.selectedScore S g=8 at slopes'
  have seven := slopes'.resolve_right (fun w => eight ⟨g,root,p,w⟩)
  obtain ⟨F,feas,sat,cap⟩ := stock_partial B D S (2/7) (by norm_num) (by norm_num) dual two_sevenths
  exact at_wall B D i s g root p (2/7) (Or.inr rfl) (by change (2/7)*D.selectedScore S g = 1; linarith) F feas sat cap

end
end Multiflow.DoubleClique.Island.CenterCase

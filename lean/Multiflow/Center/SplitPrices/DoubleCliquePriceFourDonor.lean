import Multiflow.Center.SplitPrices.DoubleCliquePriceFourLabels
import Multiflow.Existence.Splitting.DoubleCliqueShavingRegion
import Multiflow.Center.Matchings.DoubleCliqueCenterTopologyBridge

/-! A price-four edge in a slack-two pin admits a strictly positive
physical donor. A small transfer of the capacity reduction gives an
actual saturated stock with more than half a unit on the price-four
edge, tight for a pin with the same ordered endpoint labels. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.PriceFour
noncomputable section
open scoped Classical
open Finset ShavingRegion
open private length_le_two from Multiflow.Algorithm.PathRecovery.DoubleCliqueCornerPackets
open private value_le_weighted weightedLength interchange tight_of_weighted_eq from Multiflow.Model.Duality.DoubleCliquePrice
open private zero_price_of_slack from Multiflow.Existence.InternalEdges.DoubleCliqueTightIsland
variable {n m : ℕ} (B : CenterCase n m centerOrigin)

theorem other_positive (dual : PinnedDuality B.G) (e : Fin B.G.nE) (ord : IsOrdinaryEdge B.G e)
    (f : Pinned B.G) (slack : pinnedCost B.c f = terminalCeiling B.G B.c + 1) (four : price f e = 4) :
    ∃ j, j ≠ e ∧ IsOrdinaryEdge B.G j ∧ 0 < price f j := by
  classical
  by_contra! no
  let side (v : Fin B.G.nV) := decide (f.val v = f.val (B.G.edge e).1)
  have different : f.val (B.G.edge e).1 ≠ f.val (B.G.edge e).2 := by
    intro eq
    have z := (siteDist_eq_zero _ _).mpr eq
    change price f e = 0 at z
    omega
  have cut : side (B.G.edge e).1 ≠ side (B.G.edge e).2 := by simp [side,different.symm]
  have closed (j) (ne : j ≠ e) (o : IsOrdinaryEdge B.G j) : side (B.G.edge j).1 = side (B.G.edge j).2 := by
    have z := no j ne o
    have eq := (siteDist_eq_zero _ _).mp (show price f j = 0 by omega)
    simp [side,eq]
  obtain ⟨S,valid,sat,empty⟩ := B.empty_bridge dual e ord side cut closed
  let δ (j : Fin B.G.nE) : ℝ := if j=e then 1 else 0
  have save (j) : load S j ≤ (B.c j : ℝ) - δ j := by
    by_cases eq : j=e
    · subst j; simp [δ,empty,B.one]
    · simpa [δ,eq] using valid.2 j
  have nn j : 0 ≤ δ j := by simp [δ]; split <;> norm_num
  have supp j (h : 0 < δ j) : IsOrdinaryEdge B.G j := by
    by_cases eq : j=e
    · exact eq ▸ ord
    · simp [δ,eq] at h
  have le := ((ShavingRegion.exact B dual δ nn supp (by simp [δ])).mp ⟨S,valid,sat,save⟩) f slack
  simp [charge,δ,mul_ite] at le
  change (price f e : ℝ)/2 ≤ 1 at le
  norm_num [four] at le

private theorem small {G : Network n m} (f : Pinned G) (e : Fin G.nE) : price f e ≤ 4 := by
  have h := length_le_two f.val e
  change (price f e : ℝ)/2 ≤ 2 at h
  exact_mod_cast (show (price f e : ℝ) ≤ 4 by linarith)

/-- The donor can be chosen to retain at least the original price on any
specified positive ordinary edge distinct from the four-edge. -/
theorem heavy_stock_for (dual : PinnedDuality B.G) (e : Fin B.G.nE) (ord : IsOrdinaryEdge B.G e)
    (f : Pinned B.G) (slack : pinnedCost B.c f = terminalCeiling B.G B.c + 1) (four : price f e = 4)
    (j : Fin B.G.nE) (ne : j ≠ e) (oj : IsOrdinaryEdge B.G j) (positive : 0 < price f j) :
    ∃ (g : Pinned B.G) (F : Stock B.G), pinnedCost B.c g = terminalCeiling B.G B.c + 1 ∧ price g e = 4 ∧
      price f j ≤ price g j ∧
      g.val (B.G.edge e).1 = f.val (B.G.edge e).1 ∧ g.val (B.G.edge e).2 = f.val (B.G.edge e).2 ∧
      Feasible B.G B.c F ∧ SaturatedPairing B.G B.c F ∧ 1/2 < load F e ∧
      ∀ z ∈ F, 0 < z.2 → pathLength (lengthOf g.val) z.1 = dist z.1.src z.1.dst := by
  classical
  letI : Fintype (Pinned B.G) := Fintype.ofFinite _
  let A := univ.filter (fun h : Pinned B.G => pinnedCost B.c h = terminalCeiling B.G B.c + 1 ∧ price h e = 4)
  have inA {h : Pinned B.G} : h ∈ A ↔ pinnedCost B.c h = terminalCeiling B.G B.c + 1 ∧ price h e = 4 := by simp [A]
  obtain ⟨g,hg,best⟩ := A.exists_max_image (fun h => price h j) ⟨f,inA.mpr ⟨slack,four⟩⟩
  obtain ⟨gs,gfour⟩ := inA.mp hg
  let k : ℝ := price g j
  have pos : 0 < k := by dsimp [k]; exact_mod_cast positive.trans_le (best f (inA.mpr ⟨slack,four⟩))
  have k4 : k ≤ 4 := by dsimp [k]; exact_mod_cast small g j
  let δ (x : Fin B.G.nE) : ℝ := (if x=e then 1/2 - k/64 else 0) + (if x=j then 1/16 else 0)
  have nn x : 0 ≤ δ x := by dsimp [δ]; split_ifs <;> linarith
  have support x (h : 0 < δ x) : IsOrdinaryEdge B.G x := by
    by_cases a : x=e
    · exact a ▸ ord
    by_cases b : x=j
    · exact b ▸ oj
    simp [δ,a,b] at h
  have total : ∑ x, δ x ≤ 1 := by simp [δ,Finset.sum_add_distrib]; linarith
  have cost (h : Pinned B.G) : charge B δ h =
      (price h e : ℝ)/2 * (1/2-k/64) + (price h j : ℝ)/2 * (1/16) := by
    simp [charge,δ,mul_add,Finset.sum_add_distrib,mul_ite,lengthOf,price]
  have rows (h : Pinned B.G) (hs : pinnedCost B.c h = terminalCeiling B.G B.c + 1) : charge B δ h ≤ 1 := by
    rw [cost]
    by_cases first : price h e = 4
    · have bound : (price h j : ℝ) ≤ k := by dsimp [k]; exact_mod_cast best h (inA.mpr ⟨hs,first⟩)
      rw [first]; push_cast; linarith
    · have p := small h e
      have p3 : (price h e : ℝ) ≤ 3 := by exact_mod_cast (show price h e ≤ 3 by omega)
      have bound : (price h j : ℝ) ≤ 4 := by exact_mod_cast small h j
      have nonnegative : 0 ≤ (price h e : ℝ) * k := mul_nonneg (Nat.cast_nonneg _) pos.le
      nlinarith
  obtain ⟨F,valid,sat,caps⟩ := (ShavingRegion.exact B dual δ nn support total).mpr rows
  have paid : charge B δ g = 1 := by rw [cost,gfour]; change (4:ℝ)/2 * _ + k / 2 * _ = _; ring
  have tight : value F = ∑ x, lengthOf g.val x * ((B.c x : ℝ)-δ x) := by
    simp only [mul_sub,Finset.sum_sub_distrib]
    change value F = pinnedCost B.c g - charge B δ g
    rw [gs,paid,(ceiling_iff_saturated valid).mpr sat]; ring
  have adm := pinned_admissible g.val g.property
  have eq : value F = weightedLength (lengthOf g.val) F := by
    apply (value_le_weighted adm F valid.1).antisymm
    rw [interchange,tight]
    exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (caps x) (adm.1 x))
  have used : load F e = (B.c e : ℝ) - δ e := by
    apply eq_of_le_of_not_lt (caps e)
    intro less
    have h := zero_price_of_slack _ adm F valid.1 _ caps tight less
    change (price g e : ℝ)/2 = 0 at h
    norm_num [gfour] at h
  have heavy : 1/2 < load F e := by rw [used]; simp [δ,ne.symm,B.one]; linarith
  have ends := ordered_labels B dual g f e ord gs slack gfour four
  exact ⟨g,F,gs,gfour,best f (inA.mpr ⟨slack,four⟩),ends.1,ends.2,valid,sat,heavy,
    tight_of_weighted_eq adm _ valid.1 eq⟩

theorem heavy_stock (dual : PinnedDuality B.G) (e : Fin B.G.nE) (ord : IsOrdinaryEdge B.G e)
    (f : Pinned B.G) (slack : pinnedCost B.c f = terminalCeiling B.G B.c + 1) (four : price f e = 4) :
    ∃ (g : Pinned B.G) (F : Stock B.G), pinnedCost B.c g = terminalCeiling B.G B.c + 1 ∧ price g e = 4 ∧
      g.val (B.G.edge e).1 = f.val (B.G.edge e).1 ∧ g.val (B.G.edge e).2 = f.val (B.G.edge e).2 ∧
      Feasible B.G B.c F ∧ SaturatedPairing B.G B.c F ∧ 1/2 < load F e ∧
      ∀ z ∈ F, 0 < z.2 → pathLength (lengthOf g.val) z.1 = dist z.1.src z.1.dst := by
  obtain ⟨j,ne,oj,positive⟩ := other_positive B dual e ord f slack four
  obtain ⟨g,F,gs,gfour,_,left,right,valid,sat,heavy,geo⟩ :=
    heavy_stock_for B dual e ord f slack four j ne oj positive
  exact ⟨g,F,gs,gfour,left,right,valid,sat,heavy,geo⟩

/-- Neither natural endpoint of any original slack-two price-four
ordinary edge can have its own true terminal arm. -/
theorem no_owner (dual : ∀ H : Network n m, PinnedDuality H) (e : Fin B.G.nE) (ord : IsOrdinaryEdge B.G e)
    (f : Pinned B.G) (slack : pinnedCost B.c f = terminalCeiling B.G B.c + 1) (four : price f e = 4)
    (s t : Terminal n m) (l : f.val (B.G.edge e).1 = natural s) (r : f.val (B.G.edge e).2 = natural t) :
    (¬ ∃ j, B.G.Joins j (B.G.edge e).1 (B.G.terminal s)) ∧
    (¬ ∃ j, B.G.Joins j (B.G.edge e).2 (B.G.terminal t)) := by
  obtain ⟨g,F,_,four',left,right,valid,sat,heavy,geo⟩ := heavy_stock B (dual _) e ord f slack four
  have long : 3 ≤ siteDist (g.val (B.G.edge e).1) (g.val (B.G.edge e).2) := by change 3 ≤ price g e; omega
  exact ⟨B.no_own_arm_at_heavy_long dual ord.1 ord.2 e (Or.inl (Prod.eta _).symm) g s (left.trans l) long
    F valid sat geo heavy, B.no_own_arm_at_heavy_long dual ord.2 ord.1 e (Or.inr (Prod.eta _).symm)
      g t (right.trans r) (by rwa [siteDist_symm]) F valid sat geo heavy⟩

end
end Multiflow.DoubleClique.Island.PriceFour

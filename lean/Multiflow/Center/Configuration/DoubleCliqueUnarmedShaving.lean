import Multiflow.Model.TerminalMetrics.DoubleCliqueStarPrices

/-! For an unarmed four-valent site the four capacities may all be
reduced by a quarter. Unless a specific tight natural-label star occurs
the uniform reduction can be increased to two sevenths. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island
noncomputable section
open scoped Classical
open private zero_price_of_slack from Multiflow.Existence.InternalEdges.DoubleCliqueTightIsland
variable {n m : ℕ} (B : CenterCase n m centerOrigin) {v : Fin B.G.nV}
  (D : FourFork B.G B.c v)

namespace CenterCase

def StarStock (ε : ℝ) (F : Stock B.G) : Prop :=
  Feasible B.G B.c F ∧ SaturatedPairing B.G B.c F ∧ ∀ e, load F e ≤ D.starCapacity ε e

private theorem stock_at {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (dual : PinnedDuality B.G)
    (prices : ∀ f, terminalCeiling B.G B.c ≤ D.uniformPrice ε f) : ∃ F, B.StarStock D ε F := by
  have small (e) : D.starCapacity ε e ≤ B.c e := by
    cases Classical.em (e ∈ D.armSet) with
    | inl h => simp [FourFork.starCapacity,h,B.one,h0]
    | inr h => simp [FourFork.starCapacity,h]
  have pos (e) : 0 ≤ D.starCapacity ε e := by
    unfold FourFork.starCapacity
    split_ifs <;> first | positivity | linarith
  obtain ⟨F,f,nn,cap,eq⟩ := dual _ pos
  have valid : Feasible B.G B.c F := ⟨nn,fun e => (cap e).trans (small e)⟩
  exact ⟨F,valid,(ceiling_iff_saturated valid).mp
    ((value_le_ceiling valid).antisymm ((prices f).trans_eq eq.symm)),cap⟩

private theorem two_labels (f : Pinned B.G) :
    ∃ h : Pinned B.G, D.exteriorScore h = D.exteriorScore f ∧
      D.starScore h ≤ D.starScore f ∧ D.starScore h ≤ D.starScore (D.atSite f .center) := by
  rcases le_total (D.starScore f) (D.starScore (D.atSite f .center)) with le|le
  · exact ⟨f,rfl,le_rfl,le⟩
  · exact ⟨_,D.exterior_unchanged ..,le,le_rfl⟩

private theorem central_price (unarmed : ∀ i, CutParity.Ordinary B.G (D.neighbor i)) (ε : ℝ) :
    D.uniformPrice ε (SaturatedCenter.pin B.G) = terminalCeiling B.G B.c := by
  have zero : D.starScore (SaturatedCenter.pin B.G) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [D.length_arm,SaturatedCenter.pin_ordinary D.ordinary,SaturatedCenter.pin_ordinary (unarmed i)]
    norm_num [siteDist]
  obtain ⟨F,valid,sat⟩ := B.saturated
  have top := (SaturatedCenter.pin_minimum F valid sat).2
  rw [D.oldPrice_eq,zero,add_zero] at top
  simp [D.uniformPrice_eq,zero,top]

theorem unarmed_quarter_prices (unarmed : ∀ i, CutParity.Ordinary B.G (D.neighbor i))
    (f : Pinned B.G) : terminalCeiling B.G B.c ≤ D.uniformPrice (1/4) f := by
  obtain ⟨h,ext,le,small⟩ := two_labels B D f
  have compare : D.uniformPrice (1/4) h ≤ D.uniformPrice (1/4) f := by
    rw [D.uniformPrice_eq,D.uniformPrice_eq,ext]
    linarith
  apply le_trans _ compare
  by_cases eq : h = SaturatedCenter.pin B.G
  · rw [eq,central_price B D unarmed]
  · have gap := B.price_gap h eq
    rw [D.oldPrice_eq] at gap
    rw [D.uniformPrice_eq]
    linarith [small.trans (D.center_star_le f)]

theorem unarmed_quarter_stock (unarmed : ∀ i, CutParity.Ordinary B.G (D.neighbor i))
    (dual : PinnedDuality B.G) : ∃ F, B.StarStock D (1/4) F :=
  stock_at B D (by norm_num) (by norm_num) dual (unarmed_quarter_prices B D unarmed)

/-- At the boundary all four port labels and one common optimal stock are
specified, and all competing labels at the vertex satisfy the same star test. -/
theorem unarmed_star_alternative (unarmed : ∀ i, CutParity.Ordinary B.G (D.neighbor i))
    (dual : PinnedDuality B.G) :
    (∃ F, B.StarStock D (2/7) F) ∨
      ∃ (f : Pinned B.G) (F : Stock B.G), f.val v = .center ∧ B.StarStock D (1/4) F ∧
        D.uniformPrice (1/4) f = value F ∧ pinnedCost B.c f = terminalCeiling B.G B.c + 1 ∧
        (∀ i, ∃ t, f.val (D.neighbor i) = natural t) ∧
        (∀ p, 4 ≤ D.starScore (D.atSite f p)) ∧ ∀ i, load F (D.arm i) = 3/4 := by
  classical
  by_cases possible : ∀ f, terminalCeiling B.G B.c ≤ D.uniformPrice (2/7) f
  · exact Or.inl (stock_at B D (by norm_num) (by norm_num) dual possible)
  right
  push_neg at possible
  obtain ⟨f,fail⟩ := possible
  obtain ⟨h,ext,le,small⟩ := two_labels B D f
  have fail' : D.uniformPrice (2/7) h < terminalCeiling B.G B.c := by
    rw [D.uniformPrice_eq] at fail ⊢
    linarith [ext]
  have diff : h ≠ SaturatedCenter.pin B.G := by
    intro eq
    rw [eq,central_price B D unarmed] at fail'
    exact (lt_irrefl _ fail')
  have hle := small.trans (D.center_star_le f)
  have gap := B.price_gap h diff
  rw [D.uniformPrice_eq] at fail'
  obtain ⟨k,hk⟩ := D.star_half_value h
  have big : 7 < (k : ℝ) := by linarith [D.oldPrice_eq h]
  have bigN : 7 < k := by exact_mod_cast big
  have kge : (8 : ℝ) ≤ k := by exact_mod_cast Nat.succ_le_of_lt bigN
  have four : D.starScore h = 4 := by linarith
  have centerFour : D.starScore (D.atSite f .center) = 4 := le_antisymm (D.center_star_le f) (four ▸ small)
  have eu : InnerEuler B.G B.c := by
    intro w ow
    rw [B.normal.2 w ow]
    exact ⟨2,rfl⟩
  obtain ⟨F0,hv0,sat0⟩ := B.saturated
  have ceiling := (SaturatedCenter.pin_minimum F0 hv0 sat0).2
  obtain ⟨a,ha⟩ := pinnedCost_integer_of_euler B.c eu (SaturatedCenter.pin B.G)
  obtain ⟨b,hb⟩ := pinnedCost_integer_of_euler B.c eu h
  have upper : (b : ℝ) < a + 2 := by linarith [D.oldPrice_eq h]
  have intUpper : b < a + 2 := by exact_mod_cast upper
  have weak : b ≤ a + 1 := by omega
  have upper' : (b : ℝ) ≤ a + 1 := by exact_mod_cast weak
  have exactCost : pinnedCost B.c h = terminalCeiling B.G B.c + 1 := by linarith
  let g := D.atSite f .center
  have exterior : D.exteriorScore g = D.exteriorScore h := (D.exterior_unchanged f .center).trans ext.symm
  have gFour : D.starScore g = 4 := centerFour
  have atQuarter : D.uniformPrice (1/4) g = terminalCeiling B.G B.c := by
    rw [D.uniformPrice_eq,exterior,gFour]
    linarith [D.oldPrice_eq h]
  obtain ⟨F,hF⟩ := unarmed_quarter_stock B D unarmed dual
  have val := (ceiling_iff_saturated hF.1).mpr hF.2.1
  have tight := atQuarter.trans val.symm
  refine ⟨g,F,D.atSite_here ..,hF,tight,?_,?_,?_,?_⟩
  · rw [D.oldPrice_eq,exterior,gFour]
    linarith [D.oldPrice_eq h]
  · intro i
    change ∃ t, (if D.neighbor i = v then Site.center else f.val (D.neighbor i)) = natural t
    rw [if_neg (D.away i)]
    exact D.recover_naturals f centerFour i
  · intro p
    have lo := unarmed_quarter_prices B D unarmed (D.atSite g p)
    rw [D.uniformPrice_eq,D.exterior_unchanged] at lo
    rw [D.uniformPrice_eq,gFour] at atQuarter
    linarith
  · intro i
    have l1 : lengthOf g.val (D.arm i) = 1 := by
      obtain ⟨t,ht⟩ := D.recover_naturals f centerFour i
      change lengthOf (D.atSite f .center).val (D.arm i) = _
      rw [D.atSite_arm,ht]
      cases t <;> norm_num [natural,siteDist]
    have cap := hF.2.2 (D.arm i)
    have bound : D.starCapacity (1/4) (D.arm i) = 3/4 := by norm_num [FourFork.starCapacity,D.mem_armSet]
    rcases cap.eq_or_lt with eq | slack
    · exact eq.trans bound
    · have zero := zero_price_of_slack _ (pinned_admissible g.val g.property) F hF.1.1 _
        hF.2.2 tight.symm slack
      linarith

end CenterCase
end
end Multiflow.DoubleClique.Island

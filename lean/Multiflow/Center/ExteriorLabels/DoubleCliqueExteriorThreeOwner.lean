import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorMinusFive
import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorGate

/-! Apply the four-trial certificate to actual minimum exterior extensions.
The two physical assertions about price three at doubled slack two are the
only additional hypotheses in the elimination of exterior price minus five. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.ExteriorPrice
open CutParity SingleArm
open private price_arm from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourMatching
open private other port_inj filled from Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorGate
open private chord_cyclic star_cyclic from Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorFourChord
variable {n m : ℕ}

/-- Two local consequences of the price-three lemma. The hypotheses mention
original network pins and their incident physical edges. -/
def ThreeOwner (B : CenterCase n m centerOrigin) : Prop :=
  ∀ (f : Pinned B.G), pinnedCost B.c f = terminalCeiling B.G B.c + 1 →
  ∀ {v} (D : FourFork B.G B.c v) (i : FourPorts), Ordinary B.G (D.neighbor i) →
    PriceFour.price f (D.arm i)=3 →
    (∀ j, j≠i → Ordinary B.G (D.neighbor j) → PriceFour.price f (D.arm j)≤1) ∧
    ∀ t : Terminal n m, f.val v = natural t → ∃ h, D.neighbor h = B.G.terminal t

variable {B : CenterCase n m centerOrigin} {v : Fin B.G.nV} {D : FourFork B.G B.c v} {s : Terminal n m}

private theorem three_at_two (S : SingleArm D s) (law : ThreeOwner B)
    (U : Row n m) (z : Site n m) (i : Fin 3) (three : siteDist z (U i) = 3)
    (two : S.price U + (star (fill s U) z : ℤ) = 2) :
    (∀ j, j≠i → siteDist z (U j)≤1) ∧ ThreeScan.Own s z := by
  let P := S.profileOf U
  let f := D.atSite (minimizingPin D P) z
  have ext := extension_price D P z
  have cast := S.cast_price U
  have realTwo : (S.price U : ℝ) + (star (fill s U) z : ℝ) = 2 := by exact_mod_cast two
  have slack : pinnedCost B.c f = terminalCeiling B.G B.c + 1 := by
    change cost D (S.profileOf U) + (star (fill s U) z : ℝ) = 2*(pinnedCost B.c f - terminalCeiling B.G B.c) at ext
    linarith
  have mid : f.val v = z := D.atSite_here _ _
  have label (j : Fin 3) : f.val (D.neighbor (port j)) = U j := by
    have h := congrFun (minimizing_labels D P) (port j)
    change (minimizingPin D P).val (D.neighbor (port j)) = fill s U (port j) at h
    simpa [f,FourFork.atSite,D.away,filled] using h
  have fee (j : Fin 3) : PriceFour.price f (D.arm (port j)) = siteDist z (U j) := by rw [price_arm,mid,label]
  obtain ⟨sides,owns⟩ := law f slack D (port i) (S.ordinary _ (other i)) ((fee i).trans three)
  have owner (t) (ht : z = natural t) : t = s := by
    obtain ⟨h,hroot⟩ := owns t (mid.trans ht)
    have orig : h=(0,false) := by by_contra ne; exact S.ordinary h ne t hroot
    subst h
    exact B.G.terminal_injective (hroot.symm.trans S.root)
  refine ⟨fun j ne => (fee j) ▸ sides (port j) (port_inj.ne ne) (S.ordinary _ (other j)),?_⟩
  cases h : z with
  | center | midpoint => trivial
  | left a => exact owner (.inl a) h
  | right b => exact owner (.inr b) h

/-- In the three physical sharp witnesses each price is at least minus four
once the local side-edge and ownership assertions for price three hold. -/
theorem SingleArm.seed_floor_four (S : SingleArm D s) (dual : ∀ H : Network n m, PinnedDuality H)
    (law : ThreeOwner B) {W : Fin 3 → Row n m} (T : Table s W S.price) (i : Fin 3) :
    -4 ≤ S.price (W i) := by
  have prev := S.seed_floor_five dual T i
  by_contra! small
  have exactPrice : S.price (W i) = -5 := by omega
  have seed := T.seed i
  have three : chords (pairing i) (fill s (W i))=3 := by omega
  let U := W i
  have trial (z : Site n m) : ThreeScan.Trial s (U i) (U (i+1)) (U (i+2)) z := by
    have area := star_cyclic s U i z
    have low := (T.seed_filter i).2.2.1 z
    change chords (pairing i) (fill s (W i)) + 4 ≤ star (fill s U) z at low
    rw [three,area] at low
    refine ⟨low,?_⟩
    intro seven
    have cost : star (fill s U) z = 7 := area.trans seven
    have two : S.price U + (star (fill s U) z : ℤ) = 2 := by rw [cost]; change S.price (W i) + 7 = 2; omega
    have slot (a b c : Fin 3) (ba : b≠a) (ca : c≠a) :
        ThreeScan.Slot (ThreeScan.Own s z) (siteDist z (U a)) (siteDist z (U b)) (siteDist z (U c)) := by
      intro price
      obtain ⟨sides,owner⟩ := three_at_two S law U z a price two
      exact ⟨sides b ba,sides c ca,owner⟩
    refine ⟨slot _ _ _ ?_ ?_,slot _ _ _ ?_ ?_,slot _ _ _ ?_ ?_⟩ <;> fin_cases i <;> decide
  rw [chord_cyclic] at three
  exact ThreeScan.four_trials s _ _ _ three (trial _) (trial _) (trial _) (trial _) (trial _)

end Multiflow.DoubleClique.Island.ExteriorPrice

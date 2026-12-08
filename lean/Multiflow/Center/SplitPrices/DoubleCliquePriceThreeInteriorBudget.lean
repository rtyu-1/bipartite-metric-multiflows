import Multiflow.Center.SplitPrices.DoubleCliquePriceThreePrefixes
import Multiflow.Model.Duality.DoubleCliqueRealPriceSegment

/-! Centering an interior blocking pin against the pinned three-edge
rules out any positive price on the pair of varying side ports. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.PriceThree
open CenterSplit
open PriceFour (price)
open SitePrice
open private incident from Multiflow.Existence.Reductions.DoubleCliqueNaturalReductionParallel
open private price_arm from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourMatching
variable {n m : ℕ} (B : CenterCase n m centerOrigin)

private theorem small_bill (a b c k : ℕ) (ab : a+k≤3) (hb : b≤k) (hc : c≤k) (pos : 0<k)
    {X Y : ℝ} (xp : 0≤X) (yp : 0≤Y) (sum : X+Y<2/3) :
    (2/3:ℝ)*a + X*b + Y*c < 2 := by
  have low : (0:ℝ)<k := by exact_mod_cast pos
  have high : (a:ℝ)+k≤3 := by exact_mod_cast ab
  have pb := mul_le_mul_of_nonneg_left (show (b:ℝ)≤k by exact_mod_cast hb) xp
  have pc := mul_le_mul_of_nonneg_left (show (c:ℝ)≤k by exact_mod_cast hc) yp
  have strict := mul_lt_mul_of_pos_right sum low
  nlinarith only [high,pb,pc,strict]

private theorem meet_ne_root (s : Terminal n m) (u : Site n m) (ne : u≠natural s) :
    meet (natural s) u ≠ natural s := by
  cases s <;> cases u <;> simp_all [natural,meet] <;> split_ifs <;> simp_all

private theorem midpoint_meet {x y : Site n m} {s t : Terminal n m} (pair : RootPair x y s t) (v : Site n m) :
    meet y v ≠ natural t ∧ (meet y v = .center → v ≠ natural t) := by
  cases pair <;> cases v <;> simp [meet,natural] <;> split_ifs <;> simp_all [meet]

/-- Prices for the two side ports are paid from the prefix at the
natural end. This holds for every pin geodesic on the two original
turns, including their centered meet. -/
theorem interior_blocker (D : FourFork B.G B.c u) (f g : Pinned B.G)
    {s t : Terminal n m} (pair : RootPair (f.val u) (f.val ((ports D).neighbor 0)) s t)
    (ow : CutParity.Ordinary B.G ((ports D).neighbor 0)) (o1 : CutParity.Ordinary B.G ((ports D).neighbor 1))
    (o3 : CutParity.Ordinary B.G ((ports D).neighbor 3)) (F : Stock B.G) (sat : SaturatedPairing B.G B.c F)
    (geo : ∀ z∈F,0<z.2 → pathLength (lengthOf f.val) z.1=dist z.1.src z.1.dst)
    (turn : ∀ j : Fin 4, j=1 ∨ j=3 → ∃ z∈F,0<z.2 ∧ z.1.uses ((ports D).edge 0)=true ∧ z.1.uses ((ports D).edge j)=true)
    {X Y : ℝ} (xp : 0≤X) (yp : 0≤Y) (sum : X+Y<2/3)
    (tight : ∀ k : Pinned B.G, k=g ∨ k=pinMeet f g →
      (∀ z∈F,0<z.2 → pathLength (lengthOf k.val) z.1=dist z.1.src z.1.dst) ∧
      2*(pinnedCost B.c k-terminalCeiling B.G B.c) =
        (2/3:ℝ)*price k ((ports D).edge 0)+X*price k ((ports D).edge 1)+Y*price k ((ports D).edge 3))
    (active : 0<price g ((ports D).edge 1) ∨ 0<price g ((ports D).edge 3)) : False := by
  classical
  let U (k : Pinned B.G) := siteDist (natural s) (k.val u)
  let V (k : Pinned B.G) := siteDist (k.val ((ports D).neighbor 0)) (natural t)
  let h := pinMeet f g
  have facts (k : Pinned B.G) (allowed : k=g ∨ k=h) :
      U k + price k ((ports D).edge 0) + V k = 4 ∧
      price k ((ports D).edge 1)≤U k ∧ price k ((ports D).edge 3)≤U k := by
    have leg (j : Fin 4) (ne : j≠0) (side : j=1 ∨ j=3) :
        U k + price k ((ports D).edge 0) + V k=4 ∧ price k ((ports D).edge j) ≤ U k := by
      obtain ⟨z,hz,pos,used,hit⟩ := turn j side
      obtain ⟨a,b⟩ := route_prefix ((ports D).joins 0) f k pair z.1 used (sat.2 _ hz pos)
        (geo _ hz pos) ((tight k allowed).1 _ hz pos)
      exact And.intro a (b _ ((D.arm.injective.comp slot_bijective.1).ne ne) (incident ((ports D).joins j)) hit)
    obtain ⟨a,b⟩ := leg 1 (by decide) (.inl rfl)
    exact ⟨a,b,(leg 3 (by decide) (.inr rfl)).2⟩
  obtain ⟨_,g1,g3⟩ := facts g (.inl rfl)
  have ug : 0<U g := by rcases active with a|a <;> omega
  have gu : g.val u ≠ natural s := by
    rintro eq
    have h0 : U g=0 := (siteDist_eq_zero _ _).mpr eq.symm
    omega
  have uh : 0<U h := by
    apply Nat.pos_of_ne_zero
    intro zero
    exact (meet_ne_root s (g.val u) gu) (pair.natural_end ▸ ((siteDist_eq_zero _ _).mp zero).symm)
  have mid := midpoint_meet pair (g.val ((ports D).neighbor 0))
  have collapse (k : Pinned B.G) (allowed : k=g ∨ k=h) (start : 0<U k)
      (finish : k.val ((ports D).neighbor 0) ≠ natural t) : k=SaturatedCenter.pin B.G := by
    apply Classical.byContradiction
    intro different
    have gap := B.price_gap k different
    obtain ⟨path,bl,br⟩ := facts k allowed
    have last : V k≠0 := fun zero => finish ((siteDist_eq_zero _ _).mp zero)
    have bill := small_bill _ _ _ _ (by omega : price k ((ports D).edge 0)+U k≤3) bl br start xp yp sum
    linarith only [gap,bill,(tight k allowed).2]
  have center := collapse h (.inr rfl) uh mid.1
  have far : meet (f.val ((ports D).neighbor 0)) (g.val ((ports D).neighbor 0)) = .center := by
    change h.val _ = .center
    rw [center,SaturatedCenter.pin_ordinary ow]
  have anchor := collapse g (.inl rfl) ug (mid.2 far)
  have emptyFee (j : Fin 4) (ord : CutParity.Ordinary B.G ((ports D).neighbor j)) : price g ((ports D).edge j)=0 := by
    change price g (D.arm (slot j))=0
    change CutParity.Ordinary B.G (D.neighbor (slot j)) at ord
    rw [price_arm,anchor,SaturatedCenter.pin_ordinary D.ordinary,SaturatedCenter.pin_ordinary ord]
    rfl
  rcases active with a|a
  · exact (emptyFee 1 o1).not_gt a
  · exact (emptyFee 3 o3).not_gt a

end Multiflow.DoubleClique.Island.PriceThree

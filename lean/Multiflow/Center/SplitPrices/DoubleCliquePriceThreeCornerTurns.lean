import Multiflow.Center.SplitPrices.DoubleCliquePriceThreeSwapMass
import Multiflow.Center.SplitPrices.DoubleCliquePriceThreeCrossSwap
import Multiflow.Center.SplitPrices.DoubleCliquePriceThreeTurnKinds
import Multiflow.Center.Matchings.DoubleCliquePhysicalCornerThird
import Multiflow.Algorithm.PathRecovery.DoubleCliquePhysicalCornerRecovery

/-! A saturated original stock at the one-third / five-sixths / half
capacities forces both true-arm turns to have exactly half a unit.
The preferred shortcut stock on the same indexed survivor graph now
follows from pinned duality. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.PriceThree
noncomputable section
open scoped Classical
open Finset CenterSplit SplitMetric PriceFour.Mixed
open private d_nonneg from Multiflow.Model.TerminalMetrics.DoubleCliqueSplitMetric
open private exterior_paid from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourHalfTurns
open private shave sum_pay from Multiflow.Center.SplitPrices.DoubleCliquePriceFourCorners
open private price_arm from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourMatching
variable {n m : ℕ} (B : CenterCase n m centerOrigin)

theorem third_turns (dual : ∀ H : Network n m, PinnedDuality H)
    {v : Fin B.G.nV} (D : FourFork B.G B.c v) (f : Pinned B.G) (F : Stock B.G)
    (feas : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (geo : ∀ z∈F, 0<z.2 → pathLength (lengthOf f.val) z.1=dist z.1.src z.1.dst)
    {s t b : Terminal n m} (pair : RootPair (f.val v) (f.val ((ports D).neighbor 0)) s t)
    (arm : (ports D).neighbor 2=B.G.terminal b) (sb : dist s b=1)
    (third : load F ((ports D).edge 0)=1/3) (half : load F ((ports D).edge 1) ≤ 1/2)
    (rest : load F ((ports D).edge 3)≤5/6) :
    (∀ z∈F, 0<z.2 → crossed (mark (ports D) z.1)) ∧
      mass F (ports D) 0 1=0 ∧ mass F (ports D) 0 3=1/3 ∧
      mass F (ports D) 2 1=1/2 ∧ mass F (ports D) 2 3=1/2 := by
  let P := ports D
  obtain ⟨full,T⟩ := balanced_natural_end D B.one f pair arm sb F feas sat geo (by linarith only [third,half,rest])
  have balance := T.balance
  have e1 : load F (P.edge 1)=1/2 := by
    change load F (P.edge 0)+load F (P.edge 2)=load F (P.edge 1)+load F (P.edge 3) at balance
    change load F (P.edge 0)=1/3 at third
    change load F (P.edge 2)=1 at full
    change load F (P.edge 1)≤1/2 at half
    change load F (P.edge 3)≤5/6 at rest
    linarith only [balance,third,full,half,rest]
  have row := T.row0
  have second := T.row2
  have column := T.col1
  change mass F P 0 1 + mass F P 0 3 = load F (P.edge 0) at row
  change mass F P 2 1 + mass F P 2 3 = load F (P.edge 2) at second
  change mass F P 0 1 + mass F P 2 1 = load F (P.edge 1) at column
  rw [third] at row
  rw [full] at second
  rw [e1] at column
  let σ := Equiv.refl FourPorts
  obtain ⟨u,_,_,_,up,loss⟩ := B.every_split_unit_loss (D.permuted σ) dual
  let g := extension D σ u
  let L := atPorts D g
  let A := d (L 0) (L 1)
  let C := d (L 2) (L 3)
  have ca : 0≤A := d_nonneg _ _
  have cc : 0≤C := d_nonneg _ _
  have comp : mass F P 0 3 ≤ mass F P 2 1 := by linarith only [row,column]
  have pay := swapped_mass_bound P F feas.1 g A C ca cc sat.2 comp (by
    intro z hz pz z0 z3 k hk pk k2 k1
    apply cross_swap D B.one g z.1 k.1 z0 z3 k2 k1
    intro y hy w hw
    exact rooted_turn_kinds D f pair arm sb z.1 k.1 z0 k2 (sat.2 z hz pz) (sat.2 k hk pk)
      (geo z hz pz) y w (by simpa using hy) (by simpa using hw))
    (fun z hz pz => matched_path D B.one g z.1 (T.routing z hz pz))
  have ext := exterior_paid D g F feas
  change bill F (exteriorLength P g.val) ≤ outsideCharge D g at ext
  have fee := shortcut_total D u
  change outsideCharge D g + A+C=2*pinnedCost (D.permuted σ).capacity u at fee
  rw [(ceiling_iff_saturated feas).mpr sat] at pay
  have factor : mass F P 2 3 + mass F P 0 3 ≤ 1 := by linarith only [second,comp]
  have bound := mul_le_mul_of_nonneg_right factor cc
  have aBound := mul_le_mul_of_nonneg_right (show mass F P 0 1+mass F P 0 3≤1 by linarith only [row]) ca
  have enough : 1/2≤mass F P 2 1 := by linarith only [pay,ext,fee,up,loss,bound,aBound]
  have positive : 0≤mass F P 0 1 := by
    have h := bill_mono_on F feas.1 (fun _ => 0) (fun p => double (mark P p) 0 1)
      (fun z _ _ => by dsimp only [double]; split <;> norm_num)
    simpa [bill,mass] using h
  refine ⟨T.routing,?_,?_,?_,?_⟩ <;> linarith only [row,second,column,enough,positive]

/-- The capacity of the four-price predecessor is replaced here by a
one-third reservation on the three-price edge. Original tightness and
the exact load follow from the objective alone. -/
theorem tight_at_third (f : Pinned B.G) (slack : pinnedCost B.c f=terminalCeiling B.G B.c+1)
    (e : Fin B.G.nE) (three : PriceFour.price f e=3) (F : Stock B.G)
    (feas : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F) (lim : load F e≤1/3) :
    load F e=1/3 ∧ ∀z∈F, 0<z.2 → pathLength (lengthOf f.val) z.1=dist z.1.src z.1.dst := by
  let δ := shave (G := B.G) e (2/3)
  have eq : ShavingRegion.charge B δ f=1 := by rw [sum_pay,three]; norm_num
  have bounds (j) : load F j ≤ (B.c j : ℝ) - δ j := by
    by_cases hit : j=e
    · subst j; norm_num [δ,shave,B.one]; linarith only [lim]
    · simpa [δ,shave,hit] using feas.2 j
  obtain ⟨geo,full⟩ := ShavingRegion.tight_routes B δ f F slack eq feas sat bounds
  have pos : 0<lengthOf f.val e := by change 0<(PriceFour.price f e : ℝ)/2; rw [three]; norm_num
  have pay := full e pos
  norm_num [δ,shave,B.one] at pay
  exact ⟨pay,geo⟩

theorem no_original_third_stock (dual : ∀ H : Network n m, PinnedDuality H)
    {x : Fin B.G.nV} (D : FourFork B.G B.c x) (f : Pinned B.G)
    (slack : pinnedCost B.c f=terminalCeiling B.G B.c+1)
    {s t b : Terminal n m} (pair : RootPair (f.val x) (f.val ((ports D).neighbor 0)) s t)
    (arm : (ports D).neighbor 2=B.G.terminal b) (sb : dist s b=1)
    (zero1 : f.val ((ports D).neighbor 1)=natural s) (zero3 : f.val ((ports D).neighbor 3)=natural s)
    (F : Stock B.G) (feas : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (third : load F ((ports D).edge 0)≤1/3) (half : load F ((ports D).edge 1)≤1/2)
    (rest : load F ((ports D).edge 3)≤5/6) : False := by
  let K := D.permuted outsidePair
  have three : PriceFour.price f (D.arm (0,false))=3 := by rw [price_arm]; exact pair.price_three
  obtain ⟨exactThird,geo⟩ := tight_at_third B f slack _ three F feas sat third
  obtain ⟨routes,c01,c03,c21,c23⟩ := third_turns B dual D f F feas sat geo pair arm sb exactThird half rest
  have flipped (z) (hz : z∈F) (pos : 0<z.2) : crossed (mark (ports K) z.1) := by
    rcases routes z hz pos with h|⟨p,q⟩
    · left; intro j; fin_cases j
      · exact h 0
      · exact h 3
      · exact h 2
      · exact h 1
    · right
      refine ⟨p,?_⟩
      change mark (ports D) z.1 3 = !mark (ports D) z.1 1
      simp [q]
  obtain ⟨H,nn,cap,gain⟩ := PhysicalCorner.stock_of_turn_masses K B.one (dual _) F feas flipped
    (1/3) (1/2) 0 (1/2) c03.le c21.le c01.le c23.le
  exact PhysicalCorner.no_third_corner B dual K f s b slack pair.natural_end three sb zero3 zero1 arm H nn cap
    (((ceiling_iff_saturated feas).mpr sat).symm.le.trans gain)

end
end Multiflow.DoubleClique.Island.PriceThree

import Multiflow.Center.SplitPrices.DoubleCliquePriceThreeInitialGeometry
import Multiflow.Center.SplitPrices.DoubleCliquePriceThreeInitialShave
import Multiflow.Center.SplitPrices.DoubleCliquePriceThreePrefixes
import Multiflow.Existence.InternalEdges.DoubleCliqueSaturatedMeet
import Multiflow.Model.Duality.DoubleCliqueRealPriceSegment

variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.PriceThree
open CenterSplit ShavingRegion SitePrice
open PriceFour (price)
open private price_arm from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourMatching
open private ordinary_arm from Multiflow.Center.SplitPrices.DoubleCliquePriceFourOriginalGate
open private shave from Multiflow.Center.SplitPrices.DoubleCliquePriceFourCorners
open private small_price from Multiflow.Center.SplitPrices.DoubleCliquePriceThreeShaving
variable {n m : ℕ} (B : CenterCase n m centerOrigin)

/-- At the initial corner, every tight pin is flat on both side ports,
including tight pins at the endpoint of the interpolation. -/
theorem initial_quiet (dual : ∀ H : Network n m, PinnedDuality H) {u : Fin B.G.nV}
    (D : FourFork B.G B.c u) (f : Pinned B.G) (slack : pinnedCost B.c f=terminalCeiling B.G B.c+1)
    {s t b : Terminal n m} (pair : RootPair (f.val u) (f.val ((ports D).neighbor 0)) s t)
    (arm : (ports D).neighbor 2=B.G.terminal b) (sb : dist s b=1)
    (zero1 : f.val ((ports D).neighbor 1)=natural s) (zero3 : f.val ((ports D).neighbor 3)=natural s)
    (ordinary : ∀ j : Fin 4, j≠2 → CutParity.Ordinary B.G ((ports D).neighbor j))
    (commonZero : ∀ g : Pinned B.G, pinnedCost B.c g=terminalCeiling B.G B.c+1 → price g ((ports D).edge 0)=3 →
      price g ((ports D).edge 1)=0 ∧ price g ((ports D).edge 3)=0)
    (F : Stock B.G) (valid : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (caps : ∀ k, load F k≤(B.c k:ℝ)-initialReduction D (slot 0) (slot 1) (slot 3) k)
    (g : Pinned B.G) (paid : loss B.G (initialReduction D (slot 0) (slot 1) (slot 3)) g =
      pinnedCost B.c g-terminalCeiling B.G B.c) :
    price g ((ports D).edge 1)=0 ∧ price g ((ports D).edge 3)=0 := by
  classical
  let P := ports D
  let δ := initialReduction D (slot 0) (slot 1) (slot 3)
  let cost (k : Pinned B.G) (j : Fin 4) := price k (P.edge j)
  let count (k : Pinned B.G) := 4*cost k 0+cost k 1+cost k 3
  have scale (k : Pinned B.G) : 12*loss B.G δ k=(count k:ℝ) := initial_charge D _ _ _ k
  have atLeg (k : Pinned B.G) (j : Fin 4) : cost k j=siteDist (k.val u) (k.val (P.neighbor j)) := price_arm D k _
  have main : cost f 0=3 := (atLeg f 0).trans pair.price_three
  obtain ⟨z1,z3⟩ := commonZero f slack main
  have cf : count f=12 := by change 4*cost f 0+price f ((ports D).edge 1)+price f ((ports D).edge 3)=12; rw [main,z1,z3]
  have paidF : loss B.G δ f=pinnedCost B.c f-terminalCeiling B.G B.c := by
    have h := scale f
    rw [cf] at h
    norm_num at h
    linarith only [h,slack]
  obtain ⟨fg,full⟩ := saturated_geodesics B.G B.c δ F valid sat caps f paidF
  have le0 := full (P.edge 0) (by change 0<(cost f 0:ℝ)/2; rw [main]; norm_num)
  have distinct (i j : Fin 4) (ne : i≠j) : P.edge i≠P.edge j := (D.arm.injective.comp slot_bijective.1).ne ne
  have live : 0<load F (P.edge 0) := by
    let i := D.arm (slot 0)
    have h1 : i ≠ D.arm (slot 1) := distinct 0 1 (by decide)
    have h3 : i ≠ D.arm (slot 3) := distinct 0 3 (by decide)
    change load F (P.edge 0) = (B.c (P.edge 0):ℝ)-initialReduction D _ _ _ i at le0
    rw [B.one] at le0
    norm_num [initialReduction,shave,h1,h3,i] at le0
    linarith
  have gg := (saturated_geodesics B.G B.c δ F valid sat caps g paid).1
  obtain ⟨path,turn⟩ := stock_prefix_turn D B.one f g pair arm sb F sat live fg gg
  change siteDist (natural s) (g.val u)+cost g 0+siteDist (g.val (P.neighbor 0)) (natural t)=4 at path
  change min (cost g 1) (cost g 3) ≤ siteDist (natural s) (g.val u) at turn
  have central (j : Fin 4) (ne : j≠2) (eq : g=SaturatedCenter.pin B.G) : cost g j=0 := by
    rw [atLeg,eq,SaturatedCenter.pin_ordinary D.ordinary,SaturatedCenter.pin_ordinary (ordinary j ne)]
    rfl
  by_cases eq : g=SaturatedCenter.pin B.G
  · exact ⟨central 1 (by decide) eq,central 3 (by decide) eq⟩
  have gap := B.price_gap g eq
  have bound (j : Fin 4) : cost g j≤4 := small_price g (P.edge j)
  have lt : count g<24 := by
    dsimp only [count]
    have := bound 0
    have := bound 1
    have := bound 3
    omega
  have scaled := scale g
  change loss B.G δ g = _ at paid
  have short : pinnedCost B.c g<terminalCeiling B.G B.c+2 := by
    have r : (count g:ℝ)<24 := by exact_mod_cast lt
    linarith
  obtain ⟨T,val⟩ := pinnedCost_integer_of_euler B.c (fun v h => by rw [B.normal.2 v h]; decide) g
  let Q := ∑ t, degree B.G B.c (B.G.terminal t)
  have q : terminalCeiling B.G B.c=(Q : ℝ) := by simp [Q,terminalCeiling]
  have gs : pinnedCost B.c g=terminalCeiling B.G B.c+1 := by
    rw [val,q] at gap short ⊢
    have a : Q+1≤T := by exact_mod_cast gap
    have b : T<Q+2 := by exact_mod_cast short
    exact_mod_cast (show T=Q+1 by omega)
  have equal : count g=12 := by exact_mod_cast (show (count g:ℝ)=12 by linarith)
  have ord (j : Fin 4) (ne : j≠2) : IsOrdinaryEdge B.G (P.edge j) := ordinary_arm B D _ (ordinary j ne)
  obtain ⟨_,cases⟩ := initial_rows dual D (slot 0) (slot 1) (slot 3) (by decide) (by decide) (by decide)
    (ord 0 (by decide)) (ord 1 (by decide)) (ord 3 (by decide))
    commonZero g gs
  rcases cases equal with ⟨_,a,b⟩|⟨a,bc⟩
  · exact ⟨a,b⟩
  change cost g 0=2 at a
  change cost g 1+cost g 3=4 at bc
  have b1 := B.price_at_most_three dual g gs _ (ord 1 (by decide))
  have b3 := B.price_at_most_three dual g gs _ (ord 3 (by decide))
  change cost g 1≤3 at b1
  change cost g 3≤3 at b3
  simp only [atLeg] at a bc path b1 b3 turn
  obtain ⟨nc,small⟩ := initial_meet_budget pair _ _ _ _ a path bc b1 b3 turn
  let h := pinMeet f g
  have non : h≠SaturatedCenter.pin B.G := by
    intro e
    rcases nc with l|r
    · exact l (show h.val u=.center from e ▸ SaturatedCenter.pin_ordinary D.ordinary)
    · exact r (show h.val (P.neighbor 0)=.center from e ▸ SaturatedCenter.pin_ordinary (ordinary 0 (by decide)))
  have cheap : count h<12 := by
    change 4*cost h 0+cost h 1+cost h 3<12
    simp only [atLeg]
    change 4*siteDist (meet (f.val u) (g.val u)) (meet (f.val (P.neighbor 0)) (g.val (P.neighbor 0)))+
      siteDist (meet (f.val u) (g.val u)) (meet (f.val (P.neighbor 1)) (g.val (P.neighbor 1)))+
      siteDist (meet (f.val u) (g.val u)) (meet (f.val (P.neighbor 3)) (g.val (P.neighbor 3)))<12
    simpa only [P,zero1,zero3,pair.natural_end] using small
  have nn k : 0≤(B.c k:ℝ)-δ k := by
    have nnLoad : 0≤load F k := by
      unfold load
      apply List.sum_nonneg
      intro a ha
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
      split <;> first | exact valid.1 z hz | exact le_rfl
    exact nnLoad.trans (caps k)
  have restored (k : Pinned B.G) : fee (fun e => (B.c e:ℝ)-δ e) k=pinnedCost B.c k-loss B.G δ k := by
    simp [fee,pinnedCost,dualCost,loss,mul_sub,Finset.sum_sub_distrib]
  have tight := (saturated_meet B.G B.c δ F valid sat caps nn f g
    (by rw [restored]; linarith only [paidF]) (by rw [restored]; linarith only [paid]) h (.inr rfl)).1
  rw [restored] at tight
  have smallReal : (count h:ℝ)<12 := by exact_mod_cast cheap
  exfalso
  linarith only [smallReal,scale h,tight,B.price_gap h non]

end Multiflow.DoubleClique.Island.PriceThree

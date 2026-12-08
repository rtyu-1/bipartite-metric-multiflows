import Multiflow.Center.SplitPrices.DoubleCliquePriceFourPrefixes
import Multiflow.Center.SplitPrices.DoubleCliquePriceThreeTurnKinds
import Multiflow.Center.SplitPrices.DoubleCliquePriceThreeNaturalGate

/-! Prefix prices of a three-edge under a second pin tight on the same
physical route. Its positive side turns are drawn from the original stock. -/
namespace Multiflow.DoubleClique.Island.PriceThree
open CenterSplit
open PriceFour (price rooted_prefix_prices)
open private incident from Multiflow.Existence.Reductions.DoubleCliqueNaturalReductionParallel
open private positive_use from Multiflow.Existence.Reassembly.DoubleCliquePortGeometryArm
open private other_used from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourPorts
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {u : Fin G.nV}

theorem route_prefix {e : Fin G.nE} {w} (edge : G.Joins e u w) (f g : Pinned G) {s t : Terminal n m}
    (pair : RootPair (f.val u) (f.val w) s t) (p : Route G) (used : p.uses e=true)
    (strong : dist p.src p.dst=2) (fg : pathLength (lengthOf f.val) p=dist p.src p.dst)
    (gg : pathLength (lengthOf g.val) p=dist p.src p.dst) :
    siteDist (natural s) (g.val u) + price g e + siteDist (g.val w) (natural t) = 4 ∧
    ∀ j, j ≠ e → ((G.edge j).1=u ∨ (G.edge j).2=u) → p.uses j=true →
      price g j ≤ siteDist (natural s) (g.val u) := by
  rcases rooted_traversal f edge pair p used strong fg with h|h
  · obtain ⟨head,tail,shape,pre,post,src,dst,_,_⟩ := h
    have K := rooted_prefix_prices g p e s t pair.root_dist src dst head tail shape pre edge post gg
    exact ⟨K.1,K.2.1⟩
  · obtain ⟨head,tail,shape,pre,post,src,dst,_,_⟩ := h
    have ts : dist t s=2 := by simpa [src,dst] using strong
    have back : G.Joins e w u := edge.elim Or.inr Or.inl
    obtain ⟨sum,_,side⟩ := rooted_prefix_prices g p e t s ts src dst head tail shape pre back post gg
    rw [siteDist_symm (natural t),siteDist_symm (g.val u)] at sum
    rw [siteDist_symm (g.val u)] at side
    exact ⟨by omega,side⟩

/-- A physical three-edge traversal at this natural endpoint has to turn
through one of the two side ports. The guard ends at the other color. -/
theorem main_side (D : FourFork G c u) (one : ∀ e,c e=1) (f : Pinned G)
    {s t b : Terminal n m} (pair : RootPair (f.val u) (f.val ((ports D).neighbor 0)) s t)
    (arm : (ports D).neighbor 2 = G.terminal b) (sb : dist s b=1) (p : Route G)
    (used : p.uses ((ports D).edge 0)=true) (strong : dist p.src p.dst=2)
    (geo : pathLength (lengthOf f.val) p=dist p.src p.dst) :
    p.uses ((ports D).edge 1)=true ∨ p.uses ((ports D).edge 3)=true := by
  obtain ⟨j,ne,hit⟩ := other_used D one p 0 used
  have cannot : j ≠ 2 := by
    rintro rfl
    have roots := rooted_turn_kinds D f pair arm sb p p used hit strong strong geo p.src p.src (.inl rfl) (.inl rfl)
    have self (a : Terminal n m) : dist a a=0 := by cases a <;> simp [dist]
    rw [self] at roots
    contradiction
  fin_cases j <;> simp_all

theorem stock_prefix_turn (D : FourFork G c u) (one : ∀ e,c e=1) (f g : Pinned G)
    {s t b : Terminal n m} (pair : RootPair (f.val u) (f.val ((ports D).neighbor 0)) s t)
    (arm : (ports D).neighbor 2=G.terminal b) (sb : dist s b=1) (F : Stock G)
    (sat : SaturatedPairing G c F) (positive : 0<load F ((ports D).edge 0))
    (fg : ∀ z∈F,0<z.2 → pathLength (lengthOf f.val) z.1=dist z.1.src z.1.dst)
    (gg : ∀ z∈F,0<z.2 → pathLength (lengthOf g.val) z.1=dist z.1.src z.1.dst) :
    siteDist (natural s) (g.val u) + price g ((ports D).edge 0) +
      siteDist (g.val ((ports D).neighbor 0)) (natural t)=4 ∧
    min (price g ((ports D).edge 1)) (price g ((ports D).edge 3)) ≤ siteDist (natural s) (g.val u) := by
  obtain ⟨p,a,hz,hp,used⟩ := positive_use F _ positive
  have strong := sat.2 _ hz hp
  obtain ⟨sum,side⟩ := route_prefix ((ports D).joins 0) f g pair p used strong (fg _ hz hp) (gg _ hz hp)
  have bound (j : Fin 4) (ne : j≠0) (hit : p.uses ((ports D).edge j)=true) :=
    side _ ((D.arm.injective.comp slot_bijective.1).ne ne) (incident ((ports D).joins j)) hit
  rcases main_side D one f pair arm sb p used strong (fg _ hz hp) with l|r
  · exact ⟨sum,(min_le_left ..).trans (bound 1 (by decide) l)⟩
  · exact ⟨sum,(min_le_right ..).trans (bound 3 (by decide) r)⟩

end Multiflow.DoubleClique.Island.PriceThree

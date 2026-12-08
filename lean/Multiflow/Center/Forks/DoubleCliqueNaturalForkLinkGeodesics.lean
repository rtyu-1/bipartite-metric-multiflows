import Multiflow.Center.Forks.DoubleCliqueNaturalForkLinkTraffic
import Multiflow.Center.Forks.DoubleCliqueNaturalForkIntervals
import Multiflow.Center.SplitPrices.DoubleCliquePriceThreeCrossSwap

/-! If the realized crossing load equals the restoring capacity, every
positive through-route is geodesic through the two critical site labels
in the order of its physical visit to the fork. -/
namespace Multiflow.DoubleClique.Island.NaturalFork
open CenterSplit SplitMetric
open Multiflow.SplitLoss.Physical (left right)
open private d_triangle d_nonneg d_symm from Multiflow.Model.TerminalMetrics.DoubleCliqueSplitMetric
open private use_iff from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourLocked
open private equal_on from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourMarginals
open private bill_reward from Multiflow.Center.Configuration.DoubleCliqueCenterSplitRaw
open private crosses two_fees link_fee routeCharge invoice_bound stock_charge_le from
  Multiflow.Center.Forks.DoubleCliqueNaturalForkLinkTraffic
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

private theorem turn_le_charge (D : FourFork G c v) (h : Pinned G) (q : Fin 2 → Site n m)
    (p : Route G) (i j : Fin 4) (ij : i ≠ j)
    (T : Through (P := ports D) (s := G.terminal p.src) (t := G.terminal p.dst) p.steps i j) :
    d (natural p.src) (q (slot i).1) + d (q (slot i).1) (q (slot j).1) +
      d (q (slot j).1) (natural p.dst) ≤ routeCharge D h q p := by
  let P := ports D
  let L := atPorts D h
  let mask (k) := p.uses (P.edge k)
  let fee (k) := d (q (slot k).1) (L k)
  have hits := use_iff (D.arm.injective.comp slot_bijective.1) p T
  have hi : mask i = true := (hits i).mpr (Or.inl rfl)
  have hj : mask j = true := (hits j).mpr (Or.inr rfl)
  have used := two_fees mask fee (fun _ => d_nonneg ..) i j ij hi hj
  have order : ∀ i j : Fin 4, i ≠ j →
      (∃ k, left k = i ∧ right k = j) ∨ (∃ k, left k = j ∧ right k = i) := by decide +kernel
  have bridge : d (q (slot i).1) (q (slot j).1) ≤ crosses mask * d (q 0) (q 1) := by
    rcases order i j ij with ⟨k,ki,kj⟩|⟨k,kj,ki⟩
    · simpa only [ki,kj] using link_fee mask q k (ki ▸ hi) (kj ▸ hj)
    · rw [d_symm (q (slot i).1) (q (slot j).1)]
      simpa only [ki,kj] using link_fee mask q k (kj ▸ hj) (ki ▸ hi)
  have ext := PriceThree.through_exterior D h p T
  change d (natural p.src) (L i) + d (natural p.dst) (L j) ≤ exteriorLength P h.val p at ext
  have a := d_triangle (natural p.src) (L i) (q (slot i).1)
  have b := d_triangle (natural p.dst) (L j) (q (slot j).1)
  rw [d_symm (L i) (q (slot i).1)] at a
  rw [d_symm (L j) (q (slot j).1),d_symm (natural p.dst) (q (slot j).1)] at b
  change _ ≤ exteriorLength P h.val p + (∑ k, (if mask k then (1:ℝ) else 0)*fee k) + crosses mask*d (q 0) (q 1)
  dsimp only [fee] at used ⊢
  linarith only [used,bridge,ext,a,b]

/-- At a critical link whose capacity is attained by the traffic of a
tight stock, both site labels lie in order on every positive through-route. -/
theorem CriticalLink.through_interval {D : FourFork G c v} {f : Pinned G} {s : Terminal n m}
    (E : CriticalLink D f s) (one : ∀ e, c e = 1) (F : Stock G) (feas : Feasible G c F)
    (tight : value F = pinnedCost c f) (sharp : (E.capacity : ℝ) = crossingLoad D F)
    (z : Route G × ℝ) (hz : z ∈ F) (pos : 0 < z.2) (i j : Fin 4) (ij : i ≠ j)
    (T : Through (P := ports D) (s := G.terminal z.1.src) (t := G.terminal z.1.dst) z.1.steps i j) :
    LinkInterval (E.sites (slot i).1) (E.sites (slot j).1) z.1.src z.1.dst := by
  have paid : bill F (routeCharge D E.exterior E.sites) ≤ bill F (fun p => 2*(dist p.src p.dst : ℝ)) := by
    have cost := stock_charge_le D one F feas E.exterior E.sites
    rwa [← sharp,E.sharp,← tight,← bill_reward] at cost
  have eq := equal_on F feas.1 (fun p => 2*(dist p.src p.dst : ℝ)) (routeCharge D E.exterior E.sites)
    (fun p _ _ => invoice_bound D one E.exterior E.sites p.1) paid z hz pos
  have bound := (turn_le_charge D E.exterior E.sites z.1 i j ij T).trans_eq eq.symm
  let x := E.sites (slot i).1
  let y := E.sites (slot j).1
  dsimp only [d] at bound
  have ub : siteDist (natural z.1.src) x + siteDist x y + siteDist y (natural z.1.dst) ≤ 2*dist z.1.src z.1.dst := by
    exact_mod_cast bound
  have a := siteDist_triangle (natural z.1.src) x y
  have b := siteDist_triangle (natural z.1.src) y (natural z.1.dst)
  rw [natural_distance] at b
  exact ub.antisymm (by omega)

end Multiflow.DoubleClique.Island.NaturalFork

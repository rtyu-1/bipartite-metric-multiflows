import Multiflow.Center.Forks.DoubleCliqueNaturalForkForcedTurn
import Multiflow.Center.Forks.DoubleCliqueNaturalForkSubdivision
import Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourCharges
import Multiflow.Center.ExteriorLabels.DoubleCliqueExteriorNameSupport

/-! A pair of arms used in lockstep can be split off. This applies when
three arms have positive price and one of their neighbor labels lies off
every geodesic from the natural root to the opposite bank. -/
namespace Multiflow.DoubleClique.Island.NaturalFork
open Finset CenterSplit SplitMetric
open private perm_pair from Multiflow.Center.ExteriorLabels.DoubleCliqueExteriorNameSupport
open private voucher route from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourLocked
open private stock_bound from Multiflow.Center.Configuration.DoubleCliqueArmedSplitThird
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

theorem single_of_lockstep (D : FourFork G c v) (one : ∀ e, c e=1)
    (dual : ∀ H : Network n m, PinnedDuality H) (f : Pinned G) (F : Stock G)
    (valid : Feasible G c F) (tight : value F=pinnedCost c f)
    (i j : Fin 4) (ne : i≠j)
    (lock : ∀ z∈F, 0<z.2 → (z.1.uses ((ports D).edge i)=true ↔ z.1.uses ((ports D).edge j)=true)) :
    SingleSplittableFork G c v := by
  classical
  obtain ⟨σ,hi,hj⟩ := perm_pair ((0,false) : FourPorts) (0,true) (slot i) (slot j)
    (by decide) (slot_bijective.1.ne ne)
  let A := D.permuted σ
  let P := ports A
  have same (z) (h : z∈F) (pos : 0<z.2) : z.1.uses (P.edge 0)=true ↔ z.1.uses (P.edge 1)=true := by
    change z.1.uses (D.arm (σ (0,false)))=true ↔ z.1.uses (D.arm (σ (0,true)))=true
    rw [hi,hj]
    exact lock z h pos
  apply single_of_child_prices (A.permuted (Equiv.refl _)) dual f
  intro p
  let g := extension A (Equiv.refl _) p
  let L := atPorts A g
  have low := stock_bound F (voucher P g) valid.1 (fun z h pos => route A one g z.1 (same z h pos))
  have nn (e) : 0 ≤ voucher P g e := by
    unfold voucher toll
    split_ifs <;> dsimp only [d] <;> positivity
  have le : (∑ e, voucher P g e * load F e) ≤ ∑ e, voucher P g e * (c e : ℝ) :=
    sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (valid.2 e) (nn e)
  have cost : (∑ e, voucher P g e * (c e : ℝ)) =
      outsideCharge A g + d (L 0) (L 1) + d (L 2) (L 3) := by
    simp only [voucher,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true,one,Nat.cast_one,mul_one]
    unfold outsideCharge
    simp only [one,Nat.cast_one,one_mul]
    rfl
  have eq := shortcut_total A p
  change outsideCharge A g + d (L 0) (L 1) + d (L 2) (L 3) = _ at eq
  linarith only [tight,low,le,cost,eq]

/-- If only one arm can have zero price, an exceptional neighbor on any
of the other three forces a lossless physical split at the natural site. -/
theorem singleSplittableFork_of_exceptional (D : FourFork G c v) (one : ∀ e, c e=1)
    (dual : ∀ H : Network n m, PinnedDuality H) (f : Pinned G) (minim : f∈minimizers G c)
    (s : Terminal n m) (here : f.val v=natural s) (blocked spare : Fin 4) (ne : blocked ≠ spare)
    (positive : ∀ k, k≠spare → 0<lengthOf f.val ((ports D).edge k))
    (exceptional : ¬ ∃ t, OppositeLeg s t (f.val ((ports D).neighbor blocked))) :
    SingleSplittableFork G c v := by
  obtain ⟨_,_,F,best,_⟩ := all_minimizers_price c (dual G)
  have price := tight_at_minimizer c (dual G) best minim
  obtain ⟨_,_,lock⟩ := forced_pair D one f s here blocked spare ne positive exceptional F best.1 price
  exact single_of_lockstep D one dual f F best.1 price blocked spare ne lock

end Multiflow.DoubleClique.Island.NaturalFork

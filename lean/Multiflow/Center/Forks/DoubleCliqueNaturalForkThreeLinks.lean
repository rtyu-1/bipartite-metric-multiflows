import Multiflow.Center.Forks.DoubleCliqueNaturalForkLinkTraffic
import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorRows

/-! Evaluate the three critical capacities against a single original
optimal stock. Each turn crosses exactly two of the three pairings. -/
namespace Multiflow.DoubleClique.Island.NaturalFork
open CenterSplit ExteriorPrice PriceFour.Mixed
open private real_shape measure_port from Multiflow.Center.SplitPrices.DoubleCliqueOriginalPriceFourMarginals
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

private def turn (a b c d : Bool) : ℕ := if (a || b) && (c || d) then 1 else 0

private theorem count (x : Mask) (h : shape x) :
    turn (x 0) (x 1) (x 2) (x 3) + turn (x 0) (x 2) (x 1) (x 3) +
      turn (x 0) (x 3) (x 2) (x 1) =
        (if x 0 then 1 else 0) + (if x 1 then 1 else 0) +
        (if x 2 then 1 else 0) + (if x 3 then 1 else 0) := by
  revert x
  unfold shape turn
  decide +kernel

/-- Every original route pays exactly as many of the three crossing
charges as the number of physical arms that it uses. -/
theorem crossing_sum (D : FourFork G c v) (one : ∀ e, c e=1) (F : Stock G) :
    (∑ k : Fin 3, crossingLoad (D.permuted (pairing k)) F) =
      ∑ i : Fin 4, load F ((ports D).edge i) := by
  let P := ports D
  have row (p : Route G) :
      crossingFlag (D.permuted (pairing 0)) p + crossingFlag (D.permuted (pairing 1)) p +
        crossingFlag (D.permuted (pairing 2)) p = single (mark P p) 0 + single (mark P p) 1 +
          single (mark P p) 2 + single (mark P p) 3 := by
    let x := mark P p
    have h := congrArg (fun a : ℕ => (a : ℝ)) (count x (real_shape D one p))
    simp only [Nat.cast_add,turn,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] at h
    exact h
  have h := congrArg (bill F) (funext row)
  simpa only [Fin.sum_univ_three,Fin.sum_univ_four,crossingLoad,bill_add,measure_port,P] using h

/-- The sum of the three exact restoring capacities is at most four. -/
theorem critical_sum_le_four (D : FourFork G c v) (one : ∀ e, c e=1)
    (f : Pinned G) (s : Terminal n m) (E : (k : Fin 3) → CriticalLink (D.permuted (pairing k)) f s)
    (F : Stock G) (valid : Feasible G c F) (tight : value F=pinnedCost c f) :
    (∑ k, (E k).capacity) ≤ 4 := by
  have lower : (∑ k, ((E k).capacity : ℝ)) ≤ ∑ k, crossingLoad (D.permuted (pairing k)) F :=
    Finset.sum_le_sum fun k _ => (E k).capacity_le_crossingLoad one F valid tight
  rw [crossing_sum D one] at lower
  have bound : (∑ i : Fin 4, load F ((ports D).edge i)) ≤ ∑ _i : Fin 4, (1:ℝ) :=
    Finset.sum_le_sum fun i _ => by simpa only [one,Nat.cast_one] using valid.2 ((ports D).edge i)
  have h : (∑ k, ((E k).capacity : ℝ)) ≤ 4 := by simpa using lower.trans bound
  exact_mod_cast h

theorem two_unit_links (D : FourFork G c v) (one : ∀ e, c e=1)
    (f : Pinned G) (s : Terminal n m) (E : (k : Fin 3) → CriticalLink (D.permuted (pairing k)) f s)
    (F : Stock G) (valid : Feasible G c F) (tight : value F=pinnedCost c f) :
    ∃ i j : Fin 3, i≠j ∧ (E i).capacity=1 ∧ (E j).capacity=1 := by
  have bound := critical_sum_le_four D one f s E F valid tight
  rw [Fin.sum_univ_three] at bound
  rcases (E 0).cases with h|h <;> rcases (E 1).cases with j|j <;> rcases (E 2).cases with k|k <;>
    first | exact ⟨0,1,by decide,h,j⟩ | exact ⟨0,2,by decide,h,k⟩ | exact ⟨1,2,by decide,j,k⟩ | omega

/-- When the sum reaches four, every arm is full and all three exact
restoring capacities equal their actual crossing loads in every optimum. -/
theorem loads_of_critical_sum_four (D : FourFork G c v) (one : ∀ e, c e=1)
    (f : Pinned G) (s : Terminal n m) (E : (k : Fin 3) → CriticalLink (D.permuted (pairing k)) f s)
    (saturated : (∑ k, (E k).capacity)=4) (F : Stock G) (valid : Feasible G c F)
    (tight : value F=pinnedCost c f) :
    (∀ k, ((E k).capacity : ℝ) = crossingLoad (D.permuted (pairing k)) F) ∧
      ∀ i, load F ((ports D).edge i)=1 := by
  have critical (k : Fin 3) := (E k).capacity_le_crossingLoad one F valid tight
  have arms (i : Fin 4) : load F ((ports D).edge i) ≤ (1:ℝ) := by
    simpa only [one,Nat.cast_one] using valid.2 ((ports D).edge i)
  have counted := crossing_sum D one F
  have a := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => critical i)
  have b := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => arms i)
  have start : (∑ k, ((E k).capacity : ℝ)) = 4 := by exact_mod_cast saturated
  have finish : (∑ _ : Fin 4, (1:ℝ)) = 4 := by simp
  constructor
  · apply fun k => (Finset.sum_eq_sum_iff_of_le (fun i _ => critical i)).mp ?_ k (Finset.mem_univ _)
    linarith only [start,finish,counted,a,b]
  · apply fun k => (Finset.sum_eq_sum_iff_of_le (fun i _ => arms i)).mp ?_ k (Finset.mem_univ _)
    linarith only [start,finish,counted,a,b]

end Multiflow.DoubleClique.Island.NaturalFork

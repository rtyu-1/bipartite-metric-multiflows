import Multiflow.Algorithm.UnitReduction.DoubleCliqueSmallPartScan

/-! Lossless four-port scans remain available after earlier vertices have
been eliminated and retained as isolated IDs. The only degree needed away
from the selected fork is parity. -/
namespace Multiflow.DoubleClique.Island.TwoSide.SmallPartScan

open CenterSplit EdgePriceQuery ForkValueScan
open private optimal_price split_upper from Multiflow.Existence.Reassembly.DoubleCliqueTwoSideIntegral

variable {r : Nat} {G : Network 2 r} {c : Fin G.nE → Nat} {v : Fin G.nV}

private theorem child_even (P : FourFork G c v) (even : InnerEuler G c) :
    InnerEuler P.network P.capacity := by
  intro u ordinary
  change Even (degree P.asRows.network P.asRows.capacity u)
  rw [P.asRows.degree_preserved]
  apply even
  intro t eq
  apply ordinary t
  have lifts := eq.trans (P.asRows.expansion.terminal t).symm
  exact (Fintype.equivFin (ForkRows.Survivor v)).symm.injective (Subtype.ext lifts)

theorem euler_scan (hr : 0 < r) (W : (H : Network 2 r) → (Fin H.nE → Nat) → Nat)
    (exactW : ∀ H, ExactValue H (W H)) (D : FourFork G c v)
    (one : ∀ e, c e = 1) (even : InnerEuler G c) :
    ∃ i, queryScan W (W G c) D = some i := by
  have dual (H : Network 2 r) := pinned_minmax H (by decide) hr
  obtain ⟨F,f,z,best,vF,pF,parity⟩ := optimal_price G c (dual G) even
  let A := D.permuted (Equiv.refl _)
  let B := D.permuted uncross
  let C := D.permuted outsidePair
  have childCost (P : FourFork G c v) :
      ∃ (J : Stock P.network) (g : Pinned P.network) (a : ℕ), Optimal P.network P.capacity J ∧
        value J = (a : ℝ) ∧ pinnedCost P.capacity g = (a : ℝ) ∧ a % 2 = z % 2 := by
    obtain ⟨J,g,a,opt,vee,bill,par⟩ := optimal_price P.network P.capacity (dual _) (child_even P even)
    exact ⟨J,g,a,opt,vee,bill,par.trans ((congrArg (· % 2) P.blueDegree_split).trans parity.symm)⟩
  obtain ⟨J,g,a,oj,vj,pg,ap⟩ := childCost A
  obtain ⟨K,h,b,ok,vk,ph,bp⟩ := childCost B
  obtain ⟨L,j,d,ol,vl,pj,dp⟩ := childCost C
  have lo := three_child_costs D one F best.1 1 le_rfl
    (fun i => by simpa only [one,Nat.cast_one] using best.1.2 (D.arm i)) g h j
  change 3*value F ≤ pinnedCost A.capacity g + pinnedCost B.capacity h + pinnedCost C.capacity j + 4*1 at lo
  rw [vF,pg,ph,pj] at lo
  have total : 3*z ≤ a+b+d+4 := by exact_mod_cast lo
  have readout {H : Network 2 r} {cap} {T : Stock H} (opt : Optimal H cap T) :
      (W H cap : ℝ) = 2*value T := by
    obtain ⟨p,hp,read⟩ := exactW H cap
    rw [read,bill_cast,tight_at_minimizer cap (dual H) opt hp]
  cases found : queryScan W (W G c) D with
  | some i => exact ⟨i,rfl⟩
  | none =>
    rw [queryScan_eq W exactW] at found
    have no := (scan_none_iff W exactW D).mp found
    have loss (P : FourFork G c v) {T : Stock P.network} (opt : Optimal P.network P.capacity T)
        (lt : W P.network P.capacity < W G c) : value T < value F := by
      have lt' : (W P.network P.capacity : ℝ) < W G c := by exact_mod_cast lt
      rw [readout opt,readout best] at lt'
      linarith
    have x := loss A oj (no (Equiv.refl _))
    have y := loss B ok (no uncross)
    have w := loss C ol (no outsidePair)
    rw [vF,vj] at x
    rw [vF,vk] at y
    rw [vF,vl] at w
    have ax : a < z := by exact_mod_cast x
    have bx : b < z := by exact_mod_cast y
    have dx : d < z := by exact_mod_cast w
    omega

end Multiflow.DoubleClique.Island.TwoSide.SmallPartScan

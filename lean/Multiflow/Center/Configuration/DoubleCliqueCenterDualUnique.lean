import Multiflow.Center.Matchings.DoubleCliqueSaturatedCenterShaving

/-! The unique pinned center certifies uniqueness among all optimal
edge lengths, including lengths formed by averaging different maps. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island
noncomputable section
open scoped Classical
open private length_le_two from Multiflow.Algorithm.PathRecovery.DoubleCliqueCornerPackets
variable {n m : ℕ}

theorem CenterCase.dual_unique (B : CenterCase n m centerOrigin)
    (dual : PinnedDuality B.G) (l : Fin B.G.nE → ℝ) (adm : Admissible B.G l)
    (tight : dualCost B.G B.c l = terminalCeiling B.G B.c) :
    l = lengthOf (SaturatedCenter.pin B.G).val := by
  classical
  let p := SaturatedCenter.pin B.G
  obtain ⟨J,feas,sat⟩ := B.saturated
  have top : pinnedCost B.c p = terminalCeiling B.G B.c :=
    (SaturatedCenter.pin_minimum J feas sat).2
  have lower (e : Fin B.G.nE) : lengthOf p.val e ≤ l e := by
    let C (j : Fin B.G.nE) : ℝ := (B.c j : ℝ) + if j=e then 1/2 else 0
    have pos (j) : 0 ≤ C j := by
      by_cases h : j=e <;> simp [C,h,B.one] <;> norm_num
    have add (k : Fin B.G.nE → ℝ) :
        ∑ j, k j * C j = dualCost B.G B.c k + k e / 2 := by
      simp [C,dualCost,mul_add,Finset.sum_add_distrib,mul_ite] <;> ring
    obtain ⟨F,g,nn,cap,eq⟩ := dual C pos
    rw [add] at eq
    have hi := realWeakDuality l adm F nn C cap
    rw [add,tight] at hi
    change value F = pinnedCost B.c g + lengthOf g.val e / 2 at eq
    by_cases same : g=p
    · rw [same,top] at eq
      linarith
    · have gap := B.price_gap g same
      have gn := (pinned_admissible g.val g.property).1 e
      have pn := length_le_two (H := B.G) p.val e
      linarith
  have costs : (∑ e, lengthOf p.val e) = ∑ e, l e := by
    change dualCost B.G B.c (lengthOf p.val) = _ at top
    simpa only [dualCost,B.one,Nat.cast_one,mul_one] using top.trans tight.symm
  have all := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun e _ => lower e)).mp costs
  exact funext (fun e => (all e (Finset.mem_univ e)).symm)

end
end Multiflow.DoubleClique.Island

import Multiflow.Center.TerminalArms.DoubleCliqueNaturalArmSpectrum
import Multiflow.Center.TerminalArms.DoubleCliqueArmCornerFeasible
import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorTwoCornerSound
import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorTwoCornerTransfer

/-! The half-capacity corner common to AAA and AAB. Only the barriers
at the two kept ports enter the proof. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.ExteriorPrice
open SingleArm JointCheck
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v : Fin B.G.nV} {D : FourFork B.G B.c v}
  {s : Terminal n m}

private theorem two_kept_sum (g : Fin 3 → ℤ) (i j k : Fin 3) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    (∑ h, if h = k then 0 else g h) = g i + g j := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first | contradiction | (simp [Fin.sum_univ_three] <;> omega)

/-- Restoring a trial row at any site covers the corner price. Each of
the two kept arms can pay its share of the move from the true root. -/
theorem SingleArm.two_active_corner_rows (S : SingleArm D s) (hn : 3≤n) (hm : 3≤m)
    (dual : ∀ H : Network n m, PinnedDuality H) (c : Terminal n m) (sc : dist s c = 2)
    (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (pi : S.price (barrierRow s c i) = -2) (pj : S.price (barrierRow s c j) = -2)
    (U : Row n m) (z : Site n m) :
    0 ≤ 2*S.price U + (2*(siteDist z (natural s) : ℤ) + ∑ h, if h = k then 0 else (siteDist z (U h) : ℤ)) := by
  have certified := two_corner_check hn hm s c sc (U i,U j,U k)
  unfold TwoCornerCheck at certified
  have bound := S.cornerBound_sound hn hm dual c i j k ij ik jk pi pj 3 U
  have a := siteDist_triangle (natural s) z (U i)
  have b := siteDist_triangle (natural s) z (U j)
  rw [siteDist_symm (natural s) z] at a b
  rw [two_kept_sum _ i j k ij ik jk]
  dsimp only at certified
  omega

/-- Both kept ordinary ports have load at most one half in the same
saturated stock, and the remaining port carries zero load. -/
theorem SingleArm.two_active_corner_stock (S : SingleArm D s) (hn : 3≤n) (hm : 3≤m)
    (dual : ∀ H : Network n m, PinnedDuality H) (c : Terminal n m) (sc : dist s c = 2)
    (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (pi : S.price (barrierRow s c i) = -2) (pj : S.price (barrierRow s c j) = -2) :
    ∃ F : Stock B.G, Feasible B.G B.c F ∧ SaturatedPairing B.G B.c F ∧
      ∀ h, load F (D.arm (port h)) ≤ if h = k then 0 else 1/2 := by
  let keep (h : Fin 3) := decide (h ≠ k)
  obtain ⟨F,valid,sat,caps⟩ := S.half_corner_stock (dual B.G) keep (by
    intro U z
    simpa only [keep,decide_eq_true_eq,ite_not] using S.two_active_corner_rows hn hm dual c sc i j k ij ik jk pi pj U z)
  exact ⟨F,valid,sat,fun h => by simpa only [keep,decide_eq_true_eq,ite_not] using caps h⟩

end Multiflow.DoubleClique.Island.ExteriorPrice

namespace Multiflow.DoubleClique
open Island Island.ExteriorPrice Island.ExteriorPrice.SingleArm
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v : Fin B.G.nV} {D : FourFork B.G B.c v}
  {s : Terminal n m} {S : SingleArm D s}

/-- For AAA any port can be deleted. For AAB the two repeated nominations
can be kept and the exceptional port deleted. -/
theorem NaturalArmWitnesses.same_side_pair_corner_stock (W : NaturalArmWitnesses S)
    (hn : 3≤n) (hm : 3≤m) (dual : ∀ H : Network n m, PinnedDuality H) (c : Terminal n m)
    (sc : dist s c = 2) (k : Fin 3) (others : ∀ i, i ≠ k → W.root i = c) :
    ∃ F : Stock B.G, Feasible B.G B.c F ∧ SaturatedPairing B.G B.c F ∧
      ∀ h, load F (D.arm (port h)) ≤ if h = k then 0 else 1/2 := by
  obtain ⟨ij,ik,jk⟩ := (by decide +kernel : ∀ k : Fin 3, k+1 ≠ k+2 ∧ k+1 ≠ k ∧ k+2 ≠ k) k
  have fee (i : Fin 3) (ne : i ≠ k) : S.price (barrierRow s c i) = -2 := by
    simpa only [others i ne] using W.price i
  exact S.two_active_corner_stock hn hm dual c sc (k+1) (k+2) k ij ik jk (fee _ ik) (fee _ jk)

end Multiflow.DoubleClique

import Multiflow.Center.TerminalArms.DoubleCliqueTwoActiveNeighborBounds
import Multiflow.Center.TerminalArms.DoubleCliqueArmCornerTraffic
import Multiflow.Center.TerminalArms.DoubleCliqueArmDeficitMasses
import Multiflow.Existence.Splitting.SplitLossPhysical

/-! Reindex the four physical ports at a receiving arm and collect symbolic
unordered turn coefficients in shared, left and right port order. -/
variable {centerOrigin : Karzanov.DoubleClique.Island.CenterOrigin}

namespace Karzanov.DoubleClique.Island.ExteriorPrice.NeighborBounds
noncomputable section
open SingleArm CenterSplit PriceFour.Mixed
open Karzanov.SplitLoss.Physical (left right)
variable {n m : ℕ}

def physicalRole (i j : Fin 3) (l : Fin 4) : Fin 4 :=
  if l=0 then 0 else if l=ordinaryPort i then 1 else if l=ordinaryPort j then 2 else 3

theorem physicalRoles : ∀ (i j : Fin 3) (l r : Fin 4), i≠j →
    (physicalRole i j l=physicalRole i j r → l=r) ∧ (physicalRole i j l=0 → l=0) ∧
    (physicalRole i j l=1 → l=ordinaryPort i) := by decide +kernel

theorem physicalPins (t x y : Terminal n m) (i j k : Fin 3) (ij : i≠j) (ik : i≠k)
    (jk : j≠k) (l : Fin 4) :
    fill t (barrierRow t x j) (slot l) = natural (pinPair t x y (physicalRole i j l)).1 ∧
    fill t (barrierRow t y k) (slot l) = natural (pinPair t x y (physicalRole i j l)).2 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first | contradiction | (fin_cases l <;> exact ⟨rfl,rfl⟩)

set_option maxHeartbeats 1600000 in
theorem collect (M : Fin 4 → Fin 4 → ℝ) (rev : ∀ l r,M l r=M r l)
    (u a b h k₀ z : ℝ) (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    ∑ q : Fin 6, M (left q) (right q)*turnTable u a b h k₀ z (physicalRole i j (left q)) (physicalRole i j (right q)) =
    M 0 (ordinaryPort i)*u + M 0 (ordinaryPort j)*a + M 0 (ordinaryPort k)*b +
    M (ordinaryPort i) (ordinaryPort j)*h + M (ordinaryPort i) (ordinaryPort k)*k₀ + M (ordinaryPort j) (ordinaryPort k)*z := by
  have six (f : Fin 6 → ℝ) : ∑ q, f q = f 0+f 1+f 2+f 3+f 4+f 5 := by
    simp [Fin.sum_univ_succ]; ring
  rw [six]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> try contradiction
  · change M 0 1*u + M 2 3*z + M 0 2*a + M 1 3*k₀ + M 0 3*b + M 1 2*h =
      M 0 1*u + M 0 2*a + M 0 3*b + M 1 2*h + M 1 3*k₀ + M 2 3*z
    ring
  · change M 0 1*u + M 2 3*z + M 0 2*b + M 1 3*h + M 0 3*a + M 1 2*k₀ =
      M 0 1*u + M 0 3*a + M 0 2*b + M 1 3*h + M 1 2*k₀ + M 3 2*z
    rw [rev 3 2]
    ring
  · change M 0 1*a + M 2 3*k₀ + M 0 2*u + M 1 3*z + M 0 3*b + M 1 2*h =
      M 0 2*u + M 0 1*a + M 0 3*b + M 2 1*h + M 2 3*k₀ + M 1 3*z
    rw [rev 2 1]
    ring
  · change M 0 1*b + M 2 3*h + M 0 2*u + M 1 3*z + M 0 3*a + M 1 2*k₀ =
      M 0 2*u + M 0 3*a + M 0 1*b + M 2 3*h + M 2 1*k₀ + M 3 1*z
    rw [rev 2 1, rev 3 1]
    ring
  · change M 0 1*a + M 2 3*k₀ + M 0 2*b + M 1 3*h + M 0 3*u + M 1 2*z =
      M 0 3*u + M 0 1*a + M 0 2*b + M 3 1*h + M 3 2*k₀ + M 1 2*z
    rw [rev 3 1, rev 3 2]
    ring
  · change M 0 1*b + M 2 3*h + M 0 2*a + M 1 3*k₀ + M 0 3*u + M 1 2*z =
      M 0 3*u + M 0 2*a + M 0 1*b + M 3 2*h + M 3 1*k₀ + M 2 1*z
    rw [rev 3 2, rev 3 1, rev 2 1]
    ring

theorem mass_symm {G : Network n m} (F : Stock G) (P : Ports G) (l r : Fin 4) :
    mass F P l r=mass F P r l := by
  simp only [mass,double,Bool.and_comm]

/-- Charge a pair of exterior rows against the six actual unordered turn
masses. The local hypothesis is directed and may use named route ends. -/
theorem pair_invoice {B : CenterCase n m centerOrigin} {v : Fin B.G.nV} {E : FourFork B.G B.c v}
    {t : Terminal n m} (T : SingleArm E t) (F : Stock B.G) (U V : Row n m)
    (nn : ∀ a∈F, 0≤a.2) (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (u a b h g z : ℝ)
    (pointwise : ∀ w∈F, 0<w.2 → ∀ l r : Fin 4, l≠r →
      Through (P:=ports E) (s:=B.G.terminal w.1.src) (t:=B.G.terminal w.1.dst) w.1.steps l r →
      4 - (siteDist (natural w.1.src) (fill t U (slot l)) : ℝ) -
        siteDist (natural w.1.dst) (fill t U (slot r)) +
      (4 - (siteDist (natural w.1.src) (fill t V (slot l)) : ℝ) -
        siteDist (natural w.1.dst) (fill t V (slot r))) ≤
        turnTable u a b h g z (physicalRole i j l) (physicalRole i j r)) :
    let M := mass F (ports E)
    T.deficit F U+T.deficit F V ≤ M 0 (ordinaryPort i)*u + M 0 (ordinaryPort j)*a + M 0 (ordinaryPort k)*b +
    M (ordinaryPort i) (ordinaryPort j)*h + M (ordinaryPort i) (ordinaryPort k)*g + M (ordinaryPort j) (ordinaryPort k)*z := by
  let C (x : Fin 6) := turnTable u a b h g z (physicalRole i j (left x)) (physicalRole i j (right x))
  have symm (l r : Fin 4) : turnTable u a b h g z l r=turnTable u a b h g z r l := by
    fin_cases l <;> fin_cases r <;> rfl
  have paid := T.deficit_pair_mass_bound F U V nn C (by
    intro w mem pos l r x e path
    have unequal : left x≠right x := (by decide +kernel : ∀ x : Fin 6,left x≠right x) x
    rcases e with ⟨hl,hr⟩|⟨hl,hr⟩
    · have ne : l≠r := hl ▸ hr ▸ unequal
      exact (pointwise w mem pos l r ne path).trans_eq (by simp only [C,hl,hr])
    · have ne : l≠r := hr ▸ hl ▸ unequal.symm
      exact (pointwise w mem pos l r ne path).trans_eq (by simp only [C,hl,hr]; apply symm))
  exact paid.trans_eq (collect _ (mass_symm F (ports E)) u a b h g z i j k ij ik jk)

end
end Karzanov.DoubleClique.Island.ExteriorPrice.NeighborBounds

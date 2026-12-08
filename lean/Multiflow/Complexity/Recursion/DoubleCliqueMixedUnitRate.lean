import Multiflow.Complexity.Recursion.DoubleCliqueMixedTreeCredit
import Multiflow.Complexity.Recursion.DoubleCliqueGeneratorUnitRate

/-! Convert the certified mixed execution potential to the physical
unit dimension used by the original-input bound. Vertices carried in
the fresh queue are counted even when their incident stock is zero. -/
namespace Multiflow.DoubleClique.Island.MixedTreeCredit
open BridgeTreeCredit BridgeMassOrder GeneratorUnitRate
variable {n m : ℕ} {H : Network n m}

/-- A logarithmic factor evaluated at a fixed multiple of the root
dimension only changes its constant. -/
theorem scaled_log {b x : ℕ} (A : ℕ) (within : b≤x) :
    1+Nat.clog 2 (A*b)≤(1+Nat.clog 2 A)*(1+Nat.clog 2 x) := by
  have h : Nat.clog 2 (A*b)≤Nat.clog 2 A+Nat.clog 2 x := by
    apply (Nat.le_pow_iff_clog_le (by decide : 1<2)).mp
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) A) (within.trans (Nat.le_pow_clog (by decide) x))
  nlinarith only [h,Nat.zero_le (Nat.clog 2 A*Nat.clog 2 x)]

theorem receipt_unit_rate (c : Fin H.nE→ℕ) (unit : ∀j,c j≤1) {K Q C e q w : ℕ}
    (receipt : Receipt K Q (score H c) q w) (queue : q≤dimension H)
    (coeff : K+Q≤C*(1+Nat.clog 2 (dimension H))^e) :
    w≤unitRate C e (dimension H) := by
  let b := score H c
  let B := dimension H
  have size : b+1≤B := by
    have edges : (∑j,c j)≤H.nE := (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => unit j)).trans_eq (by simp)
    have ordinary := ForkTagPotential.mass_le H c
    rw [ForkTagPotential.mass_eq] at ordinary
    dsimp only [b,B,dimension,score]
    omega
  have root := Nat.add_le_add_right (Nat.sqrt_le_sqrt size) 1
  have budgetFit : budget b≤B^3*(B.sqrt+1) :=
    Nat.mul_le_mul (Nat.pow_le_pow_left size 3) root
  have store : q*localPrice b≤B^3*(B.sqrt+1) := by
    have p := Nat.mul_le_mul queue (Nat.mul_le_mul (Nat.pow_le_pow_left size 2) root)
    exact p.trans_eq (by ring)
  calc w ≤ potential K Q b q := bound receipt
       _ = K*budget b+Q*(q*localPrice b) := by unfold potential;ring
       _ ≤ K*(B^3*(B.sqrt+1))+Q*(B^3*(B.sqrt+1)) :=
         Nat.add_le_add (Nat.mul_le_mul_left K budgetFit) (Nat.mul_le_mul_left Q store)
       _ = (K+Q)*(B^3*(B.sqrt+1)) := by ring
       _ ≤ (C*(1+Nat.clog 2 B)^e)*(B^3*(B.sqrt+1)) := Nat.mul_le_mul_right _ coeff
       _ = unitRate C e B := by unfold unitRate;ring

end Multiflow.DoubleClique.Island.MixedTreeCredit

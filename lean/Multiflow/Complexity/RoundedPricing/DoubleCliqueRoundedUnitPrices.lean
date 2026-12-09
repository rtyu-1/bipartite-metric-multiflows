import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedFramePayment

/-! A single price, depending on the root only through its logarithm,
pays the rounded warm scans and connected-component split at every rank. -/
namespace Multiflow.DoubleClique.Island.RoundedRankedWarm
open BridgeTreeCredit
variable {n m : ℕ}

def priceCoefficient :=
  ScopedWarm.priceCoefficient + (5*(100000000128*2048)+56)*40^2*7*7^6

private theorem warm_growth (G : Network n m) {S x : ℕ} (room : 1+G.nV+G.nE≤S) (large : S+20≤x) :
    RoundedPositiveCalls.visitBudget n m S+RoundedPositiveCalls.allowance n m S≤
      (5*(100000000128*2048)+56)*(x^2*(x.sqrt+1)*(1+Nat.clog 2 x)^6) := by
  let M := x^2*(x.sqrt+1)*(1+Nat.clog 2 x)^6
  have pos : 1≤x := by omega
  have scale (s : ℕ) (fits : s≤x) (physical : 1+G.nV+G.nE≤s) :
      RoundedPositiveCalls.allowance n m s≤(100000000128*2048)*M := by
    apply (RoundedPositiveCalls.allowance_physical G s physical).trans
    exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits 2))
      (Nat.add_le_add_right (Nat.sqrt_le_sqrt fits) 1))
      (Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.clog_mono_right 2 fits) 1) 6)).trans_eq (by dsimp only [M]; ring)
  have wide := scale (S+4) (by omega) (by omega)
  have narrow := scale S (by omega) room
  have sq : x^2≤M := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
    (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega)))
  have linear : x≤x^2 := by simpa using Nat.pow_le_pow_right pos (by decide : 1≤2)
  have one : 1≤M := pos.trans (linear.trans sq)
  have s : S≤M := (by omega : S≤x).trans (linear.trans sq)
  have small : (S+1)^2≤M := (Nat.pow_le_pow_left (by omega : S+1≤x) 2).trans sq
  change RoundedPositiveCalls.visitBudget n m S+RoundedPositiveCalls.allowance n m S≤_*M
  unfold RoundedPositiveCalls.visitBudget
  omega

theorem unitPrice_at (G : Network n m) {S b B : ℕ} (room : 1+G.nV+G.nE≤S)
    (size : S+20≤40*(b+1)) (top : b+1≤B) :
    unitPrice n m S≤(priceCoefficient*(1+Nat.clog 2 B)^6)*localPrice b := by
  let x := 40*(b+1)
  have root : x.sqrt+1≤7*((b+1).sqrt+1) := by
    apply Nat.succ_le_of_lt
    apply Nat.sqrt_lt'.2
    calc x ≤ 49*(b+1) := by dsimp [x];omega
         _ < 49*((b+1).sqrt+1)^2 := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_sqrt' _) (by decide)
         _ = (7*((b+1).sqrt+1))^2 := by ring
  have logs : 1+Nat.clog 2 x≤7*(1+Nat.clog 2 B) := by
    have bound : Nat.clog 2 x≤6+Nat.clog 2 B := by
      apply (Nat.le_pow_iff_clog_le (by decide : 1<2)).mp
      rw [pow_add]
      exact Nat.mul_le_mul (by decide : 40≤2^6) (top.trans (Nat.le_pow_clog (by decide) B))
    omega
  have lo : ScopedWarm.priceCoefficient≤priceCoefficient := Nat.le_add_right ..
  have hi : (5*(100000000128*2048)+56)*40^2*7*7^6≤priceCoefficient := Nat.le_add_left ..
  apply max_le
  · exact (ScopedWarm.price_at size top).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul lo
      (Nat.pow_le_pow_right (by omega) (by decide : 4≤6))))
  · apply (warm_growth G room size).trans
    have h := Nat.mul_le_mul_left (5*(100000000128*2048)+56)
      (Nat.mul_le_mul (Nat.mul_le_mul_left (x^2) root) (Nat.pow_le_pow_left logs 6))
    apply h.trans
    apply le_trans _ (Nat.mul_le_mul_right (localPrice b) (Nat.mul_le_mul_right _ hi))
    apply le_of_eq
    dsimp only [x,localPrice]
    ring

end Multiflow.DoubleClique.Island.RoundedRankedWarm

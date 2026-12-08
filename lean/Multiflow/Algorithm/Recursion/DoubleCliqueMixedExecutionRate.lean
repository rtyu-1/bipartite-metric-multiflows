import Multiflow.Complexity.Arithmetic.DoubleCliqueCompressedEmptyProjection
import Multiflow.Complexity.Recursion.DoubleCliqueMixedWarmPayment

/-! A single pair of root prices pays the physical warm phases, the
projected empty-cut leaves, the frozen leaves, and the recursive bridge
calls at every score. All numerical coefficients are independent of
the graph and of its two terminal arities. -/
namespace Multiflow.DoubleClique.Island.MixedExecutionRate
open BridgeTreeCredit MixedTreeCredit

private def scalarCoefficient (C : ℕ) := 1280000000*(C+1)^3*(1+Nat.clog 2 (C+1))^4

private theorem scalar_at {S b B : ℕ} (C : ℕ) (scope : S≤C*(b+1)) (top : b+1≤B) :
    ForkTagPhases.rate S≤scalarCoefficient C*rootLog B*localPrice b := by
  have price := raw_price S b C b le_rfl scope
  have log := Nat.pow_le_pow_left (scaled_log (C+1) top) 4
  have body := Nat.mul_le_mul_right (localPrice b) (Nat.mul_le_mul_left ((C+1)^3) log)
  have m := Nat.mul_le_mul_left 1280000000 (price.trans body)
  calc ForkTagPhases.rate S = 1280000000*rawPrice S := by
         unfold ForkTagPhases.rate ForkPhaseSchedule.multiplier PersistentCost.query rawPrice;ring
       _ ≤ _ := m
       _ = _ := by unfold scalarCoefficient rootLog;ring

def queueCoefficient := 32*ScopedWarm.priceCoefficient +
  CompressedEmpty.leafCoefficient + 1300*40^2+12*40^2+620000*scalarCoefficient 24000

def mainCoefficient := bridgeCoefficient 40 882000 queueCoefficient (4*queueCoefficient)

def Q (B : ℕ) := queueCoefficient*rootLog B

def K (B : ℕ) := mainCoefficient*rootLog B

def coefficient := mainCoefficient+queueCoefficient

theorem four (B : ℕ) : 4*Q B≤K B := by
  have h : 4*queueCoefficient≤mainCoefficient := by unfold mainCoefficient bridgeCoefficient;omega
  simpa only [Q,K,Nat.mul_assoc] using Nat.mul_le_mul_right (rootLog B) h

theorem scale {S b B : ℕ} (size : S+20≤40*(b+1)) (fits : b+1≤B) :
    32*ScopedWarm.unitPrice S≤Q B*localPrice b := by
  have h := Nat.mul_le_mul_left 32 (ScopedWarm.price_at size fits)
  have inc : 32*ScopedWarm.priceCoefficient≤queueCoefficient := by unfold queueCoefficient;omega
  have factor := Nat.mul_le_mul_right (localPrice b) (Nat.mul_le_mul_right (rootLog B) inc)
  exact h.trans (by simpa only [Q,rootLog,Nat.mul_assoc] using factor)

theorem empty (B : ℕ) :
    CompressedEmpty.leafCoefficient*rootLog B+1300*40^2+12*40^2≤Q B := by
  have pos : 1≤rootLog B := Nat.one_le_pow _ _ (by omega : 0<1+Nat.clog 2 B)
  have small := Nat.mul_le_mul_left (1300*40^2+12*40^2) pos
  have inc : CompressedEmpty.leafCoefficient+1300*40^2+12*40^2≤queueCoefficient := by unfold queueCoefficient;omega
  have total := Nat.mul_le_mul_right (rootLog B) inc
  change _≤queueCoefficient*rootLog B
  nlinarith only [small,total]

theorem bridge {b r B : ℕ} (small : b≤r) (fits : r+1≤B) :
    richFactor b+2560*40^2≤K B ∧ 2*(parentFactor 40 r+4*882000+1920*40^2+19*Q B)≤K B :=
  bridgeConstants 40 882000 queueCoefficient (4*queueCoefficient) small fits

theorem frozen {S b B : ℕ} (size : S≤20*(b+1)) (fits : b+1≤B) :
    620000*ForkTagPhases.rate (1200*S)≤Q B*localPrice b := by
  have paid := scalar_at 24000 (S:=1200*S) (b:=b) (by omega) fits
  have h := Nat.mul_le_mul_left 620000 paid
  have inc : 620000*scalarCoefficient 24000≤queueCoefficient := by unfold queueCoefficient;omega
  have scale := Nat.mul_le_mul_right (localPrice b) (Nat.mul_le_mul_right (rootLog B) inc)
  exact h.trans (by simpa only [Q,Nat.mul_assoc] using scale)

theorem total (B : ℕ) : K B+Q B=coefficient*(1+Nat.clog 2 B)^4 := by
  unfold K Q coefficient rootLog
  exact (Nat.add_mul ..).symm

/-- The actual frame returns a numerical potential bound directly. Its
root can use any subscore and any queue fitting the initial unit graph. -/
theorem potential_rate {b q B : ℕ} (size : b+1≤B) (queue : q≤B) :
    potential (K B) (Q B) b q≤GeneratorUnitRate.unitRate coefficient 4 B := by
  have root := Nat.add_le_add_right (Nat.sqrt_le_sqrt size) 1
  have budgetFit : budget b≤B^3*(B.sqrt+1) := Nat.mul_le_mul (Nat.pow_le_pow_left size 3) root
  have store : q*localPrice b≤B^3*(B.sqrt+1) := by
    have h := Nat.mul_le_mul queue (Nat.mul_le_mul (Nat.pow_le_pow_left size 2) root)
    exact h.trans_eq (by ring)
  calc potential (K B) (Q B) b q = K B*budget b+Q B*(q*localPrice b) := by unfold potential;ring
       _ ≤ K B*(B^3*(B.sqrt+1))+Q B*(B^3*(B.sqrt+1)) :=
         Nat.add_le_add (Nat.mul_le_mul_left _ budgetFit) (Nat.mul_le_mul_left _ store)
       _ = (K B+Q B)*(B^3*(B.sqrt+1)) := by ring
       _ = GeneratorUnitRate.unitRate coefficient 4 B := by rw [total]; unfold GeneratorUnitRate.unitRate;ring

end Multiflow.DoubleClique.Island.MixedExecutionRate

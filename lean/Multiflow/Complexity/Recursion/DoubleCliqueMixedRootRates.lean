import Multiflow.Complexity.Recursion.DoubleCliqueMixedUnitRate
import Multiflow.Algorithm.Recursion.DoubleCliqueMixedParentPrice
import Multiflow.Complexity.Recursion.DoubleCliqueMixedRichDebit

/-! Fix all bridge and rich-shore prices at the root. The queue and
additional leaf constants are parameters, shared by the entire tree. -/
namespace Multiflow.DoubleClique.Island.MixedTreeCredit

def rootLog (B : ℕ) := (1+Nat.clog 2 B)^4

def parentCoefficient (C : ℕ) := 8000000000*(C+1)^3*(1+Nat.clog 2 (C+1))^4

def richCoefficient := BridgeRichCompact.rateConstant*(1+Nat.clog 2 564)^4

def bridgeCoefficient (C h q extra : ℕ) :=
  2*(parentCoefficient C+4*h+1920*C^2+19*q)+richCoefficient+2560*C^2+extra

theorem parentFactor_at {r B : ℕ} (C : ℕ) (size : r+1≤B) :
    parentFactor C r≤parentCoefficient C*rootLog B := by
  have h := scaled_log (C+1) size
  unfold parentFactor parentCoefficient rootLog
  apply (Nat.mul_le_mul_left (8000000000*(C+1)^3) (Nat.pow_le_pow_left h 4)).trans_eq
  rw [mul_pow, Nat.mul_assoc (8000000000*(C+1)^3)]

theorem richFactor_at {b B : ℕ} (size : b+1≤B) :
    richFactor b≤richCoefficient*rootLog B := by
  have s : BridgeRichCompact.squareScope b≤564*(b+1) := by unfold BridgeRichCompact.squareScope;omega
  have h := (Nat.add_le_add_left (Nat.clog_mono_right 2 s) 1).trans (scaled_log 564 size)
  unfold richFactor richCoefficient rootLog
  apply (Nat.mul_le_mul_left BridgeRichCompact.rateConstant (Nat.pow_le_pow_left h 4)).trans_eq
  rw [mul_pow, Nat.mul_assoc BridgeRichCompact.rateConstant]

/-- These are the two side conditions of the executable warm bridge
debit. The same K dominates every node with smaller physical score. -/
theorem bridgeConstants (C h q extra : ℕ) {b r B : ℕ} (small : b≤r) (fits : r+1≤B) :
    let L := rootLog B
    let K := bridgeCoefficient C h q extra*L
    richFactor b+2560*C^2≤K ∧ 2*(parentFactor C r+4*h+1920*C^2+19*(q*L))≤K := by
  let L := rootLog B
  have pos : 1≤L := Nat.one_le_pow _ _ (by omega : 0<1+Nat.clog 2 B)
  have rich := richFactor_at (b:=b) (B:=B) (by omega)
  have parent := parentFactor_at C fits
  have cap := Nat.mul_le_mul_left (C^2) pos
  have read := Nat.mul_le_mul_left (4*h) pos
  change richFactor b+2560*C^2≤_ *L ∧ 2*(parentFactor C r+4*h+1920*C^2+19*(q*L))≤_ *L
  change richFactor b≤richCoefficient*L at rich
  change parentFactor C r≤parentCoefficient C*L at parent
  unfold bridgeCoefficient
  constructor <;> nlinarith only [rich,parent,cap,read,Nat.zero_le (C^2)]

theorem bridge_queue_rate (C h q extra B : ℕ) :
    bridgeCoefficient C h q extra*rootLog B+q*rootLog B =
      (bridgeCoefficient C h q extra+q)*(1+Nat.clog 2 B)^4 := by
  unfold rootLog;ring

end Multiflow.DoubleClique.Island.MixedTreeCredit

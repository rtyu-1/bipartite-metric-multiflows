import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedLeafWork
import Multiflow.Complexity.Arithmetic.DoubleCliqueCompressedEmptyRates

/-! Work of both possible terminal outcomes after a connected empty-cut
scan, including the scan of every returned row for positive multiplicity. -/
namespace Karzanov.DoubleClique.Island.RoundedMidpointLeaf
open AlgorithmArithmeticSparse GeneratorAssembly ForkGridPhase NoSleeves MidpointLeafWork CornerReadWork
open private RoundedMidpointLeaf.atTable RoundedMidpointLeaf.scalar from Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedMidpointLeaf
open private square_price from Multiflow.Algorithm.TerminalCuts.DoubleCliqueMidpointLeafWork
open private squareTag from Multiflow.Algorithm.TerminalCuts.DoubleCliqueMidpointSquare
open private snapshot snapshot_eq from Multiflow.Optimization.Pricing.DoubleCliqueIndexedSquare
open private RoundedLeafWork.roads from Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedLeafWork
open private RoundedRichBridge.square_units from Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedRichBridge
open private rows_le edge_cap from Multiflow.Complexity.Arithmetic.DoubleCliqueCornerReadWork
open private CompressedEmpty.read_length from Multiflow.Complexity.Arithmetic.DoubleCliqueCompressedEmptyRows
variable {n m : ℕ} {G : Network n m}

private theorem rounded_atTable_eq (P Q : Network 2 2) (eq : P=Q) (d : Fin Q.nE→ℕ) (u : ∀e,d e≤1)
    (eu : InnerEuler Q d) (base : ℕ) (same : RoundedMidpointLeaf.scalar Q d=base) :
    RoundedMidpointLeaf.atTable P Q eq d u eu base same=square Q d u eu base same := by cases eq; rfl

theorem solveHit_work (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (u : ∀e,c e≤1)
    (eu : InnerEuler G c) (base : ℕ) (cost : ∀F,Optimal G c F → (base:ℝ)=2*value F) (nd : NoDirect c)
    (p : Selection G c ⟨0,hn⟩ ⟨0,hm⟩ base) (ok : p.hit=true)
    (four : ∀v,CutParity.Ordinary G v → degree G c v≤4) (s : ℕ) (room : 1+3*(G.nV+4)+G.nE≤s) :
    let result := CompressedEmpty.positiveRows (solveHit hn hm c u eu base cost nd p ok)
    result.ops≤256*s*RoundedLeafWork.rate s := by
  let tag := squareTag p.red p.blue
  let P := Pooling.network G tag
  let even := Pooling.innerEuler G tag c eu
  let price := square_price hn hm c base cost nd p ok
  let ans := square P c u even base price
  let back := Pooling.readCountsWithWork G tag 2 ans.value.val
  have v : P.nV=G.nV+4 := by simp [P,Pooling.network,Terminal,Nat.add_assoc]
  have small : MidpointGridLeaf.Four P c := Pooling.ordinary_degrees G tag c (·≤4) (by decide) four
  have run : ans.ops≤(1+3*s)*RoundedLeafWork.rate s := by
    apply (RoundedRoadWork.square_cost P c u even base price).trans
    rw [if_pos small]
    exact RoundedLeafWork.roads P s (by rw [v]; exact room)
  have pos (z) (h : z∈ans.value.val) : 0<z.2 := by rw [RoundedRichBridge.square_units P c u even base price z h];decide
  have mass : visits (CornerCopyRead.copies ans.value.val)≤1*P.nE := by
    rw [visits_eq_load (by decide : 0<1)]
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun e _ => edge_cap (by decide : 0<1) ans.value.val u ans.value.property.1 e)
  have len : ans.value.val.length≤G.nE := by
    simpa using (rows_le ans.value.val pos).trans ((copies_length _).trans mass)
  have dec := (Pooling.readCountsWithWork_ops G tag 2 ans.value.val).trans (Nat.mul_le_mul_right _ len)
  have decBound : back.ops≤s*(72*s^2+2) := dec.trans (Nat.mul_le_mul (by omega)
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)) 2))
  have nrows : back.value.length≤back.ops := CompressedEmpty.read_length ..
  have squares : s^2≤RoundedLeafWork.rate s := (Nat.le_mul_of_pos_left _ (by decide : 0 < 256)).trans (RoundedLeafWork.square_le_rate s)
  have setup : (G.nV+G.nE+5)^2≤s^2 := Nat.pow_le_pow_left (by omega) 2
  have big := Nat.mul_le_mul_left s squares
  have whole := Nat.le_mul_of_pos_left (RoundedLeafWork.rate s) (by omega : 0<s)
  have linear : s≤s^2 := by simpa [pow_two] using Nat.le_mul_of_pos_right s (by omega : 0<s)
  change ((RoundedMidpointLeaf.atTable _ P _ c u even base price).ops + (Pooling.readCountsWithWork G tag 2
    (RoundedMidpointLeaf.atTable _ P _ c u even base price).value.val).ops + 16*(G.nV+G.nE+5)^2)+
    (Pooling.readCountsWithWork G tag 2 (RoundedMidpointLeaf.atTable _ P _ c u even base price).value.val).value.length≤_
  rw [rounded_atTable_eq]
  change ans.ops+back.ops+16*(G.nV+G.nE+5)^2+back.value.length≤_
  nlinarith only [run,decBound,nrows,squares,setup,big,whole,linear]

end Karzanov.DoubleClique.Island.RoundedMidpointLeaf

namespace Karzanov.DoubleClique.Island.RoundedCanonicalLeaf
open GeneratorAssembly LiveCore NoSleeves
open private candidate from Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedCanonicalLeaf
variable {n m : ℕ} {G : Network n m}

private theorem accepted_rows {c : Fin G.nE→ℕ} {d : Bool→Fin G.nE→ℕ} (a : CanonicalBankSolve.Candidate G c d)
    (price : ℕ) (upper : ∀J,Feasible G c J → 2*value J≤price) (ok : (a.accept price upper).isSome) :
    ((a.accept price upper).get ok).val=a.rows := by
  by_cases fit : a.reward=price
  · simp [CanonicalBankSolve.Candidate.accept,fit]
  · simp [CanonicalBankSolve.Candidate.accept,fit] at ok

private theorem candidate_rows (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (d : Bool→Fin G.nE→ℕ)
    (fit : ∀e,d false e+d true e≤2*c e) (eu : ∀b,InnerEuler G (d b)) :
    let r := candidate hn hm c d fit eu
    r.value.rows.length≤r.ops := by
  unfold candidate
  dsimp only
  omega

theorem positive_work {c : Fin G.nE → ℕ} (hn : 2≤n) (hm : 2≤m)
    (classify : AlgorithmCorrect.Classified n m) (base : ℕ) (data : FrozenInput G c base)
    (nd reach empty mid miss) (s : ℕ) (room : CanonicalBankSolve.slots G ≤ s) :
    (CompressedEmpty.positiveRows (closedCanonical hn hm classify base data nd reach empty mid miss)).ops ≤
      640*s*RoundedLeafWork.rate s := by
  let r := closedCanonical hn hm classify base data nd reach empty mid miss
  have run := closedCanonical_work hn hm classify base data nd reach empty mid miss s room
  have rows : r.value.val.length≤r.ops := by
    dsimp only [r, closedCanonical]
    rw [accepted_rows]
    exact (candidate_rows ..).trans (by omega)
  change r.ops+r.value.val.length≤_
  change r.ops≤_ at run
  nlinarith only [run,rows]

end Karzanov.DoubleClique.Island.RoundedCanonicalLeaf

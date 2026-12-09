import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedMidpointLeaf
import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedPositiveCalls

/-! Arithmetic on a two-pole road run includes each rejected rounded
pricing probe, the local manipulations of roads and the final output. -/
namespace Multiflow.DoubleClique.Island.RoundedRoadWork

open AlgorithmArithmeticSparse OptimizedPricing TwoSide.SmallPartDriver
open private scan choose run tablePrice scalar scan_value small from Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedMidpointLeaf
open private nodeFee option_size from Multiflow.Algorithm.TerminalCuts.DoubleCliqueMidpointSquareWork
open private allowance_mono from Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedPositiveCalls

variable {r : ℕ} [NeZero r] {G : Network 2 r}

private theorem scan_cost (base s : ℕ) (xs : List (List (Road G)))
    (fit : ∀ a ∈ xs, 1+G.nV+a.length≤s) :
    (scan base xs).ops ≤ xs.length*RoundedPositiveCalls.allowance 2 r s := by
  induction xs with
  | nil => simp [scan]
  | cons a xs ih =>
    let H := MidpointSquareWork.indexedTopology G a
    have room : 1+H.nV+H.nE≤s := by
      rw [show H = topology G a from MidpointSquareWork.indexedTopology_eq G a]
      exact fit a List.mem_cons_self
    have pay := (RoundedPositiveCalls.labels_cost (G:=H) (by decide) (Nat.pos_of_ne_zero (NeZero.ne r))
      (fun _ => 1) (fun _ => by change 1≤4*H.nE+1; omega)).trans (allowance_mono room)
    change (tablePrice H).ops ≤ _ at pay
    dsimp only [H] at pay
    have tail := ih (fun x hx => fit x (List.mem_cons_of_mem _ hx))
    rw [scan,List.length_cons,Nat.add_mul,Nat.one_mul]
    split <;> dsimp only <;> omega

private theorem choice_cost (base s : ℕ) (xs : List (List (Road G)))
    (fit : ∀ a ∈ xs, 1+G.nV+a.length≤s) :
    (choose base xs).ops ≤ xs.length*RoundedPositiveCalls.allowance 2 r s := by
  unfold choose
  split
  · exact Nat.zero_le _
  · exact scan_cost base s _ fit

private theorem choice_mem (base : ℕ) (xs : List (List (Road G))) {a}
    (hit : (choose base xs).value = some a) : a∈xs := by
  unfold choose at hit
  split at hit
  · simp_all
  · rw [scan_value] at hit
    exact List.mem_of_find?_eq_some hit

set_option maxHeartbeats 1200000 in
private theorem run_cost (base s : ℕ) (vs : List (Fin G.nV)) (rs : List (Road G))
    (vol : RoadEmit.volume rs ≤ G.nE) (room : 1+G.nV+rs.length+2*vs.length≤s) :
    (run base vs rs).ops ≤ vs.length*(3*RoundedPositiveCalls.allowance 2 r s+8*(r+3)+80*(G.nE+1))
       +G.nE*(8*(r+3)+8*G.nE+G.nV+5) := by
  induction vs generalizing rs with
  | nil =>
    have last := RoadEmit.scan_work rs
    simpa only [run,List.length_nil,Nat.zero_mul,Nat.zero_add] using last.trans (Nat.mul_le_mul vol (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.mul_le_mul_left 8 vol) (8*(r+3))) G.nV) 5))
  | cons v vs ih =>
    simp only [List.length_cons] at room ⊢
    rw [run,Nat.add_mul,Nat.one_mul]
    split
    · rename_i ordinary
      let xs := options rs v ordinary
      have childroom (a) (ha : a∈xs) : 1+G.nV+a.length+2*vs.length≤s := by
        have := option_size rs v ordinary ha
        omega
      have cost := (choice_cost base s xs (fun a h => by have := childroom a h; omega)).trans
        (Nat.mul_le_mul_right _ (options_le rs v ordinary))
      have node : nodeFee rs≤8*(r+3)+80*(G.nE+1) := Nat.add_le_add_left
        (Nat.mul_le_mul_left 80 (Nat.add_le_add_right vol 1)) _
      change (match (choose base xs).value with
        | none => ⟨none,(choose base xs).ops+nodeFee rs⟩
        | some child => ⟨(run base vs child).value,(choose base xs).ops+nodeFee rs+(run base vs child).ops⟩ :
          Work (Option (GeneratorAssembly.Counts G))).ops ≤ _
      cases hit : (choose base xs).value with
      | none => dsimp only; omega
      | some child =>
        have mem := choice_mem base xs hit
        have tail := ih child ((RoadEmit.volume_option rs v ordinary mem).trans vol) (childroom _ mem)
        dsimp only
        omega
    · have tail := ih rs vol (by omega)
      dsimp only
      omega

def roadBudget (Q : Network 2 r) :=
  Q.nV*(3*RoundedPositiveCalls.allowance 2 r (1+3*Q.nV+Q.nE))+256*(Q.nV+Q.nE+1)^2

theorem small_cost (Q : Network 2 r) (c : Fin Q.nE→ℕ) (unit : ∀e,c e≤1)
    (eu : InnerEuler Q c) (four : MidpointGridLeaf.Four Q c) (base : ℕ) (same : scalar Q c = base) :
    (small Q c unit eu four base same).ops ≤ roadBudget Q := by
  have len : (initial Q c).length ≤ Q.nE := (List.length_filterMap_le ..).trans_eq List.length_finRange
  have bound := run_cost base (1+3*Q.nV+Q.nE) (List.finRange Q.nV) (initial Q c)
    (RoadEmit.volume_initial c unit) (by simp only [List.length_finRange]; omega)
  simp only [List.length_finRange] at bound
  have t : 2+r≤Q.nV := SparseNewton.QueryBudget.terminal_count Q
  have tv := Nat.mul_le_mul_left Q.nV t
  have te := Nat.mul_le_mul_left Q.nE t
  unfold small roadBudget
  dsimp only
  nlinarith

/-- The degree-reduction branch pays for its actual seed query and then
uses the bound on the child whose roads it pairs. -/
theorem square_cost (Q : Network 2 r) (c : Fin Q.nE→ℕ) (unit : ∀e,c e≤1)
    (eu : InnerEuler Q c) (base : ℕ) (same : scalar Q c = base) :
    (RoundedMidpointLeaf.square Q c unit eu base same).ops ≤
      if MidpointGridLeaf.Four Q c then roadBudget Q else
        let H := BoundedReduction.child c eu
        RoundedPositiveCalls.allowance 2 r (1+H.nV+H.nE)+roadBudget H := by
  by_cases h : MidpointGridLeaf.Four Q c
  · simpa only [RoundedMidpointLeaf.square,dif_pos h,if_pos h] using small_cost Q c unit eu h base same
  · rw [if_neg h]
    let H := BoundedReduction.child c eu
    let d := BoundedReduction.capacity c eu
    let hr := Nat.pos_of_ne_zero (NeZero.ne r)
    let run := RoundedScalar.report (G:=H) (by decide) hr d
    let normal := BoundedReduction.child_normal (c:=c) eu
    let childEven : InnerEuler H d := fun v o => by rw [normal.2 v o]; decide
    let four : MidpointGridLeaf.Four H d := fun v o => (normal.2 v o).le
    have seed : run.ops ≤ RoundedPositiveCalls.allowance 2 r (1+H.nV+H.nE) :=
      RoundedPositiveCalls.labels_cost (G:=H) (by decide) hr d (fun i => (normal.1 i).trans (by omega))
    have tree := small_cost H d normal.1 childEven four run.value.2 (RoundedScalar.scalar_value _ _ _).symm
    rw [RoundedMidpointLeaf.square,dif_neg h]
    exact Nat.add_le_add ((Nat.add_zero run.ops).le.trans seed) tree

end Multiflow.DoubleClique.Island.RoundedRoadWork

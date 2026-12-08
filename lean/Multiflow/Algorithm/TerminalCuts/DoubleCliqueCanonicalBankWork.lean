import Multiflow.Algorithm.TerminalCuts.DoubleCliqueCanonicalBankSolve
import Multiflow.Algorithm.UnitReduction.DoubleCliqueForkTagPhases

/-! Charge both actual square solves, their copy tables, pooled row
reconstruction, half-grid joining and scoring on physical unit-four input. -/
namespace Karzanov.DoubleClique.Island.CanonicalBankSolve
open GeneratorAssembly OptimizedPricing CornerReadWork Frozen.LocalReports
open private bank tableCharge from Multiflow.Algorithm.TerminalCuts.DoubleCliqueCanonicalBankSolve
open private rows_le edge_cap from Multiflow.Complexity.Arithmetic.DoubleCliqueCornerReadWork
open private redTag blueTag red_metric blue_metric from Multiflow.Results.Unweighted.DoubleCliqueColorPartition
variable {n m r : ℕ} {G : Network n m}

def slots (G : Network n m) := 1+9*(G.nV+n+m+2)+528*G.nE

private theorem count (Q : Network 2 r) [NeZero r] (eu : InnerEuler Q (fun _ => 1)) :
    (IndexedSquare.solve Q eu).value.val.length≤Q.nE := by
  let rows := (IndexedSquare.solve Q eu).value.val
  have pos (z) (h : z∈rows) : 0<z.2 := by rw [IndexedSquare.units Q eu z h];decide
  have fit := (IndexedSquare.solve Q eu).value.property.1
  have mass : visits (CornerCopyRead.copies rows)≤1*Q.nE := by
    rw [visits_eq_load (by decide : 0<1)]
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun e _ => edge_cap (by decide : 0<1) rows (fun _ => le_rfl) fit e)
  simpa using (rows_le rows pos).trans ((copies_length _).trans mass)

private def stage (s : ℕ) := (3+3*s)*ForkTagPhases.rate s+s*(72*s^2+2)+32*s^2

private theorem bank_work (hr : 0<r) (tag : Terminal n m→Terminal 2 r)
    (metric : ∀s t,tag s≠tag t → dist (tag s) (tag t)=dist s t) (rt : r≤n+m)
    (d : Fin G.nE→ℕ) (two : ∀e,d e≤2) (eu : InnerEuler G d) (eight : DegreeEight G d)
    (s : ℕ) (room : slots G≤s) :
    (bank hr d eu tag metric).ops≤stage s ∧ (bank hr d eu tag metric).value.rows.length≤s := by
  letI : NeZero r := ⟨hr.ne'⟩
  let P := Pooling.network G tag
  let Q := UnitCopyRead.graph P d
  let even := UnitCopyRead.innerEuler P d (Pooling.innerEuler G tag d eu)
  let solved := IndexedSquare.solve Q even
  let merged := UnitCopyRead.mergeCopies P d solved.value.val
  let back := Pooling.readCountsWithWork G tag 1 merged
  have es : Q.nE≤G.nE*2 := UnitCopyRead.edge_count_le P d two
  have vs : Q.nV=G.nV+2+r := by change P.nV=_;simp [P,Pooling.network,Terminal,Nat.add_assoc]
  have deg : DegreeEight Q (fun _ => 1) := fun v ord =>
    (UnitCopyRead.degree_eq P d v).trans_le (Pooling.ordinary_degrees G tag d (·≤8) (by decide) eight v ord)
  unfold slots at room
  have sq := IndexedSquare.ops_bound Q even deg s (by rw [vs];omega)
  change solved.ops≤(3+3*s)*ForkTagPhases.rate s at sq
  have len : merged.length≤Q.nE := by
    simpa only [merged,UnitCopyRead.mergeCopies_eq,List.length_map] using count Q even
  have step := (Pooling.readCountsWithWork_ops G tag 1 merged).trans (Nat.mul_le_mul_right _ len)
  have restore : back.ops≤s*(72*s^2+2) :=
    step.trans (Nat.mul_le_mul (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)) 2))
  have table : tableCharge G Q.nE≤32*s^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  refine ⟨(Nat.add_le_add (Nat.add_le_add sq restore) table),?_⟩
  change back.value.length≤s
  rw [show back=Pooling.readCountsWithWork G tag 1 merged from rfl,Pooling.readCountsWithWork_eq,List.length_map]
  omega

set_option maxHeartbeats 650000 in
theorem candidate_work (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (d : Bool→Fin G.nE→ℕ)
    (fit : ∀e,d false e+d true e≤2*c e) (eu : ∀b,InnerEuler G (d b)) (normal : UnitFour G c)
    (s : ℕ) (room : slots G≤s) : (candidate hn hm c d fit eu).ops≤2*stage s+12*s+1 := by
  have edge (b : Bool) (e : Fin G.nE) : d b e≤2 := by
    have unit := normal.1 e
    have both := fit e
    cases b <;> omega
  have degrees (b : Bool) : DegreeEight G (d b) := by
    intro v ord
    have cap := IsolatingCuts.degree_budget c d fit v
    rw [normal.2 v ord] at cap
    cases b <;> omega
  let R := bank hn (d false) (eu false) redTag red_metric
  let B := bank hm (d true) (eu true) blueTag blue_metric
  have red := bank_work hn redTag red_metric (by omega) _ (edge false) (eu false) (degrees false) s room
  have blue := bank_work hm blueTag blue_metric (by omega) _ (edge true) (eu true) (degrees true) s room
  change R.ops≤stage s ∧ R.value.rows.length≤s at red
  change B.ops≤stage s ∧ B.value.rows.length≤s at blue
  change R.ops+B.ops+6*(R.value.rows++B.value.rows).length+1≤_
  rw [List.length_append]
  omega

theorem candidate_rate (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (d : Bool→Fin G.nE→ℕ)
    (fit : ∀e,d false e+d true e≤2*c e) (eu : ∀b,InnerEuler G (d b)) (normal : UnitFour G c)
    (s : ℕ) (room : slots G≤s) : (candidate hn hm c d fit eu).ops≤256*s*ForkTagPhases.rate s := by
  apply (candidate_work hn hm c d fit eu normal s room).trans
  have pos : 0<s := by unfold slots at room;omega
  have mul : 0<ForkPhaseSchedule.multiplier s := by unfold ForkPhaseSchedule.multiplier;positivity
  have square : s^2≤ForkTagPhases.rate s := by
    unfold ForkTagPhases.rate PersistentCost.query
    exact (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)).trans (Nat.le_mul_of_pos_right _ mul)
  let rate := ForkTagPhases.rate s
  have s2 : s≤s^2 := by simpa [pow_two] using Nat.le_mul_of_pos_right s pos
  have budget : s≤rate := s2.trans square
  have big : rate≤s*rate := Nat.le_mul_of_pos_left _ pos
  have high := Nat.mul_le_mul_left s square
  change s*s^2≤s*rate at high
  change 2*((3+3*s)*rate+s*(72*s^2+2)+32*s^2)+12*s+1≤256*s*rate
  nlinarith

end Karzanov.DoubleClique.Island.CanonicalBankSolve

import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenCompactEdges
import Multiflow.Algorithm.UnitReduction.DoubleCliqueUnitEdgeReportWork
import Multiflow.Algorithm.TerminalCuts.DoubleCliqueActiveTerminalWork
import Multiflow.Algorithm.TerminalCuts.DoubleCliqueActiveTerminalMass

/-! On a unit-capacity frozen center, erase unused edge and terminal slots
before the first pairing probe. Midpoints keep their four named poles and
erase unused edges. The physical checker accepts the rows and dual restored
from each compact solve. -/
namespace Multiflow.DoubleClique.Island.Frozen.CompactEdges

open LocalReports AlgorithmArithmeticSparse
open private fee_mono from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenUnitBudget
variable {n m : Nat} {G : Network n m}
set_option maxHeartbeats 1200000

private abbrev fee (s : Nat) := PersistentCost.query s*ForkPhaseSchedule.multiplier s

def center (hn : 0<n) (hm : 0<m) (c : Fin G.nE → Nat) (unit : ∀e,c e≤1) (eu : InnerEuler G c)
    (sat : Saturates G c) (owns : HasOwner G c) : Work (Checked G c) := by
  let Q := graph G c
  let table := ActiveTerminals.prepare Q 1 1
  let T : ActiveTerminals.View Q := table.value
  let one := fun _ : Fin Q.nE => 1
  have bound := ActiveTerminals.part_bounds Q 1 1
  have red : 0<T.red := (Nat.min_eq_left hn).symm.le.trans bound.1
  have blue : 0<T.blue := (Nat.min_eq_left hm).symm.le.trans bound.2
  let sub : Work (Checked T.graph one) := LocalReports.unitCenterMeasured (G:=T.graph) red blue one (fun _ => le_rfl)
    (T.euler one (UnitCopyRead.innerEuler G c eu)) (T.saturated one (saturates (G:=G) c sat))
    (T.hasOwner one red blue (owner (G:=G) c owns))
  let restored := UnitEdgeReport.measured G c unit (T.checked one sub.value)
  exact ⟨restored.value,table.ops+sub.ops+(8*sub.value.val.rows.length+2)+restored.ops⟩

def midpoint (G : Network 2 2) (c : Fin G.nE → Nat) (unit : ∀e,c e≤1) (eu : InnerEuler G c) :
    Work (Checked G c) := by
  let Q := graph G c
  let sub := LocalReports.unitSmallMeasured Q (fun _=>1) (fun _=>le_rfl) (UnitCopyRead.innerEuler G c eu)
  let restored := UnitEdgeReport.measured G c unit sub.value
  exact ⟨restored.value,sub.ops+restored.ops⟩

private theorem unit_fee {S : Nat} (pos : 0<S) : S≤fee S := by
  have sq : S≤S^2 := by have := Nat.le_mul_of_pos_right S pos;nlinarith
  have h : 0<ForkPhaseSchedule.multiplier S := by unfold ForkPhaseSchedule.multiplier;positivity
  exact sq.trans ((Nat.le_mul_of_pos_right (S^2) (Nat.succ_pos _)).trans (Nat.le_mul_of_pos_right _ h))

private theorem restore_bound (c : Fin G.nE → Nat) (unit : ∀e,c e≤1)
    (sub : Checked (graph G c) (fun _=>1)) (s S : Nat) (live : (graph G c).nE≤s)
    (sPos : 1≤s) (fits : 1+G.nV+G.nE≤S) :
    (UnitEdgeReport.measured G c unit sub).ops ≤ 60*s*fee S := by
  have high : 0<S := by omega
  have rate := unit_fee high
  have squareRate : S^2 ≤ fee S := by
    have h : 0<ForkPhaseSchedule.multiplier S := by unfold ForkPhaseSchedule.multiplier;positivity
    exact (Nat.le_mul_of_pos_right (S^2) (Nat.succ_pos _)).trans (Nat.le_mul_of_pos_right _ h)
  have sq := (Nat.pow_le_pow_left (by omega : G.nV+1≤S) 2).trans squareRate
  have base : G.nV+10*G.nE+4≤15*fee S := by omega
  have large : 18*(G.nV+1)^2+6*G.nV+14 ≤ 38*fee S := by omega
  have bound := (UnitEdgeReport.measured_bound G c unit sub).trans (Nat.add_le_add base (Nat.mul_le_mul live large))
  have head : 15*fee S ≤ (15*s)*fee S := Nat.mul_le_mul_right _ (by omega)
  apply bound.trans
  nlinarith only [head]

/-- The original bank count only affects preparing the compact table. All
pairing queries themselves see at most twice the number of live edges plus
the two retained fallback terminals. -/
theorem center_work (hn : 0<n) (hm : 0<m) (c : Fin G.nE → Nat) (unit : ∀e,c e≤1) (eu : InnerEuler G c)
    (sat : Saturates G c) (owns : HasOwner G c) (eight : DegreeEight G c) (s S : Nat)
    (small : 300*(1+(graph G c).nE)≤s) (room : s≤S) (banks : n+m≤S) (original : 1+G.nV+G.nE≤S) :
    (center hn hm c unit eu sat owns).ops ≤ 128*s*fee S := by
  let Q := graph G c
  let table := ActiveTerminals.prepare Q 1 1
  let T : ActiveTerminals.View Q := table.value
  let one := fun _ : Fin Q.nE => 1
  have bound := ActiveTerminals.part_bounds Q 1 1
  have red : 0<T.red := (Nat.min_eq_left hn).symm.le.trans bound.1
  have blue : 0<T.blue := (Nat.min_eq_left hm).symm.le.trans bound.2
  have eightT : DegreeEight T.graph one := fun v ord => (T.degree_eq one v) ▸
    degree_eight c eight (T.vertex v) ((T.ordinary v).mp ord)
  have main := unitCenter_scalarOps (G:=T.graph) red blue one (fun _=>le_rfl)
    (T.euler one (UnitCopyRead.innerEuler G c eu)) (T.saturated one (saturates (G:=G) c sat))
    (T.hasOwner one red blue (owner (G:=G) c owns)) eightT
  have size : T.graph.nV≤2*Q.nE+1+1 := ActiveTerminals.size_bound Q 1 1
  have roots : T.red+T.blue≤T.graph.nV := by
    simpa [Terminal] using Fintype.card_le_of_injective T.graph.terminal T.graph.terminal_injective
  have cap : slots T.graph≤s := by
    change 1+9*(T.graph.nV+T.red+T.blue+2)+264*Q.nE≤s
    change 300*(1+Q.nE)≤s at small
    omega
  have short : 2*Q.nE+1+1+1≤s := by change 300*(1+Q.nE)≤s at small;omega
  have sPos : 0<s := by omega
  have rate : S≤fee S := unit_fee (by omega)
  have prep := ActiveTerminals.prepare_ops Q 1 1
  have setup : table.ops≤32*s*fee S := by
    change table.ops ≤ 24*(2*Q.nE+1+1+1)^2+8*(n+m)*(2*Q.nE+1+1+1) at prep
    calc
      table.ops ≤ _ := prep
      _ ≤ 24*s*(fee S)+8*(fee S)*s := by
        rw [pow_two,←Nat.mul_assoc]
        exact Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ short) (short.trans (room.trans rate)))
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ (banks.trans rate)) short)
      _ = _ := by ring
  have mainBound := main.trans (Nat.mul_le_mul (by omega : 1+3*slots T.graph≤4*s)
    (fee_mono (cap.trans room)))
  have live : Q.nE≤s := by change 300*(1+Q.nE)≤s at small;omega
  let sub := LocalReports.unitCenterMeasured (G:=T.graph) red blue one (fun _=>le_rfl)
    (T.euler one (UnitCopyRead.innerEuler G c eu)) (T.saturated one (saturates (G:=G) c sat))
    (T.hasOwner one red blue (owner (G:=G) c owns))
  have tagCost := T.restoreCharge_bound one (fun _=>le_rfl) sub.value
  have tagUpper : 8*sub.value.val.rows.length+2≤28*s*fee S := by
    have first : 22*Q.nE+6≤28*s := by omega
    exact (tagCost.trans first).trans (Nat.le_mul_of_pos_right _ (by omega))
  change table.ops+sub.ops+(8*sub.value.val.rows.length+2)+(UnitEdgeReport.measured G c unit _).ops≤128*s*fee S
  apply (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add setup mainBound) tagUpper)
    (restore_bound c unit _ s S live sPos original)).trans
  nlinarith

theorem midpoint_work (G : Network 2 2) (c : Fin G.nE → Nat) (unit : ∀e,c e≤1) (eu : InnerEuler G c)
    (eight : DegreeEight G c) (s S : Nat) (small : slots (graph G c)≤s) (room : s≤S)
    (original : 1+G.nV+G.nE≤S) :
    (midpoint G c unit eu).ops ≤ 128*s*fee S := by
  let Q := graph G c
  have paid := unitSmall_scalarOps Q (fun _=>1) (fun _=>le_rfl) (UnitCopyRead.innerEuler G c eu)
    (degree_eight c eight)
  change slots Q≤s at small
  have pos : 1≤slots Q := by unfold slots;omega
  have main := paid.trans (Nat.mul_le_mul (by omega : 2+3*slots Q≤5*s) (fee_mono (small.trans room)))
  have live : Q.nE≤s := by change slots Q≤s at small; unfold slots at small;omega
  change _+(UnitEdgeReport.measured G c unit _).ops≤128*s*fee S
  apply (Nat.add_le_add main (restore_bound c unit _ s S live (pos.trans small) original)).trans
  nlinarith

end Multiflow.DoubleClique.Island.Frozen.CompactEdges

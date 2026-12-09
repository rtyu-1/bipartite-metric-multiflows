import Multiflow.Complexity.Arithmetic.DoubleCliqueConeFirstForkWork
import Multiflow.Algorithm.UnitReduction.DoubleCliqueForkTagPhases

/-! Fork-scalar arithmetic throughout the supplied successful tag traces on
all positive cone generators. The cone descent, selection and testing of
tags, and the bridge and shore reductions are outside this counter. -/
namespace Multiflow.DoubleClique.ConeForkTagWork
open CapacityRays GeneratorChannels GeneratorAssembly Island.ForkTagPhases
open Multiflow.AlgorithmArithmeticSparse (Work)
open private dims from Multiflow.Complexity.Arithmetic.DoubleCliqueConeFirstForkWork
open private drive_valid from Multiflow.Algorithm.UnitReduction.DoubleCliqueForkTagPhases

variable {n m p : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {l : Fin G.nE → ℝ}

abbrev LiveTail (g : GeneratorCore.Piece G l) :=
  RawPaths.rewardUnits (ReserveCore.tails g.den g.paths) ≠ 0

/-- A trace may only pick a successful tag on the actual terminal graph of
its previous exhaustive fork phase. The very first phase starts at the
four-valent graph used by the generator solver. -/
abbrev PieceTrace (hn : 0<n) (hm : 0<m) (g : GeneratorCore.Piece G l) (adm : Admissible G l) :=
  {t : Trace hn hm // t.Valid ∧
    t.first = initial hn hm (FourGraph G g (unitRows g)) (FourCap G g (unitRows g))
      (piece_four_spec g adm).1.1}

/-- Request a trace only for retained positive columns with nonzero tails. -/
abbrev Selections (hn : 0<n) (hm : 0<m) {S : Start G c l p}
    (r : ConeRun S) (adm : Admissible G l) :=
  (q : {q // q ∈ r.pieces}) → LiveTail q.val.piece → PieceTrace hn hm q.val.piece adm

def piece (hn : 0<n) (hm : 0<m) (g : GeneratorCore.Piece G l) (adm : Admissible G l)
    (pick : LiveTail g → PieceTrace hn hm g adm) : Work (Option (Report n m)) :=
  if zero : RawPaths.rewardUnits (ReserveCore.tails g.den g.paths) = 0 then ⟨none,0⟩ else
    let report := initializedReport (pick zero).val
    ⟨some report,report.ops⟩

private def bill (d : ℕ) := 11520000000*d^3*(d.sqrt+1)*(1+Nat.clog 2 d)^4

private theorem bill_mono {d D : ℕ} (h : d≤D) : bill d ≤ bill D :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 3))
    (Nat.add_le_add_right (Nat.sqrt_le_sqrt h) 1))
    (Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.clog_mono_right 2 h) 1) 4)

theorem piece_work (hn : 0<n) (hm : 0<m) (g : GeneratorCore.Piece G l)
    (adm : Admissible G l) (pick : LiveTail g → PieceTrace hn hm g adm) :
    (piece hn hm g adm pick).ops ≤ bill (6*(2*childDimension G)) := by
  unfold piece
  split
  · exact Nat.zero_le _
  · next live =>
    let H := FourGraph G g (unitRows g)
    let d := FourCap G g (unitRows g)
    have bound := piece_child_dimension g adm
    change 2+H.nV+H.nE ≤ childDimension G at bound
    exact (initialized_physical hn hm H d (piece_four_spec g adm).1.1
      (pick live).val (pick live).property.1 (pick live).property.2).2.trans
      (bill_mono (by omega))

private def collect {α : Type} (evaluate : α → Work (Option (Report n m))) :
    List α → Work (List (Option (Report n m)))
  | [] => ⟨[],0⟩
  | q::qs =>
    let one := evaluate q
    let tail := collect evaluate qs
    ⟨one.value::tail.value,one.ops+tail.ops⟩

private theorem collect_work {α : Type} (evaluate : α → Work (Option (Report n m))) {b : ℕ}
    (per : ∀ q, (evaluate q).ops ≤ b) (qs : List α) :
    (collect evaluate qs).ops ≤ qs.length*b := by
  induction qs with
  | nil => simp [collect]
  | cons q qs ih =>
    simp only [collect,List.length_cons,Nat.succ_mul]
    exact (Nat.add_le_add (per q) ih).trans_eq (Nat.add_comm ..)

/-- Traverse the cached positive columns exactly once. A returned report
covers the opening scalar, the first phase and every tag-triggered restart. -/
def onRun (hn : 0<n) (hm : 0<m) {S : Start G c l p}
    (r : ConeRun S) (adm : Admissible G l) (pick : Selections hn hm r adm) :=
  collect (fun q => piece hn hm q.val.piece adm (pick q)) r.pieces.attach

theorem dimension_work (hn : 0<n) (hm : 0<m) {S : Start G c l p}
    (r : ConeRun S) (adm : Admissible G l) (pick : Selections hn hm r adm) :
    let D := 6*(2*childDimension G)
    (onRun hn hm r adm pick).ops ≤ G.nE*(11520000000*D^3*(D.sqrt+1)*(1+Nat.clog 2 D)^4) := by
  have h := collect_work (fun q => piece hn hm q.val.piece adm (pick q))
    (fun q => piece_work hn hm _ adm (pick q)) r.pieces.attach
  rw [List.length_attach] at h
  exact h.trans (Nat.mul_le_mul_right _ (r.size S))

/-- Explicit absolute multiplier for the bound in the original graph size. -/
def coefficient := 11520000000 * 39984^3 * 246 * 20^4

theorem physical_work (hn : 0<n) (hm : 0<m) {S : Start G c l p}
    (r : ConeRun S) (adm : Admissible G l) (pick : Selections hn hm r adm) :
    let N := inputSize G
    let L := 1+Nat.clog 2 N
    (onRun hn hm r adm pick).ops ≤ coefficient*N^4*(N.sqrt+1)*L^11 := by
  let N := inputSize G
  let L := 1+Nat.clog 2 N
  let D := 2*childDimension G
  obtain ⟨sz,rt,lg⟩ := dims G
  change D ≤ 6664*N*L^2 at sz
  change D.sqrt+1 ≤ 82*(N.sqrt+1)*L at rt
  change 1+Nat.clog 2 D ≤ 17*L at lg
  have edges : G.nE ≤ N := by dsimp [N,inputSize]; omega
  have big : 6*D ≤ 39984*N*L^2 := (Nat.mul_le_mul_left 6 sz).trans_eq (by ring)
  have root : (6*D).sqrt+1 ≤ 246*(N.sqrt+1)*L := by
    have small : (6*D).sqrt+1 ≤ 3*(D.sqrt+1) := by
      apply Nat.succ_le_of_lt
      apply Nat.sqrt_lt'.2
      calc 6*D ≤ 9*D := by omega
           _ < 9*(D.sqrt+1)^2 := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_sqrt' D) (by decide)
           _ = _ := by ring
    exact small.trans ((Nat.mul_le_mul_left 3 rt).trans_eq (by ring))
  have logs : 1+Nat.clog 2 (6*D) ≤ 20*L := by
    have h : Nat.clog 2 (6*D) ≤ 3+Nat.clog 2 D := by
      apply (Nat.le_pow_iff_clog_le (by decide : 1<2)).mp
      rw [pow_add]
      exact Nat.mul_le_mul (by decide) (Nat.le_pow_clog (by decide) D)
    have pos : 0<L := by dsimp [L]; omega
    omega
  have per := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 11520000000
    (Nat.pow_le_pow_left big 3)) root) (Nat.pow_le_pow_left logs 4)
  apply (dimension_work hn hm r adm pick).trans
  exact (Nat.mul_le_mul edges per).trans_eq (by unfold coefficient; ring)

def run (hn : 0<n) (hm : 0<m) (S : Start G c l p) (adm : Admissible G l)
    (pick : Selections hn hm (coneRun S) adm) :=
  onRun hn hm (coneRun S) adm pick

theorem run_work (hn : 0<n) (hm : 0<m) (S : Start G c l p) (adm : Admissible G l)
    (pick : Selections hn hm (coneRun S) adm) :
    let N := inputSize G
    let L := 1+Nat.clog 2 N
    (run hn hm S adm pick).ops ≤ coefficient*N^4*(N.sqrt+1)*L^11 :=
  physical_work hn hm (coneRun S) adm pick

private theorem execute_valid (hn : 0<n) (hm : 0<m) (H : Network n m) (d : Fin H.nE → ℕ)
    (unit : ∀ i,d i≤1) (select : Select hn hm) :
    let t := execute hn hm H d unit select
    t.Valid ∧ t.first = initial hn hm H d unit := by
  unfold execute
  exact (drive_valid select _ _).symm

/-- Construct the traces by applying the selector to each completed phase
until it stops. Its testing costs remain separate from the fork-scalar bill. -/
def selected (hn : 0<n) (hm : 0<m) {S : Start G c l p}
    (r : ConeRun S) (adm : Admissible G l) (select : Select hn hm) : Selections hn hm r adm :=
  fun q _ =>
    let g := q.val.piece
    let rows := unitRows g
    let H := FourGraph G g rows
    let d := FourCap G g rows
    let u := (piece_four_spec g adm).1.1
    ⟨execute hn hm H d u select,execute_valid hn hm H d u select⟩

def runSelected (hn : 0<n) (hm : 0<m) (S : Start G c l p) (adm : Admissible G l)
    (select : Select hn hm) :=
  let r := coneRun S
  onRun hn hm r adm (selected hn hm r adm select)

theorem runSelected_work (hn : 0<n) (hm : 0<m) (S : Start G c l p) (adm : Admissible G l)
    (select : Select hn hm) :
    let N := inputSize G
    let L := 1+Nat.clog 2 N
    (runSelected hn hm S adm select).ops ≤ coefficient*N^4*(N.sqrt+1)*L^11 :=
  run_work hn hm S adm (selected hn hm (coneRun S) adm select)

end Multiflow.DoubleClique.ConeForkTagWork

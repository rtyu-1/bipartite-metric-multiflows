import Multiflow.Complexity.Arithmetic.DoubleCliqueConeForkTagWork
import Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveTagSelector

/-! Fork pricing and physical positive-edge selection on all live generator
tails. Each recorded report comes from one execution. -/
namespace Multiflow.DoubleClique.ConePositiveTagWork
open CapacityRays GeneratorChannels GeneratorAssembly Island.ForkTagPhases
open Multiflow.AlgorithmArithmeticSparse (Work)
open Island.PositiveTagSelector (scanBudget)
open private dims from Multiflow.Complexity.Arithmetic.DoubleCliqueConeFirstForkWork
open private allowance_mono from Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveSweepWork
open private bill bill_mono collect collect_work from Multiflow.Complexity.Arithmetic.DoubleCliqueConeForkTagWork

variable {n m p : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {l : Fin G.nE → ℝ}

private theorem scanBudget_mono {d D : ℕ} (h : d≤D) : scanBudget d≤scanBudget D := by
  unfold scanBudget
  have a := allowance_mono (Nat.add_le_add_right h 4)
  gcongr

/-- The second term pays for a full positive sweep after each successful
tag, plus the stopping sweep. -/
def budget (D : ℕ) := 11520000000*D^3*(D.sqrt+1)*(1+Nat.clog 2 D)^4+(D+1)*scanBudget D

private theorem budget_growth {s x : ℕ} (h : s+4≤x) :
    budget s ≤ 15360000020*x^4*(x.sqrt+1)*(1+Nat.clog 2 x)^4 := by
  let A := x^2*(x.sqrt+1)*(1+Nat.clog 2 x)^4
  have pos : 1≤x := by omega
  have sx : s≤x := by omega
  have log : 1≤(1+Nat.clog 2 x)^4 := Nat.one_le_pow _ _ (by omega)
  have xa : x≤A := calc
    x ≤ x*x := Nat.le_mul_of_pos_right _ pos
    _ = x^2 := (pow_two _).symm
    _ ≤ x^2*(x.sqrt+1) := Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ _ := Nat.le_mul_of_pos_right _ log
  have sa := sx.trans xa
  have one := pos.trans xa
  have xA : x≤x*A := Nat.le_mul_of_pos_right _ one
  have lift := allowance_mono h
  have allow : Island.PositiveSweepWork.allowance (s+4) ≤ 1280000000*A :=
    lift.trans_eq (by unfold Island.PositiveSweepWork.allowance; dsimp only [A]; ring)
  have inner : 3*Island.PositiveSweepWork.allowance (s+4)+3*s+13 ≤ 3*(1280000000*A)+3*A+13*A := by omega
  have sweep : scanBudget s≤3840000020*x*A := calc
    _ ≤ x*A+3*(x*A)+x*(3*(1280000000*A)+3*A+13*A) :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul sx sa) (Nat.mul_le_mul_left 3 (sx.trans xA)))
        (Nat.mul_le_mul sx inner)
    _ = _ := by ring
  have forks := bill_mono sx
  have x2 : x≤x*x := Nat.le_mul_of_pos_right _ pos
  calc
    budget s ≤ bill x+x*(3840000020*x*A) :=
      Nat.add_le_add forks (Nat.mul_le_mul (by omega) sweep)
    _ = 11520000000*x*A+x*(3840000020*x*A) := by dsimp [bill,A]; ring
    _ ≤ 11520000000*(x*x)*A+x*(3840000020*x*A) :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ x2)) _
    _ = _ := by dsimp [A]; ring

/-- On a single physical unit input all repeated positive sweeps and fork
queries together fit an unconditional nine-halves bound. -/
theorem unit_work (hn : 2≤n) (hm : 2≤m) (H : Network n m) (d : Fin H.nE→ℕ)
    (unit : ∀ e,d e≤1) :
    let p := Island.PositiveTagSelector.run hn hm H d unit
    let r := initializedReport p.value
    let x := (1+H.nV+11*H.nE)+4
    r.ops+p.ops≤15360000020*x^4*(x.sqrt+1)*(1+Nat.clog 2 x)^4 := by
  let S := 1+H.nV+11*H.nE
  let p := Island.PositiveTagSelector.run hn hm H d unit
  let r := initializedReport p.value
  obtain ⟨_,drop,total⟩ := Island.PositiveTagSelector.run_spec hn hm H d unit
  have room := Island.ForkTagPotential.unit_bound H d unit
  change Island.ForkTagPotential.size r.last.graph r.last.capacity+2*(r.forks+r.tags) ≤
    Island.ForkTagPotential.size H d at drop
  change Island.ForkTagPotential.size H d≤S at room
  have tags : r.tags+1≤S+1 := by omega
  have paid : r.ops+p.ops≤budget S := total.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ tags) _)
  exact paid.trans (budget_growth le_rfl)

def piece (hn : 2≤n) (hm : 2≤m) (g : GeneratorCore.Piece G l) (adm : Admissible G l) :
    Work (Option (Report n m)) :=
  if RawPaths.rewardUnits (ReserveCore.tails g.den g.paths) = 0 then ⟨none,0⟩ else
    let rows := unitRows g
    let H := FourGraph G g rows
    let d := FourCap G g rows
    let p := Island.PositiveTagSelector.run hn hm H d (piece_four_spec g adm).1.1
    let r := initializedReport p.value
    ⟨some r,r.ops+p.ops⟩

theorem piece_work (hn : 2≤n) (hm : 2≤m) (g : GeneratorCore.Piece G l) (adm : Admissible G l) :
    (piece hn hm g adm).ops ≤ budget (6*(2*childDimension G)) := by
  by_cases dead : RawPaths.rewardUnits (ReserveCore.tails g.den g.paths) = 0
  · simp only [piece,if_pos dead]; exact Nat.zero_le _
  · simp only [piece,if_neg dead]
    let H := FourGraph G g (unitRows g)
    let d := FourCap G g (unitRows g)
    let unit := (piece_four_spec g adm).1.1
    let S := 1+H.nV+11*H.nE
    let D := 6*(2*childDimension G)
    let p := Island.PositiveTagSelector.run hn hm H d unit
    let r := initializedReport p.value
    have child := piece_child_dimension g adm
    change 2+H.nV+H.nE ≤ childDimension G at child
    have fit : S≤D := by dsimp only [S,D]; omega
    have room := Island.ForkTagPotential.unit_bound H d unit
    obtain ⟨_,drop,total⟩ := Island.PositiveTagSelector.run_spec hn hm H d unit
    change Island.ForkTagPotential.size r.last.graph r.last.capacity+2*(r.forks+r.tags) ≤
      Island.ForkTagPotential.size H d at drop
    change Island.ForkTagPotential.size H d≤S at room
    have t : r.tags+1≤D+1 := by omega
    change r.ops+p.ops ≤ _
    exact total.trans (Nat.add_le_add (bill_mono fit) (Nat.mul_le_mul t (scanBudget_mono fit)))

/-- Traverse only actual positive columns. Coefficient multiplicities stay
compressed. A zero residual makes no call to the unit solver. -/
def onRun (hn : 2≤n) (hm : 2≤m) {S : Start G c l p} (r : ConeRun S) (adm : Admissible G l) :=
  collect (fun q : WeightedPiece S => piece hn hm q.piece adm) r.pieces

theorem onRun_work (hn : 2≤n) (hm : 2≤m) {S : Start G c l p} (r : ConeRun S) (adm : Admissible G l) :
    (onRun hn hm r adm).ops ≤ G.nE * budget (6*(2*childDimension G)) := by
  have h := collect_work (fun q : WeightedPiece S => piece hn hm q.piece adm) (fun q => piece_work hn hm _ adm) r.pieces
  exact h.trans (Nat.mul_le_mul_right _ (r.size S))

def run (hn : 2≤n) (hm : 2≤m) (S : Start G c l p) (adm : Admissible G l) :=
  onRun hn hm (coneRun S) adm

theorem run_work (hn : 2≤n) (hm : 2≤m) (S : Start G c l p) (adm : Admissible G l) :
    (run hn hm S adm).ops ≤ G.nE * budget (6*(2*childDimension G)) :=
  onRun_work hn hm (coneRun S) adm

def coefficient := 15360000020 * 53312^4 * 246 * 20^4

/-- Transfer the common generator budget to the size of the original input. -/
theorem cone_budget (G : Network n m) :
    let N := inputSize G
    let L := 1+Nat.clog 2 N
    G.nE*budget (6*(2*childDimension G)) ≤ coefficient*N^5*(N.sqrt+1)*L^13 := by
  let N := inputSize G
  let L := 1+Nat.clog 2 N
  let D := 2*childDimension G
  obtain ⟨sz,rt,lg⟩ := dims G
  change D≤6664*N*L^2 at sz
  change D.sqrt+1≤82*(N.sqrt+1)*L at rt
  change 1+Nat.clog 2 D≤17*L at lg
  have dp : 2≤D := by
    have dpos : 0<childDimension G := by unfold childDimension inputSize; positivity
    dsimp only [D]; omega
  have size : 8*D ≤ 53312*N*L^2 := (Nat.mul_le_mul_left 8 sz).trans_eq (by ring)
  have root : (8*D).sqrt+1≤246*(N.sqrt+1)*L := by
    have small : (8*D).sqrt+1≤3*(D.sqrt+1) := by
      apply Nat.succ_le_of_lt
      apply Nat.sqrt_lt'.2
      calc 8*D ≤ 9*D := by omega
           _ < 9*(D.sqrt+1)^2 := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_sqrt' D) (by decide)
           _ = _ := by ring
    exact small.trans ((Nat.mul_le_mul_left 3 rt).trans_eq (by ring))
  have logs : 1+Nat.clog 2 (8*D)≤20*L := by
    have a : Nat.clog 2 (8*D) ≤ 3+Nat.clog 2 D := by
      apply (Nat.le_pow_iff_clog_le (by decide : 1<2)).mp
      rw [pow_add]
      exact Nat.mul_le_mul (by decide) (Nat.le_pow_clog (by decide) D)
    have : 0<L := by dsimp [L]; omega
    omega
  have per := (budget_growth (s:=6*D) (x:=8*D) (by omega)).trans
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 15360000020 (Nat.pow_le_pow_left size 4)) root)
      (Nat.pow_le_pow_left logs 4))
  have edges : G.nE≤N := by dsimp [N,inputSize]; omega
  exact (Nat.mul_le_mul edges per).trans_eq (by unfold coefficient; ring)

/-- Uniform cost of opening, all fork and pure-edge probes, and the failed
final positive scan across the actual cone pieces, expressed in the original
input size. Full positive rescans can cost one extra factor of N. -/
theorem physical_work (hn : 2≤n) (hm : 2≤m) (S : Start G c l p) (adm : Admissible G l) :
    let N := inputSize G
    let L := 1+Nat.clog 2 N
    (run hn hm S adm).ops ≤ coefficient*N^5*(N.sqrt+1)*L^13 := by
  exact (run_work hn hm S adm).trans (cone_budget G)

end Multiflow.DoubleClique.ConePositiveTagWork

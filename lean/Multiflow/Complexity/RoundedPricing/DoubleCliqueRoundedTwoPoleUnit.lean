import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedLeafWork
import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedSquareVisits
import Multiflow.Complexity.Recursion.DoubleCliqueMixedUnitRate
import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueGeneratorReturnedRows

/-! Integral unit pieces for a network with two red terminals. The first
rounded label supplies the attained scalar. Each subsequent road pairing
tests a scalar and stops at its first successful candidate. -/
namespace Multiflow.DoubleClique.RoundedTwoPoleUnit
open Island OptimizedPricing GeneratorAssembly GeneratorChannels GeneratorUnitRate
open AlgorithmArithmeticSparse (Work)
open Island.RoundedMidpointLeaf
open private Island.RoundedLeafWork.roads from Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedLeafWork
open private Island.RoundedMidpointLeaf.scalar from Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedMidpointLeaf
open private Island.RoundedPositiveCalls.allowance_mono from Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedPositiveCalls
variable {r : ℕ} [NeZero r] {G : Network 2 r}

omit [NeZero r] in
private theorem even (c : Fin G.nE→ℕ) (four : UnitFour G c) : InnerEuler G c :=
  fun v h => by rw [four.2 v h]; decide

def unit (G : Network 2 r) (c : Fin G.nE→ℕ) (four : UnitFour G c)
    (fee : SquareFee r := fun _ _ => 0) : Work (ForkGridPhase.Answer G c 1) :=
  let seed := RoundedScalar.report (G:=G) (by decide : 0<2) (Nat.pos_of_ne_zero (NeZero.ne r)) c
  let roads := RoundedMidpointLeaf.square G c four.1 (even c four) seed.value.2
    (RoundedScalar.scalar_value _ _ _).symm fee
  ⟨roads.value,(seed.ops+fee G c)+roads.ops⟩

def queries (G : Network 2 r) (c : Fin G.nE→ℕ) (four : UnitFour G c) :
    List (SelectorPriceVisits.Query 2 r) :=
  let seed := RoundedScalar.report (G:=G) (by decide : 0<2) (Nat.pos_of_ne_zero (NeZero.ne r)) c
  ⟨G,c⟩ :: Visits.square G c (even c four) seed.value.2

theorem unit_fee (G : Network 2 r) (c : Fin G.nE→ℕ) (four : UnitFour G c) (fee : SquareFee r) :
    (unit G c four fee).value=(unit G c four).value ∧
    (unit G c four fee).ops=(unit G c four).ops+((queries G c four).map (fun q => fee q.1 q.2)).sum := by
  let seed := RoundedScalar.report (G:=G) (by decide : 0<2) (Nat.pos_of_ne_zero (NeZero.ne r)) c
  have diff := Visits.square_differential G c four.1 (even c four) seed.value.2
    (RoundedScalar.scalar_value _ _ _).symm fee
  refine ⟨diff.1,?_⟩
  simp only [unit,queries,List.map_cons,List.sum_cons,Nat.add_zero]
  rw [diff.2]
  ac_rfl

/-- A universal constant, independent of both the number of terminal
pairs and the original input capacities. -/
def coefficient := 11*(100000000128*2048)*9*2*3^6

theorem unit_work (G : Network 2 r) (c : Fin G.nE→ℕ) (four : UnitFour G c) :
    (unit G c four).ops≤unitRate coefficient 6 (dimension G) := by
  let D := dimension G
  let s := 3*D
  have dp : 0<D := by dsimp [D,dimension]; omega
  have fit : 1+3*G.nV+G.nE≤s := by dsimp [s,D,dimension]; omega
  have room : 1+G.nV+G.nE≤s := by omega
  let seed := RoundedScalar.report (G:=G) (by decide : 0<2) (Nat.pos_of_ne_zero (NeZero.ne r)) c
  have seedcost : seed.ops≤RoundedLeafWork.rate s :=
    (RoundedPositiveCalls.labels_cost (G:=G) (by decide : 0<2) (Nat.pos_of_ne_zero (NeZero.ne r)) c
      (fun i => (four.1 i).trans (by omega))).trans
      ((Island.RoundedPositiveCalls.allowance_mono room).trans (RoundedPositiveCalls.allowance_physical G s room))
  have deg : MidpointGridLeaf.Four G c := fun v h => (four.2 v h).le
  have roads := RoundedRoadWork.square_cost G c four.1 (even c four) seed.value.2
    (RoundedScalar.scalar_value _ _ _).symm
  rw [if_pos deg] at roads
  have joined := Nat.add_le_add seedcost (roads.trans (Island.RoundedLeafWork.roads G s fit))
  have slope : (1+(1+3*s))≤11*D := by dsimp [s]; omega
  have root : s.sqrt+1≤2*(D.sqrt+1) := by
    apply Nat.succ_le_of_lt
    apply Nat.sqrt_lt'.mpr
    calc s ≤ 4*D := by dsimp [s];omega
         _ < 4*(D.sqrt+1)^2 := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_sqrt' D) (by decide)
         _ = _ := by ring
  have log : 1+Nat.clog 2 s≤3*(1+Nat.clog 2 D) := by
    have low : Nat.clog 2 3≤2 := (Nat.le_pow_iff_clog_le (by decide : 1<2)).mp (by decide)
    exact (MixedTreeCredit.scaled_log 3 (le_refl D)).trans (Nat.mul_le_mul_right _ (by omega))
  change seed.ops+_≤_
  calc _ ≤ _ := joined
       _ = (1+(1+3*s))*RoundedLeafWork.rate s := by ring
       _ ≤ (11*D)*((100000000128*2048)*s^2*(2*(D.sqrt+1))*(3*(1+Nat.clog 2 D))^6) :=
         Nat.mul_le_mul slope (Nat.mul_le_mul (Nat.mul_le_mul_left _ root) (Nat.pow_le_pow_left log 6))
       _ = unitRate coefficient 6 (dimension G) := by dsimp only [unitRate,coefficient,s,D]; ring

def solver : FourSolver 2 r 1 := fun H d four =>
  let out := unit H d four
  ⟨out.value,0,0,out.ops⟩

/-- The native input is represented by its physical generator, with one
unit solve per positive residual, independent of its encoded multiplicity. -/
theorem piece_work {l : Fin G.nE→ℝ} (g : GeneratorCore.Piece G l) (adm : Admissible G l) :
    (physicalUnitPieceWith (by decide : 0<1) solver g adm).finishOps≤
      unitRate coefficient 6 (8*(2*childDimension G)) := by
  let hk : 0<1 := by decide
  let out := physicalUnitPieceWith hk solver g adm
  by_cases z : RawPaths.rewardUnits (ReserveCore.tails g.den g.paths)=0
  · have fees := (physicalUnitPieceWith_closed hk solver g adm z).2
    have h : out.finishOps=0 := congrArg (fun s => s.2.2.2.1) fees
    exact h.le.trans (Nat.zero_le _)
  · have fees := (physicalUnitPieceWith_live hk solver g adm z).2
    let H := FourGraph G g (unitRows g)
    let d := FourCap G g (unitRows g)
    have h : out.finishOps=(unit H d (piece_four_spec g adm).1).ops := congrArg (fun s => s.2.2.2) fees
    exact h.le.trans ((unit_work H d _).trans (GeneratorUnitRate.mono _ _ (dimension_le g adm)))

theorem generator_work {l : Fin G.nE→ℝ} {c : Fin G.nE→ℕ} {p : ℕ}
    {S : CapacityRays.Start G c l p} (rays : CapacityRays.ConeRun S) (adm : Admissible G l) :
    let N := inputSize G
    (rays.pieces.map (fun w => (physicalUnitPieceWith (by decide : 0<1) solver w.piece adm).finishOps)).sum≤
      GeneratorUnitRate.coefficient coefficient 6*N^4*(N.sqrt+1)*(1+Nat.clog 2 N)^13 := by
  let k := unitRate coefficient 6 (8*(2*childDimension G))
  let cost (w : CapacityRays.WeightedPiece S) := (physicalUnitPieceWith (by decide : 0<1) solver w.piece adm).finishOps
  have total (xs : List (CapacityRays.WeightedPiece S)) : (xs.map cost).sum≤xs.length*k := by
    induction xs with
    | nil => simp
    | cons w xs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      exact (Nat.add_le_add (piece_work w.piece adm) ih).trans_eq (Nat.add_comm ..)
  exact (total rays.pieces).trans ((Nat.mul_le_mul_right k (rays.size S)).trans (aggregate G coefficient 6))

end Multiflow.DoubleClique.RoundedTwoPoleUnit

import Multiflow.Algorithm.Recursion.DoubleCliqueClassifiedOriginalRates
import Multiflow.Complexity.Recursion.DoubleCliqueGeneratorUnitRate

/-! Bound the entire original-input execution by a uniform rate of its
actual unit solver. The same unit call returns the half-grid counts used
by the physical inverse map and the operation count summed here. -/
namespace Multiflow.DoubleClique.ClassifiedOriginal
open CapacityRays Island GeneratorChannels CapacityReduction SparseCapacityReduction RawPaths
open private pieceWith assembleWith unitSolver from Multiflow.Algorithm.Recursion.DoubleCliqueClassifiedOriginal
open private initial check_initial from Multiflow.Optimization.Pricing.DoubleCliqueSparseGeneral
open private admissible from Multiflow.Algorithm.UnitReduction.DoubleCliqueSparseCapacityReduction
variable {n m p : ℕ} {G : Network n m} {c : Fin G.nE→ℕ} {l : Fin G.nE→ℝ}

/-- A bound on the operation field of the supplied computation. -/
def UnitBound (solve : UnitMethod n m) (C e : ℕ) : Prop :=
  ∀ H d normal, (solve H d normal).ops≤GeneratorUnitRate.unitRate C e (GeneratorUnitRate.dimension H)

private theorem piece_unit_work (solve : UnitMethod n m) {C e : ℕ} (bound : UnitBound solve C e)
    (g : GeneratorCore.Piece G l) (adm : Admissible G l) :
    (pieceWith solve g adm).unitOps≤GeneratorUnitRate.unitRate C e (8*(2*childDimension G)) := by
  let solver := unitSolver solve
  let hk : 0<2 := by decide
  let r := physicalUnitPieceWith hk solver g adm
  change r.finishOps≤_
  by_cases z : rewardUnits (ReserveCore.tails g.den g.paths)=0
  · have fees := (physicalUnitPieceWith_closed hk solver g adm z).2
    have h : r.finishOps=0 := congrArg (fun s => s.2.2.2.1) fees
    rw [h];exact Nat.zero_le _
  · have fees := (physicalUnitPieceWith_live hk solver g adm z).2
    let H := FourGraph G g (unitRows g)
    let d := FourCap G g (unitRows g)
    let normal := (piece_four_spec g adm).1
    have h : r.finishOps=(solve H d normal).ops := congrArg (fun s => s.2.2.2) fees
    exact h.le.trans ((bound H d normal).trans (GeneratorUnitRate.mono C e (GeneratorUnitRate.dimension_le g adm)))

theorem assembleWith_unit_work (solve : UnitMethod n m) {C e : ℕ} (bound : UnitBound solve C e)
    {S : Start G c l p} (r : ConeRun S) (adm : Admissible G l) :
    let N := inputSize G
    (assembleWith solve r adm).unitOps≤GeneratorUnitRate.coefficient C e*N^4*(N.sqrt+1)*(1+Nat.clog 2 N)^(7+e) := by
  let fee := fun w : WeightedPiece S => (pieceWith solve w.piece adm).unitOps
  let rate := GeneratorUnitRate.unitRate C e (8*(2*childDimension G))
  have total (xs : List (WeightedPiece S)) : (xs.map fee).sum≤xs.length*rate := by
    induction xs with
    | nil => simp
    | cons w xs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      exact (Nat.add_le_add (piece_unit_work solve bound w.piece adm) ih).trans_eq (Nat.add_comm ..)
  simpa only [assembleWith,List.map_map,Function.comp_def,fee] using
    (total r.pieces).trans ((Nat.mul_le_mul_right rate (r.size S)).trans (GeneratorUnitRate.aggregate G C e))

theorem eulerWith_unit_work (solve : UnitMethod n m) {C e : ℕ} (bound : UnitBound solve C e)
    (G : Network n m) (c : Fin G.nE→ℕ) (eu : InnerEuler G c) :
    let N := inputSize G
    (eulerWith solve G c eu).unitOps≤GeneratorUnitRate.coefficient C e*N^4*(N.sqrt+1)*(1+Nat.clog 2 N)^(7+e) := by
  unfold eulerWith
  dsimp only
  split
  · exact Nat.zero_le _
  · apply assembleWith_unit_work solve bound

/-- Uniform constants for the nine-halves bound, including normalization,
the initial physical LP, inverse reads, and the original doubling pass. -/
def totalCoefficient (C e : ℕ) := GeneratorUnitRate.coefficient C e+overheadCoefficient+33

def totalBudget (C e : ℕ) (G : Network n m) :=
  let s := 3+G.nV+G.nE
  totalCoefficient C e*(s^4*(s.sqrt+1)*(1+Nat.clog 2 s)^(max 11 (7+e)))

private theorem collect_budget (G : Network n m) (C e : ℕ) :
    let N := inputSize G
    GeneratorUnitRate.coefficient C e*N^4*(N.sqrt+1)*(1+Nat.clog 2 N)^(7+e)+overheadBudget G+G.nE≤totalBudget C e G := by
  let N := inputSize G
  let s := 3+G.nV+G.nE
  let L := 1+Nat.clog 2 s
  let W := s^4*(s.sqrt+1)*L^(max 11 (7+e))
  have ns : N≤s := by dsimp [N,s,inputSize];omega
  have sp : 0<s := by dsimp [s];omega
  have lp : 0<L := by dsimp [L];omega
  have unit : N^4*(N.sqrt+1)*(1+Nat.clog 2 N)^(7+e)≤W := Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.pow_le_pow_left ns 4) (Nat.add_le_add_right (Nat.sqrt_le_sqrt ns) 1))
    ((Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.clog_mono_right 2 ns) 1) (7+e)).trans
      (Nat.pow_le_pow_right lp (Nat.le_max_right ..)))
  have overhead : s^4*(s.sqrt+1)*L^11≤W := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right lp (Nat.le_max_left ..))
  have floor : s≤W := by
    have h : s≤s^4 := by simpa only [pow_one] using Nat.pow_le_pow_right sp (by decide : 1≤4)
    exact h.trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
      (Nat.le_mul_of_pos_right _ (pow_pos lp _)))
  have edges : G.nE≤s := by dsimp [s];omega
  have a := Nat.mul_le_mul_left (GeneratorUnitRate.coefficient C e) unit
  have b := Nat.mul_le_mul_left overheadCoefficient overhead
  change GeneratorUnitRate.coefficient C e*N^4*(N.sqrt+1)*(1+Nat.clog 2 N)^(7+e)+
    (overheadCoefficient*(s^4*(s.sqrt+1)*L^11)+32)+G.nE≤(GeneratorUnitRate.coefficient C e+overheadCoefficient+33)*W
  nlinarith only [a,b,edges,floor,sp]

theorem eulerWith_total (hn : 0<n) (hm : 0<m) (solve : UnitMethod n m) {C e : ℕ}
    (bound : UnitBound solve C e) (G : Network n m) (c : Fin G.nE→ℕ) (eu : InnerEuler G c) :
    (eulerWith solve G c eu).toCharges.ops≤totalBudget C e G := by
  apply (eulerWith_work hn hm solve G c eu).trans
  have unit := eulerWith_unit_work solve bound G c eu
  exact (Nat.add_le_add_right unit _).trans ((Nat.le_add_right _ G.nE).trans (collect_budget G C e))

theorem generalWith_total (hn : 0<n) (hm : 0<m) (solve : UnitMethod n m) {C e : ℕ}
    (bound : UnitBound solve C e) (G : Network n m) (c : Fin G.nE→ℕ) :
    (generalWith solve G c).toCharges.ops≤totalBudget C e G := by
  let d := StrongSparseSpectrum.doubledTable (G:=G) c
  let even := (StrongSparseSpectrum.doubledTable_eq c).symm ▸ innerEuler_doubleCapacity c
  have unit := eulerWith_unit_work solve bound G d even
  exact (generalWith_work hn hm solve G c).trans ((Nat.add_le_add_right (Nat.add_le_add_right unit _) _).trans
    (collect_budget G C e))

/-- The specialized classified entry preserves exactly the cost of the
unit program selected by the public solver. -/
theorem classified_general_total (hn : 2≤n) (hm : 2≤m) (classify : AlgorithmCorrect.Classified n m)
    {C e : ℕ} (bound : UnitBound (ClassifiedWarmBridge.solve hn hm classify) C e)
    (G : Network n m) (c : Fin G.nE→ℕ) :
    (general hn hm classify G c).toCharges.ops≤totalBudget C e G :=
  generalWith_total (by omega) (by omega) _ bound G c

end Multiflow.DoubleClique.ClassifiedOriginal

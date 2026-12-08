import Multiflow.Algorithm.Recursion.DoubleCliqueMixedExecutionRate
import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeGateSeed

/-! One measured scalar gives the exact opening price. All original
vertices enter the first queue, including isolated named terminals. -/
namespace Multiflow.DoubleClique.Island.MixedSharp
open AlgorithmArithmeticSparse GeneratorAssembly OptimizedPricing
open BridgeMassOrder (score)
open BridgeGateQueue (Seed)
open MixedTreeCredit (potential)
open private attained from Multiflow.Algorithm.UnitReduction.DoubleCliqueForkGridPhase
variable {n m : ℕ} {G : Network n m}

def unitCoefficient := MixedExecutionRate.coefficient+1280000010

private def shape (B : ℕ) := B^3*(B.sqrt+1)*(1+Nat.clog 2 B)^4

private theorem initial_work (pn : 0<n) (pm : 0<m) (c : Fin G.nE→ℕ) (unit : ∀e,c e≤1) :
    (BoundedQuery.scalarReport (G:=G) pn pm c).ops+(2*G.nV+8)≤1280000010*shape (GeneratorUnitRate.dimension G) := by
  let s := 1+G.nV+G.nE
  let B := GeneratorUnitRate.dimension G
  have ds : s≤B := by dsimp [B,s,GeneratorUnitRate.dimension];omega
  have pos : 1≤B := by dsimp [B,GeneratorUnitRate.dimension];omega
  have v : G.nV≤B := by dsimp [B,GeneratorUnitRate.dimension];omega
  have scalar := BoundedQuery.scalarReport_physical (G:=G) pn pm c (fun e => (unit e).trans (by omega))
  have d : s^2≤B^3 := (Nat.pow_le_pow_left ds 2).trans (Nat.pow_le_pow_right pos (by decide))
  have fee : (BoundedQuery.scalarReport (G:=G) pn pm c).ops≤1280000000*shape B :=
    scalar.trans ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ d)
      (Nat.add_le_add_right (Nat.sqrt_le_sqrt ds) 1))
      (Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.clog_mono_right 2 ds) 1) 4)).trans_eq (by unfold shape;ring))
  have sizes : B≤shape B := by
    unfold shape
    have cube : B≤B^3 := by simpa using Nat.pow_le_pow_right pos (by decide : 1≤3)
    exact cube.trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
      (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))))
  have pay : 2*G.nV+8≤10*shape B := by omega
  change _≤1280000010*shape B
  omega

abbrev RootRun (pn : 0<n) (pm : 0<m) (G : Network n m) (c : Fin G.nE→ℕ) :=
  ∀ (seed : Seed pn pm G c) (b : ℕ),score G c≤b → 1+G.nV+11*G.nE≤20*(b+1) →
    {out : Work (UnitCleanup.Rows G c 2) //
      out.ops≤potential (MixedExecutionRate.K (b+1)) (MixedExecutionRate.Q (b+1)) b seed.vs.length}

def start (pn : 0<n) (pm : 0<m) (c : Fin G.nE→ℕ) (normal : UnitFour G c)
    (run : RootRun pn pm G c) : {r : Work (UnitCleanup.Rows G c 2) //
      r.ops≤GeneratorUnitRate.unitRate unitCoefficient 4 (GeneratorUnitRate.dimension G)} := by
  let b := G.nV+11*G.nE
  let B := GeneratorUnitRate.dimension G
  let initial := BoundedQuery.scalarReport (G:=G) pn pm c
  let seed : Seed pn pm G c := ⟨List.finRange G.nV,initial.value,fun v gone => (gone (List.mem_finRange v)).elim,
    attained pn pm (BoundedQuery.scalarReport_value pn pm c).symm⟩
  have fits : score G c≤b := by
    have cap : (∑j,c j)≤G.nE := (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => normal.1 j)).trans_eq (by simp)
    have ord := ForkTagPotential.mass_le G c
    rw [ForkTagPotential.mass_eq] at ord
    dsimp only [score,b]
    omega
  have eq : b+1=B := by dsimp [b,B,GeneratorUnitRate.dimension];omega
  let ans := run seed b fits (by dsimp [b];omega)
  refine ⟨⟨ans.val.value,initial.ops+(2*G.nV+8)+ans.val.ops⟩,?_⟩
  have num : seed.vs.length≤B := by change (List.finRange G.nV).length≤B;rw [List.length_finRange];exact Nat.le_of_lt (by dsimp [B,GeneratorUnitRate.dimension];omega)
  have rate := MixedExecutionRate.potential_rate (b:=b) (B:=b+1) (q:=seed.vs.length) le_rfl (num.trans_eq eq.symm)
  have tree := ans.property.trans (rate.trans_eq (congrArg (GeneratorUnitRate.unitRate MixedExecutionRate.coefficient 4) eq))
  have openFee := initial_work pn pm c normal.1
  change initial.ops+(2*G.nV+8)≤1280000010*shape B at openFee
  change ans.val.ops≤GeneratorUnitRate.unitRate MixedExecutionRate.coefficient 4 B at tree
  change initial.ops+(2*G.nV+8)+ans.val.ops≤GeneratorUnitRate.unitRate unitCoefficient 4 B
  exact (Nat.add_le_add openFee tree).trans_eq (by unfold GeneratorUnitRate.unitRate unitCoefficient shape;ring)

end Multiflow.DoubleClique.Island.MixedSharp

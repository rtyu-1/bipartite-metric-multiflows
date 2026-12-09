import Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialBasis
import Multiflow.Optimization.SupportReduction.AlgorithmArithmeticBasicAnswer

/-! Each kind of numerical result submitted by an initial LP solver can
be decoded into the Model I constructor interface. The feasible branch
computes its own arc numerators; both branches check the original graph. -/
namespace Multiflow.AlgorithmArithmetic.InitialBox.Physical
open AlgorithmCertificate AlgorithmCertificate.LP AlgorithmArithmetic.ModelI
variable {G : Instance}

inductive Candidate (G : Instance) where
  | minor (b : CertifiedMinor G)
  | separator (y : Row G → ℚ)

def Candidate.decode (c : Candidate G) : Option (BasicAnswer G) :=
  match c with
  | .minor b => b.decode?.map fun v=>.feasible v.point v.basis v.det v.inverse
  | .separator y =>
    let d := dualOfRows y
    if valid : checkDual G d=true then some (.infeasible d valid) else none

theorem Candidate.minor_accepted (b : CertifiedMinor G) :
    (Candidate.minor b).decode.isSome=true ↔ (∀ i : Fin b.rank,0≤b.table[i.val]) ∧
      Balances (b.numer b.table) b.denominator ∧ Capacities (b.numer b.table) b.denominator := by
  rw [← b.accepts]
  dsimp only [Candidate.decode]
  cases b.decode? <;> rfl

theorem Candidate.separator_accepted (y : Row G → ℚ) :
    (Candidate.separator y).decode.isSome=true ↔ Farkas y := by
  rw [farkas_iff]
  unfold Candidate.decode
  dsimp only
  split <;> simp_all

end Multiflow.AlgorithmArithmetic.InitialBox.Physical

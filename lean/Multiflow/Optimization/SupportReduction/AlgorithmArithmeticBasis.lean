import Multiflow.Optimization.Pricing.AlgorithmArithmeticInput
import Mathlib.Data.Matrix.Mul

/-! Recover the exact linear numerator formulas from a physical arc/slack
basis. The certificate uses integer equalities; the numerical residue pass
only needs the signed adjugate's stored rows. -/
namespace Multiflow.AlgorithmArithmetic.Residue
open AlgorithmFlow AlgorithmCertificate.LP Matrix
variable {G : Instance} {P : ArcPoint G}

inductive Column (G : Instance)
  | arc (a : AlgorithmCertificate.LP.Arc G)
  | slack (e : Fin G.nE)

def Column.entry (c : Column G) (r : Row G) : ℤ :=
  match c with
  | .arc a => coefficient r a
  | .slack e => match r with
    | .capacity j => if e=j then 1 else 0
    | .balance _ _ => 0

structure Basis (P : ArcPoint G) where
  rank : Nat
  row : Fin rank → Row G
  column : Fin rank → Column G
  scaled : Fin rank → ℤ
  index : Commodity → AlgorithmFlow.Arc G → Option (Fin rank)
  identifies : ∀ k a,(P.numerator k a:ℤ)=((index k a).map scaled).getD 0
  equation : (Matrix.of (fun i j => (column j).entry (row i))) *ᵥ scaled =
    (P.denominator:ℤ) • (fun i=> (row i).rhs)

def Basis.matrix (b : Basis P) : Matrix (Fin b.rank) (Fin b.rank) ℤ :=
  Matrix.of (fun i j=>(b.column j).entry (b.row i))

private theorem eval_terms {p : Nat} (A : Fin p → ℤ) (row : Fin p → Row G) (f : Row G → ℤ) :
    linear f ((List.finRange p).map (fun j => (⟨A j,row j⟩ : Term G))) =
      ∑ j,A j*f (row j) := by
  have all (xs : List (Fin p)) : linear f (xs.map (fun j=>(⟨A j,row j⟩:Term G))) =
      (xs.map (fun j=>A j*f (row j))).sum := by
    induction xs with
    | nil => rfl
    | cons j xs ih => simp [linear,ih]
  rw [all,←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]

/-- Checking the integer left inverse suffices. It can be the adjugate
when the denominator is the absolute basis determinant. -/
def Basis.numeratorMap (b : Basis P) (adj : Matrix (Fin b.rank) (Fin b.rank) ℤ)
    (left : adj*b.matrix = (P.denominator:ℤ) • 1) : NumeratorMap P where
  terms k a :=
    match b.index k a with
    | none => []
    | some i => (List.finRange b.rank).map fun j=>⟨adj i j,b.row j⟩
  valid k a := by
    have eq := congrArg (adj.mulVec) b.equation
    change adj *ᵥ (b.matrix *ᵥ b.scaled) = adj *ᵥ ((P.denominator:ℤ) • (fun i=>(b.row i).rhs)) at eq
    rw [Matrix.mulVec_mulVec,left,Matrix.smul_mulVec_assoc,Matrix.one_mulVec,Matrix.mulVec_smul] at eq
    rw [b.identifies]
    cases ix : b.index k a with
    | none => rfl
    | some i =>
      simp only [Option.map_some,Option.getD_some,eval_terms]
      have atI := congrFun eq i
      change (P.denominator:ℤ)*b.scaled i=(P.denominator:ℤ)*(∑ j,adj i j*(b.row j).rhs) at atI
      exact ((mul_left_cancel₀ (by exact_mod_cast P.positive.ne') atI)).symm

end Multiflow.AlgorithmArithmetic.Residue

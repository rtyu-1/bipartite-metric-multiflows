import Multiflow.Complexity.Registers.DoubleCliquePolynomialWidths

/-! The CG recurrence, the initial dot product, and both sparse matrix
passes use polynomially many bits at every recursive price call. -/
namespace Multiflow.DoubleClique.PolynomialWidths
open Multiflow.AlgorithmArithmeticCG OptimizedPricing.RecursivePriceScope
open private Bounded const add mul pow maximum cg_solution from Multiflow.Complexity.Registers.DoubleCliquePolynomialWidths

private def sparseMaximum (S : ℕ) := max (prepareBits S) (max (multiplyBits S) (initialDotBits S))
def priceWidth (N : ℕ) := max (cgBits (leafSpace N)) (sparseMaximum (leafSpace N))

local macro "bound_terms" : tactic => `(tactic|
  repeat' first
    | with_reducible assumption
    | with_reducible apply const
    | with_reducible apply add (by assumption)
    | with_reducible apply mul
    | with_reducible apply pow
    | with_reducible apply maximum (by assumption))

theorem price_polynomial : ∃ C k : ℕ,∀N,priceWidth N≤C*(1+N)^k := by
  let s := fun N : ℕ => 1+N
  have positive (i) : 0<s i := by dsimp [s]; omega
  have base : Bounded s (fun N => N) := ⟨1,1,fun i => by simp [s]⟩
  have leaf : Bounded s (fun i => leafSpace i) := by
    unfold leafSpace beforeSquare; bound_terms
  have dim : Bounded s (fun i => lifted (leafSpace i)) := by unfold lifted; bound_terms
  have state : Bounded s (fun i => stateBits (leafSpace i)) := by unfold stateBits; bound_terms
  have inp : Bounded s (fun i => inputBits (leafSpace i)) := by unfold inputBits; bound_terms
  have mat : Bounded s (fun i => matrixBits (leafSpace i)) := by
    unfold matrixBits OptimizedPricing.SparseNewton.systemBits; bound_terms
  let d := fun i => lifted (leafSpace i)
  let A := fun i => matrixBits (leafSpace i)
  have sol : Bounded s (fun i => TraceBits.solutionBits (d i) (d i) (A i)) := cg_solution positive dim dim mat
  have res : Bounded s (fun i => TraceBits.residualBits (d i) (d i) (A i)) := by
    unfold TraceBits.residualBits; bound_terms
  have norm : Bounded s (fun i => TraceBits.normBits (d i) (d i) (A i)) := by
    unfold TraceBits.normBits; bound_terms
  have search : Bounded s (fun i => TraceBits.searchBits (d i) (d i) (A i)) := by
    unfold TraceBits.searchBits TraceBits.increment; bound_terms
  have prepare : Bounded s (fun i => prepareBits (leafSpace i)) := by unfold prepareBits; bound_terms
  have times : Bounded s (fun i => multiplyBits (leafSpace i)) := by
    dsimp only [multiplyBits]; bound_terms
  have initial : Bounded s (fun i => initialDotBits (leafSpace i)) := by unfold initialDotBits; bound_terms
  have cg : Bounded s (fun i => cgBits (leafSpace i)) := recursive_cg_polynomial
  exact maximum positive cg (maximum positive prepare (maximum positive times initial))

theorem price_covers (N : ℕ) :
    cgBits (leafSpace N)≤priceWidth N ∧ prepareBits (leafSpace N)≤priceWidth N ∧
    multiplyBits (leafSpace N)≤priceWidth N ∧ initialDotBits (leafSpace N)≤priceWidth N :=
  ⟨le_max_left ..,(le_max_left ..).trans (le_max_right ..),
    ((le_max_left ..).trans (le_max_right ..)).trans (le_max_right ..),
    ((le_max_right ..).trans (le_max_right ..)).trans (le_max_right ..)⟩

end Multiflow.DoubleClique.PolynomialWidths

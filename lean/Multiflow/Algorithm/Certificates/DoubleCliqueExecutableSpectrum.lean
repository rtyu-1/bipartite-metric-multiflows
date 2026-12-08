import Multiflow.Results.Fractionality.DoubleCliqueExact
import Multiflow.Algorithm.Recursion.DoubleCliqueStrongSparseSpectrum

/-! Executable sharp-grid path tables for all pairs of nonempty terminal
parts. The exact-spectrum theorem proves that the unit search terminates.
The early grid conversion is metered, the general search is not polynomially
bounded. All parameters of the public functions are original input data or
erased proofs of conditions on that input. -/
namespace Multiflow.DoubleClique.AlgorithmFinal
open GeneratorAssembly StrongSparseSpectrum
variable {n m : ℕ}

private theorem half (a : 3≤n) (b : 3≤m) : HalfCores n m := by
  have e := (exact_spectrum n m (by omega) (by omega)).1.1.2
  have big : ¬ n+m≤3 := by omega
  have both : ¬min n m≤2 := by omega
  simp only [denominators,if_neg big,if_neg both] at e
  exact Island.eulerBound_iff_unitFour.mp e

def solveEulerStrong (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE → ℕ)
    (eu : InnerEuler G c) : SmallPartCapacity.Output G c (denominators n m).1 :=
  eulerWith hn hm half G c eu

def solveGeneralStrong (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE → ℕ) :
    SmallPartCapacity.Output G c (denominators n m).2 :=
  generalWith hn hm half G c

end Multiflow.DoubleClique.AlgorithmFinal

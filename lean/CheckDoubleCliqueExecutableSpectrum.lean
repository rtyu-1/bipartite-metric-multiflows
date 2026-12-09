import Multiflow.Algorithm.Certificates.DoubleCliqueExecutableSpectrum
import Mathlib.Logic.Equiv.Fin.Basic

/-! Execute both original-input sharp solvers on each side of the
terminal-size dispatch. All vertices are terminals and the physical edge
table is empty. -/
namespace ExecutableSpectrumCheck
open Multiflow.DoubleClique

private def empty (n m : ℕ) : Network n m where
  nV := n+m
  nE := 0
  edge := Fin.elim0
  terminal := finSumFinEquiv
  terminal_injective := finSumFinEquiv.injective

private def capacities (n m : ℕ) : Fin (empty n m).nE → ℕ := Fin.elim0

private theorem even (n m : ℕ) : InnerEuler (empty n m) (capacities n m) := by
  intro v ordinary
  exact (ordinary (finSumFinEquiv.symm v) (finSumFinEquiv.apply_symm_apply v).symm).elim

private def eulerRows (n m : ℕ) (hn : 0<n) (hm : 0<m) :=
  (AlgorithmFinal.solveEulerStrong hn hm (empty n m) (capacities n m) (even n m)).val

private def generalRows (n m : ℕ) (hn : 0<n) (hm : 0<m) :=
  (AlgorithmFinal.solveGeneralStrong hn hm (empty n m) (capacities n m)).val

#guard (eulerRows 1 1 (by decide) (by decide)).isEmpty
#guard (generalRows 1 1 (by decide) (by decide)).isEmpty
#guard (eulerRows 3 3 (by decide) (by decide)).isEmpty
#guard (generalRows 3 3 (by decide) (by decide)).isEmpty

end ExecutableSpectrumCheck

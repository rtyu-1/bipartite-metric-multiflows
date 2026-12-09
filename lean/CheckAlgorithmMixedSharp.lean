import AlgorithmMixedSharp
import Mathlib.Logic.Equiv.Fin.Basic

/-! Exercise the complete original-input reports on empty edge tables
at two different arities. The default build also runs the positive
generator and rich-shore physical edge ID regressions. -/
namespace Multiflow.DoubleClique.AlgorithmFinal.MixedSharpChecks

open RawPaths

private def empty (n m : ℕ) : Network n m where
  nV := n+m
  nE := 0
  edge := Fin.elim0
  terminal := finSumFinEquiv
  terminal_injective := finSumFinEquiv.injective

private theorem even (n m : ℕ) : InnerEuler (empty n m) Fin.elim0 := by
  intro v ordinary
  let tags : Terminal n m ≃ Fin (n+m) := finSumFinEquiv
  exact (ordinary (tags.symm v) (tags.apply_symm_apply v).symm).elim

#guard
  let G := empty 3 3
  let r := eulerStrongReport (by decide) (by decide) G Fin.elim0 (even 3 3)
  r.answer.val.isEmpty && OutputCheck.check G Fin.elim0 2 [] 1 Fin.elim0 && r.doublingOps == 0

#guard
  let G := empty 1 1
  let r := generalStrongReport (by decide) (by decide) G Fin.elim0
  r.answer.val.isEmpty && OutputCheck.check G Fin.elim0 4 [] 1 Fin.elim0 && r.doublingOps == 0

end Multiflow.DoubleClique.AlgorithmFinal.MixedSharpChecks

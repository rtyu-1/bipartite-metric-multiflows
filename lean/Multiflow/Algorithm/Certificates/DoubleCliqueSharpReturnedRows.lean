import Multiflow.Algorithm.Certificates.DoubleCliqueLargeReturnedRows
import Multiflow.Algorithm.UnitReduction.DoubleCliqueSmallPartReturnedRows

/-! Number of original-edge path records returned by the sharp-grid solvers
for every pair of nonempty terminal parts. -/
namespace Multiflow.DoubleClique.AlgorithmFinal

variable {p q : ℕ}

private theorem cast_length {G : Network p q} {c : Fin G.nE → ℕ} {a b : ℕ}
    (eq : a=b) (r : SmallPartCapacity.Output G c a) :
    (cast (congrArg (SmallPartCapacity.Output G c) eq) r).val.length = r.val.length := by
  subst b
  rfl

theorem solveEulerStrong_length (hp : 0 < p) (hq : 0 < q) (G : Network p q)
    (c : Fin G.nE → ℕ) (even : InnerEuler G c) :
    (solveEulerStrong hp hq G c even).val.length ≤ 5 * G.nE^2 := by
  by_cases small : min p q ≤ 2
  · have bound := SmallPartCapacity.solveEuler_length hp hq small
      StrongBackendDispatch.solve StrongBackendDispatch.checked G c even
    have room : 3 * G.nE^2 ≤ 5 * G.nE^2 := by omega
    have den : 1 = (denominators p q).1 := by
      unfold denominators
      split <;> simp [*,small]
    simpa only [solveEulerStrong, StrongSparseSpectrum.eulerWith, dif_pos small, eq_mpr_eq_cast] using
      (cast_length den (SmallPartCapacity.solveEuler hp hq small StrongBackendDispatch.solve
        StrongBackendDispatch.checked G c even)).le.trans (bound.trans room)
  · exact GeneratorReturnedRows.large_euler hp hq small c even

theorem solveGeneralStrong_length (hp : 0 < p) (hq : 0 < q) (G : Network p q)
    (c : Fin G.nE → ℕ) :
    (solveGeneralStrong hp hq G c).val.length ≤ 5 * G.nE^2 := by
  by_cases small : min p q ≤ 2
  · have bound := SmallPartCapacity.solveGeneral_length hp hq small
      StrongBackendDispatch.solve StrongBackendDispatch.checked G c
    have room : 3 * G.nE^2 ≤ 5 * G.nE^2 := by omega
    have den : (if p+q ≤ 3 then 1 else 2) = (denominators p q).2 := by
      unfold denominators
      split <;> simp [*,small]
    simpa only [solveGeneralStrong, StrongSparseSpectrum.generalWith, dif_pos small, eq_mpr_eq_cast] using
      (cast_length den (SmallPartCapacity.solveGeneral hp hq small StrongBackendDispatch.solve
        StrongBackendDispatch.checked G c)).le.trans (bound.trans room)
  · exact GeneratorReturnedRows.large_general hp hq small c

end Multiflow.DoubleClique.AlgorithmFinal

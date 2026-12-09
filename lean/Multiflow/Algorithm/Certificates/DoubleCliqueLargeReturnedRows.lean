import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueGeneratorReturnedRows
import Multiflow.Algorithm.PathRecovery.DoubleCliqueGridHitPathCount
import Multiflow.Algorithm.Certificates.DoubleCliqueExecutableSpectrum

/-! On the immediate grid return the converter preserves the length of the
compact physical certificate. On a miss the writer concatenates the
positive generator rows. Both branches return the table bounded below. -/
namespace Multiflow.DoubleClique.GeneratorReturnedRows

open GeneratorAssembly Island CapacityRays
open private initial check_initial from Multiflow.Optimization.Pricing.DoubleCliqueSparseGeneral
open private SparseCapacityReduction.admissible from Multiflow.Algorithm.UnitReduction.DoubleCliqueSparseCapacityReduction
open private ClassifiedOriginal.assembleWith from Multiflow.Algorithm.Recursion.DoubleCliqueClassifiedOriginal
open private StrongSparseSpectrum.largeEuler StrongSparseSpectrum.leaf from Multiflow.Algorithm.Recursion.DoubleCliqueStrongSparseSpectrum
open private AlgorithmFinal.half from Multiflow.Algorithm.Certificates.DoubleCliqueExecutableSpectrum

variable {n m k : ℕ} {G : Network n m}

theorem sharp_run (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (leaf : SharpUnitMethod.Method hn hm k)
    (c : Fin G.nE → ℕ) (eu : InnerEuler G c) :
    (OriginalSharpPhases.run hn hm hk leaf c eu).answer.val.length ≤ (1+2*k)*G.nE^2 := by
  let cert := StrongBackendDispatch.certified G c
  unfold OriginalSharpPhases.run
  dsimp only
  cases hit : (GridReweight.attempt hk c cert.value.val cert.value.property).value with
  | some answer =>
    change answer.val.length ≤ _
    rw [GridReweight.attempt_length_of_hit (G:=G) hk c cert.value.val cert.value.property hit]
    have size := StrongBackendDispatch.positive_length_sq (G:=G) (by omega : 0<n) (by omega : 0<m) c
    exact size.trans (by rw [Nat.add_mul,Nat.one_mul]; omega)
  | none =>
    exact sharp_fallback hn hm hk leaf c eu (initial G cert.value.val)
      (check_initial G c _ cert.value.property)

theorem charged_euler (hn : 0<n) (hm : 0<m) (solve : ClassifiedOriginal.UnitMethod n m)
    (c : Fin G.nE→ℕ) (eu : InnerEuler G c) :
    (ClassifiedOriginal.eulerWith solve G c eu).answer.val.length ≤ 5*G.nE^2 := by
  let cert := StrongBackendDispatch.certified G c
  unfold ClassifiedOriginal.eulerWith
  dsimp only
  cases hit : (GridReweight.attempt (by decide : 0<2) c cert.value.val cert.value.property).value with
  | some answer =>
    change answer.val.length ≤ _
    rw [GridReweight.attempt_length_of_hit (G:=G) (by decide : 0<2) c cert.value.val cert.value.property hit]
    have size := StrongBackendDispatch.positive_length_sq (G:=G) hn hm c
    exact size.trans (by omega)
  | none =>
    let a := initial G cert.value.val
    let ok := check_initial G c _ cert.value.property
    exact charged_assembled solve (SparseCapacityReduction.prepareCone c eu a ok).generators
      (SparseCapacityReduction.admissible a ok)

theorem charged_general (hn : 0<n) (hm : 0<m) (solve : ClassifiedOriginal.UnitMethod n m)
    (c : Fin G.nE→ℕ) : (ClassifiedOriginal.generalWith solve G c).answer.val.length ≤ 5*G.nE^2 :=
  charged_euler (G:=G) hn hm solve (StrongSparseSpectrum.doubledTable (G:=G) c)
    ((StrongSparseSpectrum.doubledTable_eq (G:=G) c).symm ▸ innerEuler_doubleCapacity (G:=G) c)

theorem large_euler (hn : 0<n) (hm : 0<m) (large : ¬min n m≤2)
    (c : Fin G.nE→ℕ) (eu : InnerEuler G c) :
    (AlgorithmFinal.solveEulerStrong hn hm G c eu).val.length ≤ 5*G.nE^2 := by
  have a : 3≤n := by omega
  have b : 3≤m := by omega
  simp only [AlgorithmFinal.solveEulerStrong,StrongSparseSpectrum.eulerWith,dif_neg large,if_neg large]
  exact sharp_run (G:=G) (by omega) (by omega) (by decide : 0<2)
    (StrongSparseSpectrum.leaf (by omega) (by omega) (AlgorithmFinal.half a b)) c eu

theorem large_general (hn : 0<n) (hm : 0<m) (large : ¬min n m≤2)
    (c : Fin G.nE→ℕ) :
    (AlgorithmFinal.solveGeneralStrong hn hm G c).val.length ≤ 5*G.nE^2 := by
  have a : 3≤n := by omega
  have b : 3≤m := by omega
  simp only [AlgorithmFinal.solveGeneralStrong,StrongSparseSpectrum.generalWith,dif_neg large,if_neg large]
  exact sharp_run (G:=G) (by omega) (by omega) (by decide : 0<2)
    (StrongSparseSpectrum.leaf (by omega) (by omega) (AlgorithmFinal.half a b))
    (StrongSparseSpectrum.doubledTable (G:=G) c)
    ((StrongSparseSpectrum.doubledTable_eq (G:=G) c).symm ▸ innerEuler_doubleCapacity (G:=G) c)

end Multiflow.DoubleClique.GeneratorReturnedRows

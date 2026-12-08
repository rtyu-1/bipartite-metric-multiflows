import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedOriginalSolver
import Multiflow.Algorithm.PathRecovery.DoubleCliqueGridHitPathCount
import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueGeneratorReturnedRows

namespace Multiflow.DoubleClique.RoundedOriginalSolver

open CompactTightSystem GeneratorAssembly ClassifiedOriginal Island Island.EdgePriceQuery
open private initial check_initial from Multiflow.Optimization.Pricing.DoubleCliqueSparseGeneral
open private SparseCapacityReduction.admissible from Multiflow.Algorithm.UnitReduction.DoubleCliqueSparseCapacityReduction
variable {n m : ℕ} {G : Network n m}

/-- The rounded repair supplies the basis; the compact decoder's length bound
depends only on that basis being valid, not on how the repair found it. -/
theorem atLabel_length (hn : 0<n) (hm : 0<m) (c : Fin G.nE → ℕ)
    (label : {f : Pinned G // f ∈ minimizers G c}) :
    (atLabel hn hm c label).val.paths.length ≤ G.nE^2 := by
  unfold atLabel atStoredLabelWith
  dsimp only
  apply CompactBasisRead.certified_length_sq

/-- On a miss, the same generator writer as in the release solver consumes
the rounded certificate and the actual recursive unit solver. -/
theorem finish_length (solve : UnitMethod n m) (c : Fin G.nE → ℕ) (even : InnerEuler G c)
    (cert : {a : Answer G // a.check c = true}) (short : cert.val.paths.length ≤ G.nE^2) :
    (finish solve G c even cert).val.length ≤ 5*G.nE^2 := by
  unfold finish
  dsimp only
  cases hit : (GridReweight.attempt (by decide : 0<2) c cert.val cert.property).value with
  | some out =>
    change out.val.length ≤ _
    rw [GridReweight.attempt_length_of_hit (G:=G) (by decide : 0<2) c cert.val cert.property hit]
    omega
  | none =>
    let a := initial G cert.val
    let ok := check_initial G c _ cert.property
    exact GeneratorReturnedRows.charged_assembled solve
      (SparseCapacityReduction.prepareCone c even a ok).generators
      (SparseCapacityReduction.admissible a ok)

end Multiflow.DoubleClique.RoundedOriginalSolver

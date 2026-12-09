import Multiflow.Algorithm.Recursion.DoubleCliqueStrongBackendDispatch

/-! Bound the actual certificate path count passed to the capacity cone. -/
namespace Multiflow.DoubleClique
open CompactTightSystem Island Island.EdgePriceQuery
open private positive from Multiflow.Optimization.SupportReduction.DoubleCliqueBasisAnswer
variable {n m : ℕ} {G : Network n m}

theorem CompactBasisRead.certified_length {hn : 0<n} {f : Pinned G} {c : E G → ℕ}
    (C : Coeff G) (same : C=matrix hn f) (b : CompactBasisWeights.Basis C (CompactTightRead.rhs G c)) :
    (certified C same b).value.val.paths.length ≤ LaneClass.count n m*G.nE := by
  let rows := (assemble C same b).rows
  change ((positive rows).map RawPaths.render).length ≤ _
  rw [List.length_map]
  exact (List.length_filter_le ..).trans (assemble C same b).size

theorem StrongOriginalBackend.atStoredLabel_length (hn : 0<n) (hm : 0<m) (c : E G → ℕ)
    (f : Pinned G) (best : f∈minimizers G c) (t : SparseCoefficients.Table (rowCount G) (colCount G))
    (actual : t=SparseCoefficients.compact hn f) :
    (atStoredLabel hn hm c f best t actual).value.val.paths.length ≤ LaneClass.count n m*G.nE := by
  unfold atStoredLabel
  dsimp only
  apply CompactBasisRead.certified_length

theorem StrongOriginalBackend.solveCertified_length (hn : 0<n) (hm : 0<m) (c : E G → ℕ) :
    (solveCertified hn hm c).answer.paths.length ≤ LaneClass.count n m*G.nE := by
  let p := OriginalPrimalPricing.prices hn hm c
  exact atStoredLabel_length hn hm c p.label.val p.label.property
    (SparseCoefficients.compactMeasured hn p.label.val).value rfl

theorem StrongBackendDispatch.positive_length (hn : 0<n) (hm : 0<m) (c : E G → ℕ) :
    (solve G c).paths.length ≤ LaneClass.count n m*G.nE := by
  rw [StrongBackendDispatch.positive G hn hm c]
  exact StrongOriginalBackend.solveCertified_length hn hm c

end Multiflow.DoubleClique

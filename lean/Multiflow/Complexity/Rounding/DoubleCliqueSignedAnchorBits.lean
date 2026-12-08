import Multiflow.Complexity.Rounding.DoubleCliqueCompactRecoveryBits
import Multiflow.Complexity.Rounding.DoubleCliqueSignReader

/-! The signed starting point of compact feasibility has one common
denominator, independent of the capacities. The selected columns determine
this denominator even when the signed coefficients are negative. -/
namespace Multiflow.DoubleClique.SignedAnchorBits

open Matrix Multiflow.AlgorithmArithmeticCG
open Multiflow.AlgorithmArithmetic.InitialBox KernelSnap Physical.ProjectedBasis
open private Multiflow.AlgorithmArithmetic.InitialBox.Physical.ProjectedBasis.expand
  Multiflow.AlgorithmArithmetic.InitialBox.Physical.ProjectedBasis.expand_at
  Multiflow.AlgorithmArithmetic.InitialBox.Physical.ProjectedBasis.expand_off
  from Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialProjectedBasis
open private Multiflow.DoubleClique.SignReader.extract from Multiflow.Complexity.Rounding.DoubleCliqueSignReader

variable {E d r : ℕ}

private theorem solve_common (A : ZMatrix E r) (b : Fin E → ℕ) (x : Fin r → ℚ)
    (ind : LinearIndependent ℚ (rational A).col)
    (eqn : ((rational A).transpose*rational A).mulVec x =
      (rational A).transpose.mulVec (fun i => (b i : ℚ))) :
    let H := A.transpose*A
    let v := A.transpose.mulVec (fun i => (b i : ℤ))
    H.det ≠ 0 ∧ ∀ i, (H.det:ℚ)*x i = ((GramAnswer.cofactors A).value.adj.mulVec v i : ℤ) := by
  let F := Int.castRingHom ℚ
  let H := A.transpose*A
  let v := A.transpose.mulVec (fun i => (b i : ℤ))
  obtain ⟨_,adj,nz⟩ := GramAnswer.cofactors_spec A ind
  refine ⟨nz,?_⟩
  have hem : H.map F = (rational A).transpose * rational A := Matrix.ext (fun i j => F.map_matrix_mul A.transpose A i j)
  have rhs : (H.map F).mulVec x = F ∘ v := by
    rw [hem,eqn]
    exact funext fun i => (F.map_mulVec A.transpose (fun e => (b e:ℤ)) i).symm
  have ident : H.adjugate.map F * H.map F = (H.det : ℚ) • (1 : Matrix (Fin r) (Fin r) ℚ) := by
    have hadj : H.adjugate.map F = (H.map F).adjugate := F.map_adjugate H
    rw [hadj,Matrix.adjugate_mul,show (H.det:ℚ)=(H.map F).det from F.map_det H]
  have signed := congrArg (H.adjugate.map F).mulVec rhs
  rw [mulVec_mulVec,ident,smul_mulVec_assoc,one_mulVec] at signed
  intro i
  rw [adj]
  exact (congrFun signed i).trans (F.map_mulVec H.adjugate v i).symm

/-- The starting point physically returned by signedAnchor. The same nonzero
integer clears every coordinate, including coordinates omitted from the basis.
Its magnitude depends only on the compact matrix size. -/
theorem signed_anchor_common (C : ZMatrix E d) (unit : ∀ i j, |C i j|≤1)
    (b : Fin E → ℕ) (L : ℕ) (hb : ∀ e,b e ≤ 2^L) :
    let w := (SignReader.signedAnchor C (fun e => (b e:ℚ))).value
    ∃ D : ℤ, D ≠ 0 ∧ |D| ≤ 2^CompactRecoveryBits.weightBits E d 0 ∧
      ∀ j : Fin d, ∃ z : ℤ, (D:ℚ)*w[j] = z ∧ |z| ≤ 2^CompactRecoveryBits.weightBits E d L := by
  let keep := Function.Embedding.refl (Fin E)
  let s := (selectWork (rational C) keep).value
  let A : ZMatrix E s.rank := fun i j => C i (s.selected j)
  let Q := s.directions
  have mat : rational A = Q := Matrix.ext (fun i j => (s.entry i j).symm)
  have ind : LinearIndependent ℚ (rational A).col := by
    rw [mat]
    exact Matrix.mulVec_injective_iff.mp
      (show Function.Injective Q.mulVecLin from
       LinearMap.ker_eq_bot.mp (Matrix.ker_mulVecLin_eq_bot_iff.mpr s.independent))
  let x := coordinates (Projection.coefficients Q (fun e => (b e : ℚ))).value
  have eqn := Projection.normal_eq Q s.independent (fun e => (b e : ℚ))
  unfold Projection.foot at eqn
  rw [Matrix.mulVec_sub,sub_eq_zero,Matrix.mulVec_mulVec] at eqn
  have normal : ((rational A).transpose*rational A).mulVec x = (rational A).transpose.mulVec (fun e => (b e:ℚ)) := by
    rw [mat]; exact eqn.symm
  let T := A.transpose*A
  let v := A.transpose.mulVec (fun e => (b e:ℤ))
  obtain ⟨nz,h⟩ := solve_common A b x ind normal
  have rank : s.rank ≤ d := (s.rank_le _ _).trans (min_le_right ..)
  have up (l : ℕ) : CompactRecoveryBits.weightBits E s.rank l ≤ CompactRecoveryBits.weightBits E d l := by
    unfold CompactRecoveryBits.weightBits
    exact Nat.mul_le_mul (by omega) (by omega)
  have uniform (i j) : |A i j| ≤ 1 := unit _ _
  have num := (CompactRecoveryBits.weights_readout_bits A uniform ind b L hb).2.2.1
  have size := (CompactRecoveryBits.weights_readout_bits A uniform ind (fun _ => 0) 0 (fun _ => by simp)).2.2.2.1
  have det := (GramAnswer.cofactors_spec A ind).1
  change ((GramAnswer.cofactors A).value.det.natAbs : ℤ) ≤ _ at size
  rw [Int.natCast_natAbs,det] at size
  refine ⟨T.det,nz,size.trans (pow_le_pow_right₀ (by norm_num) (up 0)),?_⟩
  intro j
  have coord : (SignReader.signedAnchor C (fun e => (b e:ℚ))).value[j] =
      Multiflow.AlgorithmArithmetic.InitialBox.Physical.ProjectedBasis.expand s.selected x j :=
    Vector.getElem_ofFn j.isLt
  rw [coord]
  by_cases selected : ∃ i, s.selected i = j
  · obtain ⟨i,rfl⟩ := selected
    rw [Multiflow.AlgorithmArithmetic.InitialBox.Physical.ProjectedBasis.expand_at]
    exact ⟨_,h i,(num i Finset.univ).trans (pow_le_pow_right₀ (by norm_num) (up L))⟩
  · rw [Multiflow.AlgorithmArithmetic.InitialBox.Physical.ProjectedBasis.expand_off _ _ j (by simpa only [not_exists] using selected)]
    exact ⟨0,by simp,by simp⟩

end Multiflow.DoubleClique.SignedAnchorBits

import Multiflow.Center.ExteriorLabels.DoubleCliqueExteriorAllNatural
import Multiflow.Center.ExteriorLabels.DoubleCliqueExteriorSameSideNominees
import Multiflow.Center.TerminalArms.DoubleCliqueNaturalArmPattern
import Multiflow.Results.Fractionality.DoubleCliqueStructuralSpectrum

/-! The three paper profiles at a one-arm site are realized by actual
minimizers on the three split networks. The remaining layout construction
can use one such choice at every one-arm site of the same graph. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique
open Island Island.ExteriorPrice Island.ExteriorPrice.SingleArm
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v : Fin B.G.nV}
  {D : FourFork B.G B.c v} {s : Terminal n m}

/-- The terminals in the paper profile are the labels on the two unsplit
ports in a zero-chord witness for the specified physical split. -/
structure NaturalArmWitnesses (S : SingleArm D s) where
  root : Fin 3 → Terminal n m
  pin : (i : Fin 3) → Pinned (D.permuted (pairing i)).network
  pattern : NaturalArmPattern s root
  table : Table s (fun i => barrierRow s (root i) i) S.price
  minimizes : ∀ i, pin i ∈ minimizers _ (D.permuted (pairing i)).capacity
  realizes : ∀ i, S.profileOf (barrierRow s (root i) i) =
    profile D (CenterSplit.extension D (pairing i) (pin i))
  price : ∀ i, S.price (barrierRow s (root i) i) = -2

theorem naturalArmWitnesses_nonempty (S : SingleArm D s) (hn : 3 ≤ n) (hm : 3 ≤ m)
    (dual : ∀ H : Network n m, PinnedDuality H) : Nonempty (NaturalArmWitnesses S) := by
  obtain ⟨t,g,off,same,oppNe,T,pins⟩ := S.natural_split_minimizers hn hm dual
  have unique (i j : Fin 3) (ij : i ≠ j) (a : dist s (t i) = 2) (b : dist s (t j) = 2) :=
    S.same_side_nominees_eq (by omega) (by omega) dual i j ij (t i) (t j) a b
      (pins i).2.2 (pins j).2.2
  exact ⟨⟨t,g,naturalArmPattern_of_roots t off same unique oppNe,T,
    fun i => (pins i).1,fun i => (pins i).2.1,fun i => (pins i).2.2⟩⟩

/-- The outstanding construction takes the actual single-arm profiles on
the graph and produces a layout on its original edges. -/
def NaturalArmAssembly (n m : ℕ) : Prop :=
  ∀ B : UniqueCenterFailure n m,
    ((v : Fin B.G.nV) → (D : FourFork B.G B.c v) → (s : Terminal n m) →
      (S : SingleArm D s) → NaturalArmWitnesses S) → HasCanonicalLayout B.G

theorem centerClassification_of_natural_arm_assembly (hn : 3 ≤ n) (hm : 3 ≤ m)
    (dual : ∀ H : Network n m, PinnedDuality H) (assemble : NaturalArmAssembly n m) :
    CenterClassification n m := by
  intro B
  exact assemble B (fun _ _ _ S => Classical.choice (naturalArmWitnesses_nonempty S hn hm dual))

/-- An edge-layout construction from the named local profiles is needed
only on the diagonal to obtain the full table. -/
theorem spectrum_of_natural_arm_assembly
    (dual : ∀ k, 3 ≤ k → ∀ G : Network k k, PinnedDuality G)
    (single : ∀ k, 3 ≤ k → DistinctNaturalForkInput k k)
    (assemble : ∀ k, 3 ≤ k → NaturalArmAssembly k k)
    (n m : ℕ) (hn : 0 < n) (hm : 0 < m) : ExactSpectrum n m (denominators n m) :=
  spectrum_of_diagonal_classification dual single (fun k hk =>
    centerClassification_of_natural_arm_assembly hk hk (dual k hk) (assemble k hk)) n m hn hm

/-- Take the double-triangle fixed-demand corollary from this same
spectrum proof, including its separate fixed-demand lower bound. -/
theorem triangle_of_natural_arm_assembly
    (dual : ∀ k, 3 ≤ k → ∀ G : Network k k, PinnedDuality G)
    (single : ∀ k, 3 ≤ k → DistinctNaturalForkInput k k)
    (assemble : ∀ k, 3 ≤ k → NaturalArmAssembly k k) (lower : FixedTriangleLower) :
    IsLeast {k : ℕ | 0 < k ∧ FixedTriangleEulerBound k} 2 ∧
    IsLeast {k : ℕ | 0 < k ∧ FixedTriangleBound k} 4 :=
  triangle_of_diagonal_classification dual single (fun k hk =>
    centerClassification_of_natural_arm_assembly hk hk (dual k hk) (assemble k hk)) lower

end Multiflow.DoubleClique

import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedRunBounds
import Multiflow.Existence.Reductions.DoubleCliqueNormalizationSize

/-! Bound the input to every rounded LP call of the two-pole routine in
terms of the graph before unit normalization. Road states include the
pairings which are tested and rejected. -/
namespace Multiflow.DoubleClique.RoundedPairingBounds

open Island OptimizedPricing.RecursivePriceScope
open TwoSide.SmallPartDriver
variable {r : ℕ} {G : Network 2 r}

private theorem unit_input {a b : ℕ} (H : Network a b) (d : Fin H.nE → ℕ)
    (unit : ∀ e, d e ≤ 1) : InputPolynomial.input H d ≤ physical H + 2 := by
  have sup : Finset.univ.sup d ≤ 1 := Finset.sup_le fun e _ => unit e
  have size := Nat.size_le_size sup
  have one : (1 : ℕ).size ≤ 1 := Nat.size_le.mpr (by decide)
  unfold InputPolynomial.input physical
  omega

/-- The unit graph presented to the elimination driver is built from a
bounded residual capacity vector. All candidate graphs use its vertices
and only a polynomial number of physical edge identifiers. -/
private theorem child_room (c : Fin G.nE → ℕ) (even : InnerEuler G c)
    (small : ∀ e, c e ≤ G.nE+1) (deg : ∀ v, degree G c v ≤ 4*G.nE) :
    physical (BoundedReduction.child c even) ≤ 52*(4+G.nV+G.nE)^3 := by
  let S := 4+G.nV+G.nE
  have bound := BoundedReduction.bounded_child_size c even small deg
  have a : 40*G.nE+8 ≤ 48*S := by dsimp [S]; omega
  have b : G.nE ≤ S := by dsimp [S]; omega
  have d : G.nE+1 ≤ S := by dsimp [S]; omega
  have edge := Nat.mul_le_mul a (Nat.mul_le_mul b d)
  have cube : S ≤ S^3 := Nat.le_self_pow (by decide) S
  change 1+(BoundedReduction.child c even).nV+(BoundedReduction.child c even).nE ≤ 52*S^3
  have vertices : 1+3*G.nV ≤ 4*S := by dsimp [S]; omega
  calc
    _ ≤ 1+3*G.nV+(40*G.nE+8)*(G.nE*(G.nE+1)) := by omega
    _ ≤ 4*S^3 + (48*S)*(S*S) := Nat.add_le_add (vertices.trans (Nat.mul_le_mul_left 4 cube)) edge
    _ = 52*S^3 := by ring

/-- The same polynomial bounds the audited pricing and repair registers
of the opening unit certificate and of every candidate certificate in
the recursive two-pole elimination. Its argument uses the pre-normalization
vertex and edge counts and is independent of the capacities. -/
theorem unit_and_pairings :
    ∃ A k : ℕ, ∀ {r : ℕ} (hr : 0 < r) (G : Network 2 r) (c : Fin G.nE → ℕ)
      (even : InnerEuler G c) (small : ∀ e, c e ≤ G.nE+1)
      (deg : ∀ v, degree G c v ≤ 4*G.nE),
      let Q := BoundedReduction.child c even
      let d := BoundedReduction.capacity c even
      let W := A*(4+G.nV+G.nE)^k
      RoundedRunBounds.Stages (by decide : 0 < 2) hr Q d W ∧
        ∀ {vs rows}, RoadState Q d vs rows →
          RoundedRunBounds.Stages (by decide : 0 < 2) hr (topology Q rows) (fun _ => 1) W := by
  obtain ⟨C,j,all⟩ := RoundedRunBounds.original
  refine ⟨C*160^j,3*j,?_⟩
  intro r hr G c even small deg
  let Q := BoundedReduction.child c even
  let d := BoundedReduction.capacity c even
  let S := 4+G.nV+G.nE
  have room : physical Q ≤ 52*S^3 := child_room c even small deg
  have pos : 1 ≤ S^3 := one_le_pow₀ (show 1≤S by dsimp [S]; omega)
  have lift (H : Network 2 r) (b : Fin H.nE → ℕ) (unit : ∀ e, b e ≤ 1)
      (fits : physical H ≤ 3*physical Q) :
      RoundedRunBounds.Stages (by decide : 0 < 2) hr H b ((C*160^j)*S^(3*j)) := by
    have size : InputPolynomial.input H b ≤ 160*S^3 :=
      (unit_input H b unit).trans (by omega)
    apply (all (by decide : 0 < 2) hr H b).mono
    calc
      _ ≤ C*(160*S^3)^j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size j)
      _ = _ := by rw [mul_pow, ← pow_mul]; ac_rfl
  refine ⟨lift Q d (BoundedReduction.child_normal even).1 (by omega),?_⟩
  intro vs rows state
  have size := road_room state
  rw [MidpointSquareWork.indexedTopology_eq] at size
  exact lift _ (fun _ => 1) (fun _ => le_rfl) size

/-- Every residual instance submitted by the small-part capacity
decomposition satisfies the two size hypotheses. The polynomial here
depends on the original graph, even when its capacities are doubled. -/
theorem generated_pairings :
    ∃ A k : ℕ, ∀ {r : ℕ} (hr : 0 < r) (G : Network 2 r) {l : Fin G.nE → ℝ}
      (g : GeneratorCore.Piece G l) (adm : Admissible G l),
      let even := (g.residual_spec adm).2.1
      let Q := BoundedReduction.child g.residual even
      let d := BoundedReduction.capacity g.residual even
      let W := A*(4+G.nV+G.nE)^k
      RoundedRunBounds.Stages (by decide : 0 < 2) hr Q d W ∧
        ∀ {vs rows}, RoadState Q d vs rows →
          RoundedRunBounds.Stages (by decide : 0 < 2) hr (topology Q rows) (fun _ => 1) W := by
  obtain ⟨A,k,fit⟩ := unit_and_pairings
  refine ⟨A,k,?_⟩
  intro r hr G l g adm
  obtain ⟨_,even,small,deg⟩ := g.residual_spec adm
  exact fit hr G g.residual even small deg

end Multiflow.DoubleClique.RoundedPairingBounds

import Multiflow.Existence.InternalEdges.DoubleCliqueComponentRows
import Multiflow.Existence.Reductions.DoubleCliqueStrictRounding

/-! From exact real sewing and generation of the active rows to integral
stocks on every chosen component in the priced branch. -/
namespace Multiflow.DoubleClique.Island

open Finset CutParity SignedRows
variable {n m : ℕ} (B : PricedCore n m) {fallback : Terminal n m}
  (T : (U : Component B.G B.c) → ComponentTest B U fallback)

private theorem scale_dominance {s : ℕ} (x : Fin s → ℝ) (a : Fin s) :
    dominance (fun i => 2*x i) a = 2*dominance x a := by
  simp only [dominance,← mul_sum]
  ring

private theorem scale_balance (k : Kind) (x y : ℝ) :
    balanced k (2*x) (2*y) ↔ balanced k x y := by cases k <;> simp [balanced]

/-- Every neutral block has a terminal holding half the mass on its side. -/
def ComponentTest.CenterOwners : Prop :=
  ∀ U, let t := T U
      let J := zeroComponentIsland B.G B.c t.base t.ordinary t.label
      let d := localCap B.G B.c (zeroComponent B.G B.c t.base) t.label
      (∀ f ∈ minimizers B.G B.c, f.val t.base = .center) →
        (∃ a, dominance (fun i => J.rootMass (fun e => (d e : ℝ)) (.inl i)) a = 0) ∨
        (∃ b, dominance (fun i => J.rootMass (fun e => (d e : ℝ)) (.inr i)) b = 0)

theorem center_owners_of_exact_sewing (localDual : ∀ U, PinnedDuality (T U).network.graph)
    (r : ∀ U, Fin (T U).p) (b : ∀ U, Fin (T U).q) (kind : Component B.G B.c → Kind)
    (neutral : ∀ U, (∀ f ∈ minimizers B.G B.c, f.val (T U).base = .center) → kind U ≠ .difference)
    (sew : ∀ x : Sleeve B.toUnitCore → ℝ, (∀ e, 0 ≤ x e ∧ x e ≤ 1) →
      (∀ U, (T U).network.routes x) → ∃ S : Stock B.G, Optimal B.G B.c S ∧
        ∀ e : Sleeve B.toUnitCore, tagColorLoad S e.val (fun p => terminalBlue p.src) false = x e)
    (active : ∀ z, (∀ U, homogeneous (((T U).ledger (r U) (b U) (kind U)).bank B.c Subtype.val) z) →
      ∀ U, let N := (T U).network
        ∀ f, shareRhs N.graph N.base N.target f = (shareRows N.graph N.slope N.targetSlope).mulVec (fun _ => 1/2) f →
          (shareRows N.graph N.slope N.targetSlope).mulVec z f = 0)
    (balance : ∀ U, let t := T U
      let J := zeroComponentIsland B.G B.c t.base t.ordinary t.label
      let d := localCap B.G B.c (zeroComponent B.G B.c t.base) t.label
      balanced (kind U) (dominance (fun i => J.rootMass (fun e => (d e : ℝ)) (.inl i)) (r U))
        (dominance (fun j => J.rootMass (fun e => (d e : ℝ)) (.inr j)) (b U))) :
    ComponentTest.CenterOwners B T := by
  classical
  let L := fun U => (T U).ledger (r U) (b U) (kind U)
  have eq (U) : balanced (kind U)
      (dominance ((L U).redMass B.c Subtype.val (fun _ => 1/2)) (r U))
      (dominance ((L U).blueMass B.c Subtype.val (fun _ => 1/2)) (b U)) := by
    obtain ⟨hr,hb⟩ := (T U).half_measurements (r U) (b U) (kind U)
    have h := balance U
    dsimp only [ComponentTest.ledger] at hr hb
    dsimp only at h
    simp only [hr,hb,scale_dominance,scale_balance] at h
    exact h
  intro U
  dsimp only
  intro center
  obtain ⟨e,eo,ep,live,edge⟩ := B.sleeve_on_boundary U
  let j : Sleeve B.toUnitCore := ⟨e,eo,ep,live⟩
  have placed (V : Component B.G B.c) (v) (h : v ∈ (L V).vertices) : place U v = V := by
    apply place_of_mem
    rw [(T V).vertices]
    exact h
  have endAt : place U (B.G.edge j.val).1 = U ∨ place U (B.G.edge j.val).2 = U :=
    edge.imp (place_of_mem U U) (place_of_mem U U)
  have uniqueShare (x : Sleeve B.toUnitCore → ℝ) (box : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
      (routed : ∀ V, (T V).network.routes x) : x = fun _ => 1/2 := by
    obtain ⟨F,opt,shares⟩ := sew x box routed
    funext e
    exact (shares e).symm.trans (B.halves F opt e.val e.property.1 e.property.2.1).1
  have owner := dominant_on_neutral_of_unique B.toUnitCore
    L (fun V => (T V).network) localDual (place U) placed (fun V => (T V).half_routes) uniqueShare
    active eq U (neutral U center) j endAt
  obtain ⟨hr,hb⟩ := (T U).half_measurements (r U) (b U) (kind U)
  dsimp only [ComponentTest.ledger] at hr hb
  rcases owner with h|h
  · left
    refine ⟨r U,?_⟩
    simp only [hr,scale_dominance]
    exact mul_eq_zero_of_right 2 h
  · right
    refine ⟨b U,?_⟩
    simp only [hb,scale_dominance]
    exact mul_eq_zero_of_right 2 h

theorem integral_components_of_exact_sewing (hn : 2 ≤ n) (hm : 2 ≤ m)
    (dual : ∀ G : Network n m, PinnedDuality G) (localDual : ∀ U, PinnedDuality (T U).network.graph)
    (red : EulerBound 2 m 1) (blue : EulerBound 2 n 1) (square : EulerBound 2 2 1)
    (r : ∀ U, Fin (T U).p) (b : ∀ U, Fin (T U).q) (kind : Component B.G B.c → Kind)
    (neutral : ∀ U, (∀ f ∈ minimizers B.G B.c, f.val (T U).base = .center) → kind U ≠ .difference)
    (sew : ∀ x : Sleeve B.toUnitCore → ℝ, (∀ e, 0 ≤ x e ∧ x e ≤ 1) →
      (∀ U, (T U).network.routes x) → ∃ S : Stock B.G, Optimal B.G B.c S ∧
        ∀ e : Sleeve B.toUnitCore, tagColorLoad S e.val (fun p => terminalBlue p.src) false = x e)
    (active : ∀ z, (∀ U, homogeneous (((T U).ledger (r U) (b U) (kind U)).bank B.c Subtype.val) z) →
      ∀ U, let N := (T U).network
        ∀ f, shareRhs N.graph N.base N.target f = (shareRows N.graph N.slope N.targetSlope).mulVec (fun _ => 1/2) f →
          (shareRows N.graph N.slope N.targetSlope).mulVec z f = 0)
    (balance : ∀ U, let t := T U
      let J := zeroComponentIsland B.G B.c t.base t.ordinary t.label
      let d := localCap B.G B.c (zeroComponent B.G B.c t.base) t.label
      balanced (kind U) (dominance (fun i => J.rootMass (fun e => (d e : ℝ)) (.inl i)) (r U))
        (dominance (fun j => J.rootMass (fun e => (d e : ℝ)) (.inr j)) (b U))) :
    ∃ F : (U : Component B.G B.c) → Stock (T U).network.graph, ∀ U,
      let t := T U
      let J := zeroComponentIsland B.G B.c t.base t.ordinary t.label
      let d := localCap B.G B.c (zeroComponent B.G B.c t.base) t.label
      Optimal t.network.graph d (F U) ∧ OnGrid 1 (F U) ∧
        value (F U) = J.constantRow t.site (fun e => (d e : ℝ)) ∧
        ∀ e s, J.stub e = some s → load (F U) e = (d e : ℝ) := by
  exact integral_component_stocks T red blue square
    (center_owners_of_exact_sewing B T localDual r b kind neutral sew active balance)

end Multiflow.DoubleClique.Island

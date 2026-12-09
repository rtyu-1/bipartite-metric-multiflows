import Multiflow.Existence.InternalEdges.DoubleCliqueLayoutTest
import Multiflow.Existence.InternalEdges.DoubleCliqueCutDirections

/-! Actual cut ledgers attached to the individual components of a priced
obstruction. Tags, support and the signs in their directional equations
all come from the chosen real port labels. -/
namespace Multiflow.DoubleClique.Island.LayoutTest

open CutParity PortGeometry SignedRows
variable {n m : ℕ} {B : LayoutCore n m} {U : Component B.G B.c} {fallback : Terminal n m}
  (T : LayoutTest B U fallback)

noncomputable def ledger (r : Fin T.p) (b : Fin T.q) (k : Kind) : CutBank B.G (Sleeve B.toUnitCore) where
  vertices := zeroComponent B.G B.c T.base
  ordinary := fun _ h => zeroComponent_ordinary B.G B.c h
  p := T.p
  q := T.q
  zeroLabel e := T.label e false
  redOwner := r
  blueOwner := b
  redTag := T.tags.choose
  blueTag := T.tags.choose_spec.choose
  kind := k

/-- Exact derivative identities on a chosen component. In particular,
there is no extra incidence or label assignment to exhibit. -/
theorem physical_directions (r : Fin T.p) (b : Fin T.q) (k : Kind)
    (z : Sleeve B.toUnitCore → ℝ) :
    let J := zeroComponentIsland B.G B.c T.base T.ordinary T.label
    let bank := (T.ledger r b k).bank B.c Subtype.val
    dominance (fun i => J.rootMass (T.network.change z) (.inl i)) r = 2 * dot (raw bank true) z ∧
      dominance (fun j => J.rootMass (T.network.change z) (.inr j)) b = 2 * dot (raw bank false) z := by
  classical
  let P (e : Fin B.G.nE) := IsOrdinaryEdge B.G e ∧ 0 < cutLength B.c e ∧ 0 < B.c e
  have tags := T.tags.choose_spec.choose_spec
  have visible (e) (h : 0 < stub B.G B.c (zeroComponent B.G B.c T.base) e) : 0 < stub B.G B.c U.val e := by
    rw [T.vertices]
    exact h
  have unit (e : {j // P j}) : B.c e.val ≤ 1 := B.normal.1 _
  let v : ↥(zeroComponent B.G B.c T.base) := ⟨T.base,zeroComponent_self B.G B.c T.ordinary⟩
  exact labeled_direction B.c P (T.ledger r b k) T.label v
    (zeroComponent_connected B.G B.c T.base) T.site unit
    (fun e h => tags.1 e (visible e h)) (fun _ => rfl)
    (fun e h => tags.2.1 e (visible e.val h)) (fun e h => tags.2.2 e (visible e.val h)) z

end Multiflow.DoubleClique.Island.LayoutTest

namespace Multiflow.DoubleClique.Island.LayoutTest

open CutParity PortGeometry SignedRows
variable {n m : ℕ} {B : LayoutCore n m} {U : Component B.G B.c} {fallback : Terminal n m}
  (T : LayoutTest B U fallback)

theorem half_measurements (r : Fin T.p) (b : Fin T.q) (k : Kind) :
    let L := T.ledger r b k
    let J := zeroComponentIsland B.G B.c T.base T.ordinary T.label
    let d := localCap B.G B.c L.vertices T.label
    (∀ i, J.rootMass (fun e => (d e : ℝ)) (.inl i) =
      2 * L.redMass B.c Subtype.val (fun _ => 1/2) i) ∧
    (∀ j, J.rootMass (fun e => (d e : ℝ)) (.inr j) =
      2 * L.blueMass B.c Subtype.val (fun _ => 1/2) j) := by
  classical
  let P (e : Fin B.G.nE) := IsOrdinaryEdge B.G e ∧ 0 < cutLength B.c e ∧ 0 < B.c e
  let L := T.ledger r b k
  let v : ↥L.vertices := ⟨T.base,zeroComponent_self B.G B.c T.ordinary⟩
  have tags := T.tags.choose_spec.choose_spec
  have vis (e) (h : 0 < stub B.G B.c L.vertices e) : 0 < stub B.G B.c U.val e := by
    rw [T.vertices]
    exact h
  have mass := labeled_root_masses B.c P L T.label v (zeroComponent_connected B.G B.c T.base)
    (fun e h => tags.1 e (vis e h)) (fun _ => rfl)
    (fun e h => tags.2.1 e (vis e h)) (fun e h => tags.2.2 e (vis e h)) (fun _ => 1/2)
  have uniform : extendShare (selectEdge P) (fun _ => (1/2 : ℝ)) = (fun _ => 1/2) := by
    funext e
    cases h : selectEdge P e <;> simp [extendShare,h]
  have split := funext (shareCap_half B.G B.c L.vertices T.label (fun e => decide (P e)))
  dsimp only at mass
  rw [uniform,split] at mass
  exact mass

end Multiflow.DoubleClique.Island.LayoutTest

namespace Multiflow.DoubleClique.Island.ComponentTest

open CutParity PortGeometry SignedRows
variable {n m : ℕ} {B : PricedCore n m} {U : Component B.G B.c} {fallback : Terminal n m}
  (T : ComponentTest B U fallback)

noncomputable def ledger (r : Fin T.p) (b : Fin T.q) (k : Kind) : CutBank B.G (Sleeve B.toUnitCore) where
  vertices := zeroComponent B.G B.c T.base
  ordinary := fun _ h => zeroComponent_ordinary B.G B.c h
  p := T.p
  q := T.q
  zeroLabel e := T.label e false
  redOwner := r
  blueOwner := b
  redTag := T.tags.choose
  blueTag := T.tags.choose_spec.choose
  kind := k

/-- Exact derivative identities on a chosen component. In particular,
there is no extra incidence or label assignment to exhibit. -/
theorem physical_directions (r : Fin T.p) (b : Fin T.q) (k : Kind)
    (z : Sleeve B.toUnitCore → ℝ) :
    let J := zeroComponentIsland B.G B.c T.base T.ordinary T.label
    let bank := (T.ledger r b k).bank B.c Subtype.val
    dominance (fun i => J.rootMass (T.network.change z) (.inl i)) r = 2 * dot (raw bank true) z ∧
      dominance (fun j => J.rootMass (T.network.change z) (.inr j)) b = 2 * dot (raw bank false) z :=
  T.toLayout.physical_directions r b k z

end Multiflow.DoubleClique.Island.ComponentTest

namespace Multiflow.DoubleClique.Island.ComponentTest

open CutParity PortGeometry SignedRows
variable {n m : ℕ} {B : PricedCore n m} {U : Component B.G B.c} {fallback : Terminal n m}
  (T : ComponentTest B U fallback)

theorem half_measurements (r : Fin T.p) (b : Fin T.q) (k : Kind) :
    let L := T.ledger r b k
    let J := zeroComponentIsland B.G B.c T.base T.ordinary T.label
    let d := localCap B.G B.c L.vertices T.label
    (∀ i, J.rootMass (fun e => (d e : ℝ)) (.inl i) =
      2 * L.redMass B.c Subtype.val (fun _ => 1/2) i) ∧
    (∀ j, J.rootMass (fun e => (d e : ℝ)) (.inr j) =
      2 * L.blueMass B.c Subtype.val (fun _ => 1/2) j) :=
  T.toLayout.half_measurements r b k

end Multiflow.DoubleClique.Island.ComponentTest

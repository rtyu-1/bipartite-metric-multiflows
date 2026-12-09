import Multiflow.Model.Duality.Gamma

/-! # Finite metric inequalities and uncrossing of Γ potentials -/
namespace Multiflow.Gamma

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem dist_triangle : ∀ x y z : Label, dist x z ≤ dist x y + dist y z := by decide +kernel

theorem dist_eq_zero : ∀ x y : Label, dist x y = 0 ↔ x = y := by decide +kernel

theorem dist_symm : ∀ x y : Label, dist x y = dist y x := by decide +kernel

theorem adjacent_iff : ∀ x y : Label, Adjacent x y ↔ dist x y = 1 := by decide +kernel

theorem step_toward (x y : Label) (hxy : x ≠ y) :
    ∃ z : Label, Adjacent x z ∧ dist x y = 1 + dist z y := by
  have h : ∀ a b : Label, a = b ∨ ((List.finRange 16).any
      (fun z => decide (Adjacent a z ∧ dist a b = 1 + dist z b)) = true) := by decide +kernel
  rcases h x y with eq | existsStep
  · exact False.elim (hxy eq)
  · obtain ⟨z, _, hz⟩ := List.any_eq_true.mp existsStep
    exact ⟨z, of_decide_eq_true hz⟩

theorem below_meet : ∀ x p q : Label, Below x (meet p q) ↔ Below x p ∧ Below x q := by decide +kernel

/-- The join is the least upper bound of the left input and the projection. -/
theorem join_below : ∀ p q z : Label, Below (join p q) z ↔
    Below p z ∧ Below (meet q (join p q)) z := by decide +kernel

private def compatible (p q : Label) : Bool :=
  (List.finRange 16).any (fun z => decide (Below p z ∧ Below q z))

/-- Every part of the right input compatible with the left lies below the projection. -/
theorem below_projection : ∀ p q x z : Label, Below x q → Below x z → Below p z →
    Below x (meet q (join p q)) := by
  have h : ∀ p q x : Label, Below x q → compatible x p = true →
      Below x (meet q (join p q)) := by decide +kernel
  intro p q x z hxq hxz hpz
  have all_mem : ∀ k : Label, k ∈ List.finRange 16 := by decide
  exact h p q x hxq (List.any_eq_true.mpr
    ⟨z, (all_mem z), decide_eq_true ⟨hxz, hpz⟩⟩)

/-- The ordered four-label table: two copies of the meet, and one of each
directional join. -/
theorem edge_inequality : ∀ p q r t : Label,
    2 * dist (meet p r) (meet q t) + dist (join p r) (join q t) +
      dist (join r p) (join t q) ≤ 2 * (dist p q + dist r t) := by
  apply allLabels <;> apply allLabels <;> decide +kernel

/-- A segment of a geodesic with fixed labels at its two ends. -/
def GeodesicStep (s t x y : Label) : Prop :=
  dist s x + dist x y + dist y t = dist s t

/-- Summing the edge inequalities on three consecutive segments gives
geodesic preservation for both directions of the join and the meet. -/
theorem uncross_geodesic {s t p q r u : Label}
    (hp : GeodesicStep s t p q) (hr : GeodesicStep s t r u) :
    GeodesicStep s t (meet p r) (meet q u) ∧
    GeodesicStep s t (join p r) (join q u) ∧
    GeodesicStep s t (join r p) (join u q) := by
  have bound (x y : Label) : dist s t ≤ dist s x + dist x y + dist y t := by
    have := dist_triangle s x y
    have := dist_triangle s y t
    omega
  have h₁ := edge_inequality s p s r
  have h₂ := edge_inequality p q r u
  have h₃ := edge_inequality q t u t
  simp only [meet_self, join_self] at h₁ h₃
  have := bound (meet p r) (meet q u)
  have := bound (join p r) (join q u)
  have := bound (join r p) (join u q)
  unfold GeodesicStep at *
  exact ⟨by omega, by omega, by omega⟩

/-- Complementary-slackness conditions on a fixed stock. `spare` picks its
unsaturated edges. `used s t u v` records each oriented transition used by a
positive-weight path with endpoints labelled `s,t`. Only support enters. -/
def ExactOnSupport {V : Type u} (spare : V → V → Prop)
    (used : Label → Label → V → V → Prop) (f : V → Label) : Prop :=
  (∀ u v, spare u v → f u = f v) ∧
  (∀ s t u v, used s t u v → GeodesicStep s t (f u) (f v))

/-- Uncrossing on the same stock works with arbitrary real weights, since
only positive paths and slack edges enter complementary slackness. -/
theorem uncross_exact {V : Type u} {spare : V → V → Prop}
    {used : Label → Label → V → V → Prop} {f g : V → Label}
    (hf : ExactOnSupport spare used f) (hg : ExactOnSupport spare used g) :
    ExactOnSupport spare used (fun v => meet (f v) (g v)) ∧
    ExactOnSupport spare used (fun v => join (f v) (g v)) ∧
    ExactOnSupport spare used (fun v => join (g v) (f v)) := by
  have edge (op : Label → Label → Label) (u v : V) (h : spare u v) :
      op (f u) (g u) = op (f v) (g v) := by rw [hf.1 u v h, hg.1 u v h]
  have step (s t : Label) (u v : V) (h : used s t u v) :=
    uncross_geodesic (hf.2 s t u v h) (hg.2 s t u v h)
  exact ⟨⟨edge meet, fun s t u v h => (step s t u v h).1⟩,
         ⟨edge join, fun s t u v h => (step s t u v h).2.1⟩,
         ⟨edge (fun x y => join y x), fun s t u v h => (step s t u v h).2.2⟩⟩

/-- An edge of an arbitrary finite undirected multigraph with integer
capacity. Distinct list entries may have identical endpoints. -/
structure SupplyEdge (V : Type u) where
  src : V
  dst : V
  capacity : Nat

def cost {V : Type u} (f : V → Label) : List (SupplyEdge V) → Nat
  | [] => 0
  | e :: es => e.capacity * dist (f e.src) (f e.dst) + cost f es

/-- The uncrossing inequality after summing over all physical edges.
Common-denominator rational capacities follow by scaling. -/
theorem cost_inequality {V : Type u} (f g : V → Label) (es : List (SupplyEdge V)) :
    2 * cost (fun v => meet (f v) (g v)) es +
      cost (fun v => join (f v) (g v)) es + cost (fun v => join (g v) (f v)) es ≤
      2 * (cost f es + cost g es) := by
  induction es with
  | nil => simp [cost]
  | cons e es ih =>
    let p := f e.src
    let q := f e.dst
    let r := g e.src
    let t := g e.dst
    have h : dist (meet p r) (meet q t) + dist (meet p r) (meet q t) +
        dist (join p r) (join q t) + dist (join r p) (join t q) ≤
        (dist p q + dist r t) + (dist p q + dist r t) := by
      have := edge_inequality p q r t
      omega
    have h' := Nat.mul_le_mul_left e.capacity h
    simp only [Nat.mul_add, p, q, r, t] at h'
    simp only [cost]
    omega

end Multiflow.Gamma

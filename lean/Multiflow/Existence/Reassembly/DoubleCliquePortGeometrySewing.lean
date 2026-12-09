import Multiflow.Existence.Reassembly.DoubleCliquePortGeometryVisits

/-! Geometry in the reverse direction of the local tests: boundary roles
certify the two ends of a sleeve and permit recombination of ports drawn
from different local geodesic witnesses. -/
namespace Multiflow.DoubleClique.Island.PortGeometry

variable {n m : ℕ} {G : Network n m}

/-- An edge has weight equal to the change in a shared ball, or the
complementary length across two balls, or the distance to a neutral gate. -/
inductive SleeveEnds {T : Type} (L N : ℕ) (du dv : T → ℕ) :
    Option (PortRole T) → Option (PortRole T) → Prop where
  | outward (s) (slope : dv s = du s + L) :
      SleeveEnds L N du dv (some (.away s)) (some (.toward s))
  | inward (s) (slope : du s = dv s + L) :
      SleeveEnds L N du dv (some (.toward s)) (some (.away s))
  | seam (s t) (distinct : s ≠ t) (length : du s + L + dv t = 2*N) :
      SleeveEnds L N du dv (some (.away s)) (some (.away t))
  | toGate (s) (length : du s + L = N) :
      SleeveEnds L N du dv (some (.away s)) (some (.neutral s))
  | fromGate (t) (length : dv t + L = N) :
      SleeveEnds L N du dv (some (.neutral t)) (some (.away t))

theorem Crossing.sleeveEnds {c : Fin G.nE → ℕ} {b e u v s t} (h : Crossing c b e u v s t) :
    SleeveEnds (cutLength c e) (cutScale G c) (fun r => rootHeight c r u) (fun r => rootHeight c r v)
      (role c b u v) (role c b v u) := by
  rw [h.outward_role,h.reverse.outward_role]
  have up := h.up
  have down := h.down
  have total := h.total
  have pos := h.priced
  split_ifs <;> first
    | exact .outward _ up
    | exact .inward _ down
    | apply SleeveEnds.seam _ _ h.different
      change rootHeight c s u + cutLength c e + rootHeight c t v = 2 * cutScale G c
      omega
    | apply SleeveEnds.toGate
      change rootHeight c s u + cutLength c e = cutScale G c
      omega
    | apply SleeveEnds.fromGate
      change rootHeight c t v + cutLength c e = cutScale G c
      omega
    | omega

def Compatible {T : Type} : Option (PortRole T) → Option (PortRole T) → Prop
  | some (.toward s),some (.away t) | some (.away s),some (.toward t) => s = t
  | some (.neutral s),some (.neutral t) => s ≠ t
  | _,_ => False

theorem compatible_symm {T : Type} {x y : Option (PortRole T)} :
    Compatible x y → Compatible y x := by
  cases x with
  | none => simp [Compatible]
  | some x =>
    cases y with
    | none => cases x <;> simp [Compatible]
    | some y => cases x <;> cases y <;> simp [Compatible,eq_comm]

private theorem compatible_through_owner {c : Fin G.nE → ℕ} {b e j base u v u' v' x s y}
    (left : Crossing c b e u v x s) (right : Crossing c b j u' v' s y)
    (hu : u ∈ CutParity.zeroComponent G c base) (hu' : u' ∈ CutParity.zeroComponent G c base) :
    Compatible (role c b u v) (role c b u' v') := by
  have here := (height_on_island c hu s).trans (height_on_island c hu' s).symm
  have lhs := left.total
  have rhs := right.total
  by_cases lo : rootHeight c s u < cutScale G c
  · rw [left.outward_role,right.outward_role]
    simp [show ¬rootHeight c x u < cutScale G c by omega,
      show cutScale G c < rootHeight c x u by omega,
      show rootHeight c s u' < cutScale G c by omega,Compatible]
  by_cases hi : cutScale G c < rootHeight c s u
  · have other := (height_on_island c hu y).trans (height_on_island c hu' y).symm
    have root₁ := (ballRoot_some_iff c b u x).mpr ⟨left.sourceColor,by omega⟩
    have root₂ := (ballRoot_some_iff c b u y).mpr ⟨right.destinationColor,by omega⟩
    have eq := Option.some.inj (root₁.symm.trans root₂)
    rw [left.outward_role,right.outward_role]
    simp [show rootHeight c x u < cutScale G c by omega,
      show ¬rootHeight c s u' < cutScale G c by omega,
      show cutScale G c < rootHeight c s u' by omega,
      show rootHeight c y u < cutScale G c by omega,Compatible,eq]
  · rw [left.outward_role,right.outward_role]
    simp [show ¬rootHeight c x u < cutScale G c by omega,
      show ¬cutScale G c < rootHeight c x u by omega,
      show ¬rootHeight c s u' < cutScale G c by omega,
      show ¬cutScale G c < rootHeight c s u' by omega,Compatible,right.different]

/-- Two independently witnessed ports in opposite pooled banks can always
be sewn. If the component belongs to a third ball, uniqueness identifies
the nonowner roots of the two witnesses. Tied heights yield distinct
neutral labels directly. -/
theorem compatible_of_opposite_banks {c : Fin G.nE → ℕ}
    {b e j base u v u' v' x₁ y₁ x₂ y₂} {a : Fin n} {d : Fin m}
    (left : Crossing c b e u v x₁ y₁) (right : Crossing c b j u' v' x₂ y₂)
    (hu : u ∈ CutParity.zeroComponent G c base) (hu' : u' ∈ CutParity.zeroComponent G c base)
    (f : Pinned G) (hf : f ∈ minimizers G c) (mid : f.val base = .midpoint a d)
    (opposite : towardOwner c (owner b a d) u v ↔ ¬towardOwner c (owner b a d) u' v') :
    Compatible (role c b u v) (role c b u' v') := by
  have p := left.midpoint_owner f hf ((CutParity.zeroComponent_constant G c hu f hf).symm.trans mid)
  have q := right.midpoint_owner f hf ((CutParity.zeroComponent_constant G c hu' f hf).symm.trans mid)
  rw [left.towardOwner_iff p,right.towardOwner_iff q] at opposite
  by_cases one : owner b a d = y₁
  · have two := q.resolve_right (opposite.mp one)
    obtain rfl := one.symm.trans two
    exact compatible_through_owner left right hu hu'
  · have two : owner b a d = y₂ := by by_contra neg; exact one (opposite.mpr neg)
    obtain rfl := two.symm.trans (p.resolve_right one)
    exact compatible_symm (compatible_through_owner right left hu' hu)

/-- At a pure midpoint, a physical true-terminal arm of this color faces
the pooled owner precisely when its true label is the owner. -/
theorem pure_terminal_bank (c : Fin G.nE → ℕ) (dual : PinnedDuality G) {u : Fin G.nV}
    (b : Bool) (a : Fin n) (d : Fin m)
    (pure : ∀ f ∈ minimizers G c, f.val u = .midpoint a d) (t : Terminal n m)
    (color : terminalBlue t = b) :
    towardOwner c (owner b a d) u (G.terminal t) ↔ owner b a d = t := by
  have norm := (all_minimizers_price c dual).1
  unfold cutScale at norm
  rw [towardOwner,rootHeight_terminal,owner_height_at_pure c b a d pure]
  by_cases eq : owner b a d = t
  · rw [eq]
    cases t <;> simp [dist] <;> exact Finset.card_pos.mp (by omega)
  · have apart : dist (owner b a d) t = 2 := by
      cases t <;> cases b <;> simp_all [owner,dist,terminalBlue]
    simp [apart,eq,cutScale]; omega

/-- All-center islands have precisely the neutral height for every root. -/
theorem height_all_center (c : Fin G.nE → ℕ) {u : Fin G.nV}
    (center : ∀ f ∈ minimizers G c, f.val u = .center) (s : Terminal n m) :
    rootHeight c s u = cutScale G c := by
  unfold rootHeight cutScale
  have value (f : Pinned G) (hf : f ∈ minimizers G c) :
      siteDist (natural s) (f.val u) = 2 := by
    rw [center f hf]; cases s <;> rfl
  rw [Finset.sum_congr rfl value,Finset.sum_const,nsmul_eq_mul]
  simp [Nat.mul_comm]

end Multiflow.DoubleClique.Island.PortGeometry

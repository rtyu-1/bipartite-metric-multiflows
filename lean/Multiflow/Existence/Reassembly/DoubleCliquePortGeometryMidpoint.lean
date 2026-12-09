import Multiflow.Existence.Reassembly.DoubleCliquePortGeometry

/-! A midpoint coordinate restricts every visiting path of either color
to one fixed owner and fixes the two banks on the physical ports. -/
namespace Multiflow.DoubleClique.Island.PortGeometry

variable {n m : ℕ} {G : Network n m}

/-- Tightness in the aggregate forces tightness at each minimum labeling. -/
theorem minimizer_interval (c : Fin G.nE → ℕ) {v : Fin G.nV} {s t : Terminal n m}
    (tight : rootHeight c s v + rootHeight c t v = cutScale G c * dist s t)
    (f : Pinned G) (hf : f ∈ minimizers G c) :
    siteDist (natural s) (f.val v) + siteDist (natural t) (f.val v) =
      siteDist (natural s) (natural t) := by
  classical
  have le (g : Pinned G) : siteDist (natural s) (natural t) ≤
      siteDist (natural s) (g.val v) + siteDist (natural t) (g.val v) := by
    rw [siteDist_symm (natural t) (g.val v)]
    exact siteDist_triangle _ _ _
  apply Eq.symm
  apply (Finset.sum_eq_sum_iff_of_le (s := minimizers G c) (fun g _ => le g)).mp _ f hf
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, natural_distance]
  change _ = rootHeight c s v + rootHeight c t v
  rw [tight,cutScale]
  simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

def owner (b : Bool) (a : Fin n) (d : Fin m) : Terminal n m :=
  if b then .inr d else .inl a

/-- Every path crossing this island in a given color uses that coordinate's
owner at one end, even when other minimizing labels disagree with it. -/
theorem Crossing.midpoint_owner {c : Fin G.nE → ℕ} {b e u v s t}
    (h : Crossing c b e u v s t) (f : Pinned G) (hf : f ∈ minimizers G c)
    {a d} (mid : f.val u = .midpoint a d) :
    owner b a d = s ∨ owner b a d = t := by
  have cs := h.sourceColor
  have ct := h.destinationColor
  have ne := h.different
  have apart : dist s t = 2 := by
    cases s <;> cases t <;> simp_all [terminalBlue,dist]
  have eq := minimizer_interval c (v := u) (s := s) (t := t)
    (by rw [apart,Nat.mul_comm]; exact h.total) f hf
  rw [mid,natural_distance,apart] at eq
  cases s <;> cases t <;> cases b <;>
    simp_all [terminalBlue,owner,natural,siteDist,leftPrice,rightPrice] <;>
    split_ifs at eq <;> simp_all [eq_comm]

def towardOwner (c : Fin G.nE → ℕ) (owner : Terminal n m) (u v : Fin G.nV) : Prop :=
  rootHeight c owner v < rootHeight c owner u

theorem Crossing.towardOwner_iff {c : Fin G.nE → ℕ} {b e u v s t r}
    (h : Crossing c b e u v s t) (owned : r = s ∨ r = t) :
    towardOwner c r u v ↔ r = t := by
  have pos := h.priced
  have up := h.up
  have down := h.down
  rcases owned with eq | eq <;> subst r
  · constructor
    · intro closer
      unfold towardOwner at closer
      omega
    · intro same; exact (h.different same).elim
  · simp only [towardOwner,iff_true]; omega

/-- All ports at a midpoint-bearing island admit one physical two-bank
partition. Both mixed-coordinate and pure-midpoint islands use this rule. -/
theorem midpoint_banks_of_visit {c : Fin G.nE → ℕ} {b e j base u v u' v' s t}
    (left : Crossing c b e u v t s) (right : Crossing c b j u' v' s t)
    (hu : u ∈ CutParity.zeroComponent G c base)
    (f : Pinned G) (hf : f ∈ minimizers G c) {a d} (mid : f.val base = .midpoint a d) :
    (towardOwner c (owner b a d) u v ↔ owner b a d = s) ∧
    (towardOwner c (owner b a d) u' v' ↔ owner b a d = t) ∧
    (towardOwner c (owner b a d) u v ↔ ¬towardOwner c (owner b a d) u' v') := by
  have localMid := (CutParity.zeroComponent_constant G c hu f hf).symm.trans mid
  have cases' := left.midpoint_owner f hf localMid
  have lhs := left.towardOwner_iff cases'
  have rhs := right.towardOwner_iff cases'.symm
  refine ⟨lhs,rhs,?_⟩
  rw [lhs,rhs]
  rcases cases' with eq | eq <;> rw [eq] <;> simp [right.different, right.different.symm]

theorem owner_height_at_pure (c : Fin G.nE → ℕ) {u : Fin G.nV} (b : Bool) (a d)
    (pure : ∀ f ∈ minimizers G c, f.val u = .midpoint a d) :
    rootHeight c (owner b a d) u = (minimizers G c).card := by
  unfold rootHeight
  have value (f : Pinned G) (hf : f ∈ minimizers G c) :
      siteDist (natural (owner b a d)) (f.val u) = 1 := by
    rw [pure f hf]
    cases b <;> simp [owner,natural,siteDist,leftPrice,rightPrice]
  simp [Finset.sum_congr rfl value]

/-- The owner-facing bank of a pure midpoint has no ordinary sleeve. -/
theorem pure_ordinary_side {c : Fin G.nE → ℕ} {u v : Fin G.nV} (b : Bool) (a d)
    (pure : ∀ f ∈ minimizers G c, f.val u = .midpoint a d)
    (core : ∀ f ∈ minimizers G c, CoreSite (f.val v)) : ¬towardOwner c (owner b a d) u v := by
  unfold towardOwner
  rw [owner_height_at_pure c b a d pure, not_lt]
  calc
    (minimizers G c).card = ∑ _f ∈ minimizers G c, (1 : ℕ) := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro f hf
      have loc := core f hf
      generalize hq : f.val v = q at loc ⊢
      cases loc <;> cases b <;> simp [owner,natural,siteDist,leftPrice,rightPrice] <;>
        split <;> decide

/-- Any cross-color visit to an ordinary vertex forces the same midpoint
in every minimizing coordinate, with both owners prescribed by the path. -/
theorem cross_visit_pure (c : Fin G.nE → ℕ) {u : Fin G.nV} {a : Fin n} {d : Fin m}
    (tight : rootHeight c (.inl a) u + rootHeight c (.inr d) u = cutScale G c)
    (core : ∀ f ∈ minimizers G c, CoreSite (f.val u)) :
    ∀ f ∈ minimizers G c, f.val u = .midpoint a d := by
  intro f hf
  have eq := minimizer_interval c (v := u) (s := .inl a) (t := .inr d)
    (by simpa [dist] using tight) f hf
  cases hc : f.val u with
  | center => simp [hc,natural,siteDist,leftPrice,rightPrice] at eq
  | left i => have h := core f hf; rw [hc] at h; cases h
  | right j => have h := core f hf; rw [hc] at h; cases h
  | midpoint i j =>
    rw [hc,siteDist_symm (natural (.inr d))] at eq
    obtain ⟨rfl,rfl⟩ := (cross_midpoint_iff i a j d).mp eq
    rfl

end Multiflow.DoubleClique.Island.PortGeometry

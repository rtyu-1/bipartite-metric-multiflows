import Multiflow.Existence.Reassembly.DoubleCliquePortGeometryFees

/-! Read the same physical labels in the reverse direction, including
owner arms used only by a mixed-color path. -/
namespace Multiflow.DoubleClique.Island.PortGeometry

variable {n m : ℕ} {G : Network n m}

theorem arm_price (c : Fin G.nE → ℕ) {e u} (s : Terminal n m)
    (adj : G.Joins e u (G.terminal s)) : cutLength c e = rootHeight c s u := by
  unfold cutLength rootHeight
  apply Finset.sum_congr rfl
  intro f _
  rcases adj with h|h <;> simp [h,f.property,siteDist_symm (f.val u) (natural s)]

theorem pure_owner_role (c : Fin G.nE → ℕ) (dual : PinnedDuality G)
    {u} (b : Bool) (a : Fin n) (d : Fin m) (pure : ∀ f ∈ minimizers G c, f.val u = .midpoint a d) :
    role c b u (G.terminal (owner b a d)) = some (.toward (owner b a d)) := by
  have norm := (all_minimizers_price c dual).1
  unfold cutScale at norm
  have col : terminalBlue (owner b a d) = b := by cases b <;> rfl
  have height := owner_height_at_pure c b a d pure
  have ball := (ballRoot_some_iff c b u (owner b a d)).mpr ⟨col,by unfold cutScale; omega⟩
  unfold role
  rw [ball]
  have self : dist (owner b a d) (owner b a d) = 0 := by cases b <;> simp [owner,dist]
  simp only [rootHeight_terminal,self,Nat.mul_zero,if_pos (show 0 < rootHeight c (owner b a d) u by omega)]

open scoped Classical in
/-- The fixed owner is the unique ball root of its color in a pure
component. Its physical role is defined even in the absence of any
same-color geodesic witness on the port. -/
theorem pure_role (c : Fin G.nE → ℕ) (dual : PinnedDuality G) {u v}
    (b : Bool) (a : Fin n) (d : Fin m) (pure : ∀ f ∈ minimizers G c, f.val u = .midpoint a d) :
    role c b u v = if towardOwner c (owner b a d) u v then some (.toward (owner b a d))
      else some (.away (owner b a d)) := by
  have norm := (all_minimizers_price c dual).1
  unfold cutScale at norm
  have col : terminalBlue (owner b a d) = b := by cases b <;> rfl
  have height := owner_height_at_pure c b a d pure
  have ball := (ballRoot_some_iff c b u (owner b a d)).mpr ⟨col,by unfold cutScale; omega⟩
  unfold role
  rw [ball]
  unfold towardOwner
  by_cases hit : rootHeight c (owner b a d) v < rootHeight c (owner b a d) u <;> simp [hit]

theorem pure_compatible_of_opposite {c : Fin G.nE → ℕ} (dual : PinnedDuality G)
    {u v u' v'} (b : Bool) (a : Fin n) (d : Fin m)
    (pure : ∀ f ∈ minimizers G c, f.val u = .midpoint a d)
    (pure' : ∀ f ∈ minimizers G c, f.val u' = .midpoint a d)
    (opposite : towardOwner c (owner b a d) u v ↔ ¬towardOwner c (owner b a d) u' v') :
    Compatible (role c b u v) (role c b u' v') := by
  rw [pure_role c dual b a d pure,pure_role c dual b a d pure']
  by_cases l : towardOwner c (owner b a d) u v <;>
    by_cases r : towardOwner c (owner b a d) u' v' <;> simp_all [Compatible]

/-- The owner-facing direction in a pure midpoint component can be used
only by the private terminal arm of the true owner. -/
theorem pure_owner_port_is_terminal (c : Fin G.nE → ℕ) (dual : PinnedDuality G)
    {u v} (a : Fin n) (d : Fin m) (index : Bool)
    (pure : ∀ f ∈ minimizers G c, f.val u = .midpoint a d)
    (core : CutParity.Ordinary G v → ∀ f ∈ minimizers G c, CoreSite (f.val v))
    (toward : towardOwner c (owner (actualColor G v index) a d) u v) :
    v = G.terminal (owner (actualColor G v index) a d) := by
  classical
  by_cases ord : CutParity.Ordinary G v
  · exact (pure_ordinary_side _ _ _ pure (core ord) toward).elim
  unfold CutParity.Ordinary at ord
  push_neg at ord
  obtain ⟨t,rfl⟩ := ord
  rw [actualColor_terminal] at toward ⊢
  exact congrArg G.terminal ((pure_terminal_bank c dual (terminalBlue t) a d pure t rfl).mp toward).symm

/-- Exact local decoding of either pooled specification. The only admitted
cross-color payments are two owner arms at a pure island. -/
theorem bank_pays_iff (pure b b' x y : Bool) :
    Pays (if pure then .midpoint 0 0 else .center) (bankTerminal b x) (bankTerminal b' y) ↔
    (b = b' ∧ x ≠ y) ∨ (b ≠ b' ∧ pure = true ∧ x = true ∧ y = true) := by
  cases pure <;> cases b <;> cases b' <;> cases x <;> cases y <;> unfold Pays <;> decide

theorem center_pays_iff (s t : Terminal n m) :
    Pays .center s t ↔ terminalBlue s = terminalBlue t ∧ s ≠ t := by
  cases s <;> cases t <;> simp [Pays,terminalBlue,dist,natural,siteDist,leftPrice,rightPrice]
    <;> split <;> simp_all

theorem center_port_decode {c : Fin G.nE → ℕ} {base u v b e s t}
    (center : ∀ f ∈ minimizers G c, f.val base = .center)
    (hu : u ∈ CutParity.zeroComponent G c base) (h : Crossing c b e u v s t) :
    role c b u v = some (.neutral t) := by
  have hs := (height_on_island c hu s).trans (height_all_center c center s)
  simp [h.outward_role,hs]

/-- A paid same-color segment on the actual pooled labeling yields a
geometrically admissible pair even if its two original witnesses differ. -/
theorem pooled_paid_compatible {c : Fin G.nE → ℕ}
    {base u v u' v' e j b s₁ t₁ s₂ t₂} {a : Fin n} {d : Fin m}
    (f : Pinned G) (hf : f ∈ minimizers G c) (mid : f.val base = .midpoint a d)
    (h : Crossing c b e u v s₁ t₁) (k : Crossing c b j u' v' s₂ t₂)
    (hu : u ∈ CutParity.zeroComponent G c base) (hv : v ∉ CutParity.zeroComponent G c base)
    (hu' : u' ∈ CutParity.zeroComponent G c base) (hv' : v' ∉ CutParity.zeroComponent G c base)
    (adj : G.Joins e u v) (adj' : G.Joins j u' v') {i i' : Bool}
    (col : actualColor G v i = b) (col' : actualColor G v' i' = b)
    (paid : let label := pooledLabel c (CutParity.zeroComponent G c base) a d
      Pays (pooledSite c base a d) (label e i) (label j i')) :
    Compatible (role c b u v) (role c b u' v') := by
  classical
  dsimp only at paid
  rw [pooled_label_at c _ a d adj hu hv _ _ col,pooled_label_at c _ a d adj' hu' hv' _ _ col'] at paid
  let flag := decide (∀ g ∈ minimizers G c, g.val base = .midpoint a d)
  have eq : pooledSite c base a d = if flag then .midpoint 0 0 else .center := by simp [pooledSite,flag]
  rw [eq] at paid
  have diff := (bank_pays_iff flag b b _ _).mp paid
  have bad : decide (towardOwner c (owner b a d) u v) ≠ decide (towardOwner c (owner b a d) u' v') := by
    simpa using diff
  apply compatible_of_opposite_banks h k hu hu' f hf mid
  by_cases l : towardOwner c (owner b a d) u v <;>
    by_cases r : towardOwner c (owner b a d) u' v' <;> simp_all

/-- Which specification applies follows solely from the finite set of
minimizers and the normalized ordinary-core property. -/
theorem center_or_midpoint_coordinate (c : Fin G.nE → ℕ) (base : Fin G.nV)
    (core : ∀ f ∈ minimizers G c, CoreSite (f.val base)) :
    (∀ f ∈ minimizers G c, f.val base = .center) ∨
    ∃ (f : Pinned G) (_ : f ∈ minimizers G c) (a : Fin n) (d : Fin m), f.val base = .midpoint a d := by
  classical
  by_cases center : ∀ f ∈ minimizers G c, f.val base = .center
  · exact Or.inl center
  push_neg at center
  obtain ⟨f,hf,notCenter⟩ := center
  right
  refine ⟨f,hf,?_⟩
  have loc := core f hf
  generalize hx : f.val base = z at loc notCenter ⊢
  cases loc with
  | center => contradiction
  | midpoint a d => exact ⟨a,d,rfl⟩

end Multiflow.DoubleClique.Island.PortGeometry

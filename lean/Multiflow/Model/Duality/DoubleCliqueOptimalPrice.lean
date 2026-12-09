import Multiflow.Model.Duality.DoubleCliqueFreeDuality

/-! Cut the supply graph along the union of the positive supports of all
minimum pinned potentials. The edge length used for sewing is integer
valued, with one common normalization for all pairs of terminals. -/
namespace Multiflow.DoubleClique.Island

variable {n m : ℕ} {G : Network n m}

noncomputable def minimizers (G : Network n m) (c : Fin G.nE → ℕ) : Finset (Pinned G) := by
  classical
  letI : Fintype (Pinned G) := Fintype.ofFinite _
  exact Finset.univ.filter (fun f => ∀ g, pinnedCost c f ≤ pinnedCost c g)

theorem mem_minimizers (c : Fin G.nE → ℕ) (f : Pinned G) :
    f ∈ minimizers G c ↔ ∀ g, pinnedCost c f ≤ pinnedCost c g := by
  classical
  simp [minimizers]

noncomputable def cutLength (c : Fin G.nE → ℕ) (e : Fin G.nE) : ℕ :=
  ∑ f ∈ minimizers G c, siteDist (f.val (G.edge e).1) (f.val (G.edge e).2)

noncomputable def cutScale (G : Network n m) (c : Fin G.nE → ℕ) : ℕ :=
  2 * (minimizers G c).card

/-- The root distance used to orient the ports of an island. -/
noncomputable def rootHeight (c : Fin G.nE → ℕ) (s : Terminal n m) (v : Fin G.nV) : ℕ :=
  ∑ f ∈ minimizers G c, siteDist (natural s) (f.val v)

theorem rootHeight_terminal (c : Fin G.nE → ℕ) (s t : Terminal n m) :
    rootHeight c s (G.terminal t) = cutScale G c * dist s t := by
  classical
  simp [rootHeight, fun (f : Pinned G) => f.property t, natural_distance,
    cutScale, Nat.mul_left_comm, Nat.mul_assoc]

theorem rootHeight_edge (c : Fin G.nE → ℕ) (s : Terminal n m) (e : Fin G.nE)
    {u v} (he : G.Joins e u v) : rootHeight c s v ≤ rootHeight c s u + cutLength c e := by
  classical
  unfold rootHeight cutLength
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro f _
  have tri := siteDist_triangle (natural s) (f.val u) (f.val v)
  rcases he with h|h
  · simpa only [h] using tri
  · simpa only [h, siteDist_symm (f.val v) (f.val u)] using tri

theorem rootHeight_separation (c : Fin G.nE → ℕ) (s t : Terminal n m) (v : Fin G.nV) :
    cutScale G c * dist s t ≤ rootHeight c s v + rootHeight c t v := by
  classical
  rw [← rootHeight_terminal (G := G) c s t]
  unfold rootHeight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro f _
  rw [f.property t, siteDist_symm (natural t) (f.val v)]
  exact siteDist_triangle _ _ _

theorem disjoint_root_balls (c : Fin G.nE → ℕ) {s t : Terminal n m} (apart : dist s t = 2)
    {v : Fin G.nV} (inside : rootHeight c s v < cutScale G c) :
    cutScale G c < rootHeight c t v := by
  have lower := rootHeight_separation c s t v
  rw [apart] at lower
  omega

/-- The components of the zero-length graph are exactly the regions on
which every minimum pinned potential is constant along edges. -/
theorem cutLength_zero_iff (c : Fin G.nE → ℕ) (e : Fin G.nE) :
    cutLength c e = 0 ↔ ∀ f ∈ minimizers G c, f.val (G.edge e).1 = f.val (G.edge e).2 := by
  classical
  simp [cutLength, Finset.sum_eq_zero_iff, siteDist_eq_zero]

private theorem length_sum (c : Fin G.nE → ℕ) (e : Fin G.nE) :
    (cutLength c e : ℝ) = 2 * ∑ f ∈ minimizers G c, lengthOf (G := G) f.val e := by
  classical
  simp [cutLength, lengthOf, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  ring

private theorem route_sum (c : Fin G.nE → ℕ) (p : Route G) :
    pathLength (fun e => (cutLength c e : ℝ)) p =
      2 * ∑ f ∈ minimizers G c, pathLength (lengthOf (G := G) f.val) p := by
  classical
  unfold pathLength
  simp_rw [length_sum c]
  rw [Finset.sum_comm (s := minimizers G c), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : p.uses e = true <;> simp [h]

private theorem path_div (L : Fin G.nE → ℝ) (N : ℝ) (p : Route G) :
    pathLength (fun e => L e / N) p = pathLength L p / N := by
  unfold pathLength
  simp only [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : p.uses e = true <;> simp [h]

theorem cut_admissible (c : Fin G.nE → ℕ) (h : 0 < cutScale G c) :
    Admissible G (fun e => (cutLength c e : ℝ) / cutScale G c) := by
  classical
  refine ⟨fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),fun p => ?_⟩
  rw [path_div, le_div_iff₀ (Nat.cast_pos.mpr h), route_sum]
  have bound := Finset.sum_le_sum (s := minimizers G c) (fun (f : Pinned G) _ =>
    (pinned_admissible f.val f.property).2 p)
  simp only [Finset.sum_const, nsmul_eq_mul] at bound
  simp only [cutScale, Nat.cast_mul, Nat.cast_ofNat]
  linarith

private theorem cost_sum (c : Fin G.nE → ℕ) :
    dualCost G c (fun e => (cutLength c e : ℝ)) =
      2 * ∑ f ∈ minimizers G c, pinnedCost c f := by
  classical
  unfold pinnedCost dualCost
  simp_rw [length_sum c, mul_assoc, Finset.sum_mul]
  rw [Finset.sum_comm (s := minimizers G c), Finset.mul_sum]

private theorem cost_div (c : Fin G.nE → ℕ) (L : Fin G.nE → ℝ) (N : ℝ) :
    dualCost G c (fun e => L e / N) = dualCost G c L / N := by
  unfold dualCost
  simp only [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  ring

/-- The all-optima cut length is simultaneously dual-tight, and every
positive-capacity edge outside the cut is slack in one common optimum. -/
theorem all_minimizers_price (c : Fin G.nE → ℕ) (dual : PinnedDuality G) :
    0 < cutScale G c ∧ Admissible G (fun e => (cutLength c e : ℝ) / cutScale G c) ∧
    ∃ F : Stock G, Optimal G c F ∧
      value F = dualCost G c (fun e => (cutLength c e : ℝ) / cutScale G c) ∧
      (∀ e, 0 < c e → cutLength c e = 0 → load F e < (c e : ℝ)) := by
  classical
  obtain ⟨H,g,nn,cap,attain⟩ := dual (fun e => (c e : ℝ)) (fun _ => Nat.cast_nonneg _)
  have hf : Feasible G c H := ⟨nn,cap⟩
  change value H = pinnedCost c g at attain
  have least : ∀ f : Pinned G, pinnedCost c g ≤ pinnedCost c f := fun f =>
    attain ▸ weakDuality (pinned_admissible f.val f.property) hf
  have card : 0 < (minimizers G c).card :=
    Finset.card_pos.mpr ⟨g,(mem_minimizers c g).mpr least⟩
  have norm : 0 < cutScale G c := Nat.mul_pos (by decide) card
  refine ⟨norm, cut_admissible c norm, ?_⟩
  let S := Finset.univ.filter (fun e => 0 < c e ∧ cutLength c e = 0)
  obtain ⟨F,opt,slack,_⟩ := zero_price_region c dual S
    (fun e he => (Finset.mem_filter.mp he).2.1) (by
      intro e he f minimal
      have eq := (cutLength_zero_iff c e).mp (Finset.mem_filter.mp he).2.2 f
        ((mem_minimizers c f).mpr minimal)
      unfold lengthOf
      simp [(siteDist_eq_zero _ _).mpr eq])
  have tight : value F = pinnedCost c g := (weakDuality
    (pinned_admissible g.val g.property) opt.1).antisymm (attain.symm.trans_le (opt.2 H hf))
  refine ⟨F,opt,?_,fun e pos zero => slack e (Finset.mem_filter.mpr ⟨Finset.mem_univ _,pos,zero⟩)⟩
  have same : ∀ f ∈ minimizers G c, pinnedCost c f = pinnedCost c g := fun f hf' =>
    ((mem_minimizers c f).mp hf' g).antisymm (least f)
  rw [cost_div, cost_sum, Finset.sum_congr rfl same, Finset.sum_const, nsmul_eq_mul,
    eq_div_iff (Nat.cast_pos.mpr norm).ne', tight]
  simp only [cutScale,Nat.cast_mul,Nat.cast_ofNat]
  ring

/-- Equality at an arbitrary minimizer, for every optimal stock, including
the common interior stock selected by `all_minimizers_price`. -/
theorem tight_at_minimizer (c : Fin G.nE → ℕ) (dual : PinnedDuality G)
    {F : Stock G} (hf : Optimal G c F) {f : Pinned G} (h : f ∈ minimizers G c) :
    value F = pinnedCost c f := by
  obtain ⟨H,g,nn,cap,attain⟩ := dual (fun e => (c e : ℝ)) (fun _ => Nat.cast_nonneg _)
  change value H = pinnedCost c g at attain
  exact (weakDuality (pinned_admissible f.val f.property) hf.1).antisymm
    (((mem_minimizers c f).mp h g).trans (attain.symm.trans_le (hf.2 H ⟨nn,cap⟩)))

noncomputable def cutWalkLength (c : Fin G.nE → ℕ) (xs : List (Fin G.nE × Fin G.nV)) : ℕ :=
  (xs.map (fun z => cutLength c z.1)).sum

theorem cutWalkLength_append (c : Fin G.nE → ℕ) (xs ys : List (Fin G.nE × Fin G.nV)) :
    cutWalkLength c (xs ++ ys) = cutWalkLength c xs + cutWalkLength c ys := by
  simp [cutWalkLength]

private theorem dist_self (s : Terminal n m) : dist s s = 0 := by cases s <;> simp [dist]

private theorem height_walk (c : Fin G.nE → ℕ) (s : Terminal n m) (xs : List (Fin G.nE × Fin G.nV))
    {u v} (h : G.WalksTo u xs v) : rootHeight c s v ≤ rootHeight c s u + cutWalkLength c xs := by
  induction xs generalizing u with
  | nil =>
    change u = v at h
    simp [h,cutWalkLength]
  | cons z xs ih =>
    have hf := rootHeight_edge c s z.1 h.1
    have ht := ih h.2
    change _ ≤ _ + (cutLength c z.1 + cutWalkLength c xs)
    omega

private theorem height_walk_back (c : Fin G.nE → ℕ) (s : Terminal n m)
    (xs : List (Fin G.nE × Fin G.nV)) {u v} (h : G.WalksTo u xs v) :
    rootHeight c s u ≤ rootHeight c s v + cutWalkLength c xs := by
  induction xs generalizing u with
  | nil =>
    change u = v at h
    simp [h,cutWalkLength]
  | cons z xs ih =>
    have hf := rootHeight_edge c s z.1 h.1.symm
    have ht := ih h.2
    change _ ≤ _ + (cutLength c z.1 + cutWalkLength c xs)
    omega

private theorem cut_route_length (c : Fin G.nE → ℕ) (dual : PinnedDuality G)
    {F : Stock G} (opt : Optimal G c F) {p : Route G} {w : ℝ} (mem : (p,w) ∈ F)
    (pos : 0 < w) : cutWalkLength c p.steps = cutScale G c * dist p.src p.dst := by
  obtain ⟨norm,adm,H,ho,tight,_⟩ := all_minimizers_price c dual
  have eq := (opt.2 H ho.1).antisymm (ho.2 F opt.1)
  have hp := tight_of_positive_weight adm opt.1 (eq ▸ tight) (p,w) mem pos
  change pathLength (fun e => (cutLength c e : ℝ) / cutScale G c) p = (dist p.src p.dst : ℝ) at hp
  rw [path_div,div_eq_iff (Nat.cast_pos.mpr norm).ne',pathLength_eq_steps,mul_comm] at hp
  have castCost (xs : List (Fin G.nE × Fin G.nV)) :
      (cutWalkLength c xs : ℝ) = (xs.map fun z => (cutLength c z.1 : ℝ)).sum := by
    induction xs with
    | nil => simp [cutWalkLength]
    | cons x xs ih =>
      change ((cutLength c x.1 + cutWalkLength c xs : ℕ) : ℝ) = _
      simp [ih]
  rw [← castCost] at hp
  exact_mod_cast hp

/-- On every positive route, a contiguous physical segment advances the
height from the route's source by precisely the sum of its cut lengths.
Taking a singleton segment orients each physical port of a used sleeve. -/
theorem rootHeight_segment_of_positive (c : Fin G.nE → ℕ) (dual : PinnedDuality G)
    {F : Stock G} (opt : Optimal G c F) {p : Route G} {w : ℝ} (mem : (p,w) ∈ F) (pos : 0 < w)
    (before piece after : List (Fin G.nE × Fin G.nV)) {u v}
    (split : p.steps = before ++ piece ++ after)
    (first : G.WalksTo (G.terminal p.src) before u) (middle : G.WalksTo u piece v)
    (last : G.WalksTo v after (G.terminal p.dst)) :
    rootHeight c p.src u = cutWalkLength c before ∧
    rootHeight c p.src v = rootHeight c p.src u + cutWalkLength c piece := by
  have total := cut_route_length c dual opt mem pos
  have p₁ := height_walk c p.src before first
  have p₂ := height_walk c p.src piece middle
  have p₃ := height_walk c p.src after last
  simp only [rootHeight_terminal, dist_self, Nat.mul_zero, Nat.zero_add] at p₁
  rw [rootHeight_terminal] at p₃
  rw [split,cutWalkLength_append,cutWalkLength_append] at total
  omega

/-- Any segment witnessed by a positive route satisfies the seam price
identity. The two root-side terms use its actual physical endpoints. -/
theorem seam_price_of_positive (c : Fin G.nE → ℕ) (dual : PinnedDuality G)
    {F : Stock G} (opt : Optimal G c F) {p : Route G} {w : ℝ} (mem : (p,w) ∈ F) (pos : 0 < w)
    (before piece after : List (Fin G.nE × Fin G.nV)) {u v}
    (split : p.steps = before ++ piece ++ after)
    (first : G.WalksTo (G.terminal p.src) before u) (middle : G.WalksTo u piece v)
    (last : G.WalksTo v after (G.terminal p.dst)) :
    rootHeight c p.src u + cutWalkLength c piece + rootHeight c p.dst v =
      cutScale G c * dist p.src p.dst := by
  obtain ⟨a,b⟩ := rootHeight_segment_of_positive c dual opt mem pos before piece after
    split first middle last
  have total := cut_route_length c dual opt mem pos
  rw [split,cutWalkLength_append,cutWalkLength_append] at total
  have tail := height_walk_back c p.dst after last
  simp only [rootHeight_terminal, dist_self, Nat.mul_zero, Nat.zero_add] at tail
  have lower := rootHeight_separation c p.src p.dst v
  omega

/-- On a same-color positive route, any segment starting outside the open
source ball and ending outside the open destination ball has zero price.
In particular no positive sleeve can join two neutral islands. -/
theorem zero_between_neutral_banks (c : Fin G.nE → ℕ) (dual : PinnedDuality G)
    {F : Stock G} (opt : Optimal G c F) {p : Route G} {w : ℝ} (mem : (p,w) ∈ F) (pos : 0 < w)
    (same : dist p.src p.dst = 2)
    (before piece after : List (Fin G.nE × Fin G.nV)) {u v}
    (split : p.steps = before ++ piece ++ after)
    (first : G.WalksTo (G.terminal p.src) before u) (last : G.WalksTo v after (G.terminal p.dst))
    (left : cutScale G c ≤ rootHeight c p.src u) (right : cutScale G c ≤ rootHeight c p.dst v) :
    cutWalkLength c piece = 0 := by
  have total := cut_route_length c dual opt mem pos
  have head := height_walk c p.src before first
  have tail := height_walk_back c p.dst after last
  simp only [rootHeight_terminal, dist_self, Nat.mul_zero, Nat.zero_add] at head tail
  rw [split,cutWalkLength_append,cutWalkLength_append,same] at total
  omega

end Multiflow.DoubleClique.Island

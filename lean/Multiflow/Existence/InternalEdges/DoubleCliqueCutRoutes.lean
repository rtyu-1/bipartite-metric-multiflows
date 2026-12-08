import Multiflow.Model.Duality.DoubleCliqueOptimalPrice

/-! Cutting the actual ordered physical edge occurrences of a real optimal
route. All metric statements are in the doubled units of the site graph. -/
namespace Multiflow.DoubleClique.Island

variable {n m : ℕ} {G : Network n m}

abbrev PhysicalSteps (G : Network n m) := List (Fin G.nE × Fin G.nV)

/-- Each constructor records the whole uncut run before the next sleeve.
The input list is an index, so the pieces recover the route with its order,
edge identities, and multiplicities. The first or last run may be empty. -/
inductive CutWalk (G : Network n m) (marked : Fin G.nE → Prop) :
    Fin G.nV → PhysicalSteps G → Fin G.nV → Type where
  | last {u v} (run : PhysicalSteps G) (walk : G.WalksTo u run v)
      (clear : ∀ z ∈ run, ¬ marked z.1) : CutWalk G marked u run v
  | sleeve {u v w t} (run : PhysicalSteps G) (walk : G.WalksTo u run v)
      (clear : ∀ z ∈ run, ¬ marked z.1) (e : Fin G.nE) (priced : marked e)
      (joins : G.Joins e v w) {tail : PhysicalSteps G} (rest : CutWalk G marked w tail t) :
      CutWalk G marked u (run ++ (e,w) :: tail) t

private def CutWalk.prependClear {marked : Fin G.nE → Prop} {u v t}
    (e : Fin G.nE) (joins : G.Joins e u v) (unmarked : ¬ marked e) {xs : PhysicalSteps G}
    (pieces : CutWalk G marked v xs t) : CutWalk G marked u ((e,v)::xs) t := by
  cases pieces with
  | last =>
    apply CutWalk.last
    · exact ⟨joins, by assumption⟩
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨unmarked, by assumption⟩
  | sleeve run walk clear j priced edge rest =>
    exact .sleeve ((e,v)::run) ⟨joins,walk⟩ (by simpa using And.intro unmarked clear)
      j priced edge rest

def cutWalk (marked : Fin G.nE → Prop) [DecidablePred marked] (xs : PhysicalSteps G)
    {u t} (walk : G.WalksTo u xs t) : CutWalk G marked u xs t := by
  induction xs generalizing u with
  | nil => exact .last [] walk (by simp)
  | cons z rest ih =>
    obtain ⟨e,v⟩ := z
    have pieces := ih walk.2
    by_cases h : marked e
    · exact .sleeve [] rfl (by simp) e h walk.1 pieces
    · exact pieces.prependClear e walk.1 h

/-- The doubled price of a list of physical edges for one site map. -/
def siteCost (f : Fin G.nV → Site n m) (xs : PhysicalSteps G) : ℕ :=
  (xs.map fun z => siteDist (f (G.edge z.1).1) (f (G.edge z.1).2)).sum

theorem siteCost_append (f : Fin G.nV → Site n m) (xs ys : PhysicalSteps G) :
    siteCost f (xs ++ ys) = siteCost f xs + siteCost f ys := by simp [siteCost]

theorem distance_le_siteCost (f : Fin G.nV → Site n m) (xs : PhysicalSteps G)
    {u v} (walk : G.WalksTo u xs v) : siteDist (f u) (f v) ≤ siteCost f xs := by
  induction xs generalizing u with
  | nil =>
    change u = v at walk
    subst v
    simp [siteCost, (siteDist_eq_zero _ _).mpr rfl]
  | cons z xs ih =>
    obtain ⟨e,w⟩ := z
    obtain ⟨joins, tail⟩ := walk
    have h := (siteDist_triangle (f u) (f w) (f v)).trans (Nat.add_le_add_left (ih tail) _)
    rcases joins with he | he
    · simpa [siteCost, he] using h
    · simpa [siteCost, he, siteDist_symm (f w) (f u)] using h

private theorem twice_prices (f : Fin G.nV → Site n m) (xs : PhysicalSteps G) :
    (siteCost f xs : ℝ) = 2 * (xs.map fun z => lengthOf (G := G) f z.1).sum := by
  induction xs with
  | nil => simp [siteCost]
  | cons z xs ih =>
    change ((siteDist (f (G.edge z.1).1) (f (G.edge z.1).2) + siteCost f xs : ℕ) : ℝ) = _
    rw [Nat.cast_add, ih]
    simp only [List.map_cons, List.sum_cons, lengthOf]
    ring

theorem siteCost_of_positive_route (f : Fin G.nV → Site n m)
    (pins : ∀ s, f (G.terminal s) = natural s) {c : Fin G.nE → ℕ} {F : Stock G}
    (feas : Feasible G c F) (optimalPrice : value F = dualCost G c (lengthOf f))
    {p : Route G} {a : ℝ} (mem : (p,a) ∈ F) (pos : 0 < a) :
    siteCost f p.steps = siteDist (natural p.src) (natural p.dst) := by
  have hp := tight_of_positive_weight (pinned_admissible f pins) feas optimalPrice (p,a) mem pos
  change pathLength _ p = (dist p.src p.dst : ℝ) at hp
  rw [pathLength_eq_steps] at hp
  rw [natural_distance]
  have h := twice_prices f p.steps
  rw [hp] at h
  exact_mod_cast h

/-- An arbitrary contiguous physical subwalk of a positive-weight route is
geodesic at every pinned potential attaining the optimum. Its endpoints also
occur in order on the interval between the two true terminal labels. -/
theorem geodesic_piece_of_positive_route (f : Fin G.nV → Site n m)
    (pins : ∀ s, f (G.terminal s) = natural s) {c : Fin G.nE → ℕ} {F : Stock G}
    (feas : Feasible G c F) (optimalPrice : value F = dualCost G c (lengthOf f))
    {p : Route G} {a : ℝ} (mem : (p,a) ∈ F) (pos : 0 < a)
    (before piece after : PhysicalSteps G) {u v}
    (split : p.steps = before ++ piece ++ after)
    (first : G.WalksTo (G.terminal p.src) before u) (middle : G.WalksTo u piece v)
    (last : G.WalksTo v after (G.terminal p.dst)) :
    siteCost f piece = siteDist (f u) (f v) ∧
    siteDist (natural p.src) (f u) + siteDist (f u) (f v) + siteDist (f v) (natural p.dst)
      = siteDist (natural p.src) (natural p.dst) := by
  have total := siteCost_of_positive_route f pins feas optimalPrice mem pos
  rw [split, siteCost_append, siteCost_append] at total
  have b := distance_le_siteCost f before first
  have q := distance_le_siteCost f piece middle
  have h := distance_le_siteCost f after last
  rw [pins] at b h
  have tri := siteDist_triangle (natural p.src) (f u) (f v)
  have tri' := siteDist_triangle (natural p.src) (f v) (natural p.dst)
  omega

/-- Factor at a specified used physical edge. This retains its actual
orientation in the route, even when the supply has parallel edges. -/
theorem factor_used_edge (xs : PhysicalSteps G) {s t e} (walk : G.WalksTo s xs t)
    (used : e ∈ xs.map Prod.fst) : ∃ (before after : PhysicalSteps G) (u v : Fin G.nV),
    xs = before ++ (e,v)::after ∧ G.WalksTo s before u ∧ G.Joins e u v ∧
    G.WalksTo v after t := by
  induction xs generalizing s with
  | nil => simp at used
  | cons z xs ih =>
    obtain ⟨j,w⟩ := z
    rcases List.mem_cons.mp used with h | h
    · change e = j at h
      subst j
      exact ⟨[],xs,s,w,rfl,rfl,walk.1,walk.2⟩
    · obtain ⟨before,after,u,v,split,first,edge,last⟩ := ih walk.2 h
      exact ⟨(j,w)::before,after,u,v,congrArg ((j,w) :: ·) split,⟨walk.1,first⟩,edge,last⟩

/-- Ordinary labels in a normalized instance. -/
inductive CoreSite : Site n m → Prop where
  | center : CoreSite .center
  | midpoint (a : Fin n) (b : Fin m) : CoreSite (.midpoint a b)

private theorem core_between_cross (i : Fin n) (j : Fin m) {u : Site n m}
    (core : CoreSite u)
    (between : siteDist (.left i) u + siteDist u (.right j) = 2) :
    u = .midpoint i j := by
  cases core with
  | center => norm_num [siteDist, leftPrice] at between
  | midpoint a b =>
    obtain ⟨rfl,rfl⟩ := (cross_midpoint_iff a i b j).mp between
    rfl

private theorem cross_core_unique (s t : Terminal n m) (cross : dist s t = 1)
    {u v : Site n m} (hu : CoreSite u) (hv : CoreSite v)
    (interval : siteDist (natural s) u + siteDist u v + siteDist v (natural t) =
      siteDist (natural s) (natural t)) : u = v := by
  have ds := siteDist_triangle (natural s) u v
  have dt := siteDist_triangle u v (natural t)
  have dsu := siteDist_triangle (natural s) u (natural t)
  have dsv := siteDist_triangle (natural s) v (natural t)
  have sumEq : siteDist (natural s) (natural t) = 2 := by rw [natural_distance, cross]
  have bu : siteDist (natural s) u + siteDist u (natural t) = 2 := by omega
  have bv : siteDist (natural s) v + siteDist v (natural t) = 2 := by omega
  cases s with
  | inl i =>
    cases t with
    | inl j => by_cases he : i = j <;> simp [dist, he] at cross
    | inr j => exact (core_between_cross i j hu bu).trans (core_between_cross i j hv bv).symm
  | inr j =>
    cases t with
    | inr i => by_cases he : j = i <;> simp [dist, he] at cross
    | inl i =>
      have reverse (q : Site n m) (h : siteDist (.right j) q + siteDist q (.left i) = 2) :
          siteDist (.left i) q + siteDist q (.right j) = 2 := by
        rw [siteDist_symm (.left i) q, siteDist_symm q (.right j), Nat.add_comm]
        exact h
      exact (core_between_cross i j hu (reverse _ bu)).trans (core_between_cross i j hv (reverse _ bv)).symm

/-- With a pinned optimal potential, a cross-color route cannot use a
positive edge whose endpoints both have ordinary labels. -/
theorem cross_route_edge_equal (f : Fin G.nV → Site n m)
    (pins : ∀ s, f (G.terminal s) = natural s) {c : Fin G.nE → ℕ} {F : Stock G}
    (feas : Feasible G c F) (optimalPrice : value F = dualCost G c (lengthOf f))
    {p : Route G} {a : ℝ} (mem : (p,a) ∈ F) (pos : 0 < a) (cross : dist p.src p.dst = 1)
    {e : Fin G.nE} (used : p.uses e) (coreL : CoreSite (f (G.edge e).1))
    (coreR : CoreSite (f (G.edge e).2)) : f (G.edge e).1 = f (G.edge e).2 := by
  obtain ⟨before,after,u,v,shape,first,edge,last⟩ := factor_used_edge p.steps p.walksTo
    (e := e) (by simpa [Route.uses, List.contains_iff_mem] using used)
  have piece : G.WalksTo u [(e,v)] v := ⟨edge,rfl⟩
  have interval := (geodesic_piece_of_positive_route f pins feas optimalPrice mem pos
    before [(e,v)] after (by simpa using shape) first piece last).2
  rcases edge with h | h
  · simp only [h, Prod.fst, Prod.snd] at coreL coreR ⊢
    exact cross_core_unique _ _ cross coreL coreR interval
  · simp only [h, Prod.fst, Prod.snd] at coreL coreR ⊢
    exact (cross_core_unique _ _ cross coreR coreL interval).symm

variable {ι : Type}

/-- Select exactly ordinary physical edges whose endpoint labels differ in
at least one map. The index can enumerate all optimal potentials. -/
def IsSleeve (ordinary : Fin G.nE → Prop) (maps : ι → Fin G.nV → Site n m)
    (e : Fin G.nE) : Prop :=
  ordinary e ∧ ∃ i, maps i (G.edge e).1 ≠ maps i (G.edge e).2

noncomputable def cutAtSleeves (ordinary : Fin G.nE → Prop)
    (maps : ι → Fin G.nV → Site n m) (p : Route G) :
    CutWalk G (IsSleeve ordinary maps) (G.terminal p.src) p.steps (G.terminal p.dst) := by
  classical
  exact cutWalk _ _ p.walksTo

theorem constant_on_uncut_ordinary (ordinary : Fin G.nE → Prop)
    (maps : ι → Fin G.nV → Site n m) (xs : PhysicalSteps G) {u v}
    (walk : G.WalksTo u xs v) (inside : ∀ z ∈ xs, ordinary z.1)
    (clear : ∀ z ∈ xs, ¬ IsSleeve ordinary maps z.1) (i : ι) : maps i u = maps i v := by
  induction xs generalizing u with
  | nil => exact congrArg (maps i) walk
  | cons z xs ih =>
    obtain ⟨e,w⟩ := z
    obtain ⟨joins,tail⟩ := walk
    have he : maps i (G.edge e).1 = maps i (G.edge e).2 := by
      by_contra ne
      exact clear (e,w) (by simp) ⟨inside (e,w) (by simp),i,ne⟩
    have rest := ih tail (fun z h => inside z (List.mem_cons_of_mem _ h))
      (fun z h => clear z (List.mem_cons_of_mem _ h))
    apply Eq.trans _ rest
    rcases joins with h | h
    · simpa [h] using he
    · simpa [h] using he.symm

/-- A marked sleeve is full in the actual stock, and each positive route
using it joins two distinct roots of the same color (terminal distance two). -/
theorem sleeve_full_same_color (ordinary : Fin G.nE → Prop)
    (maps : ι → Fin G.nV → Site n m) (pins : ∀ i s, maps i (G.terminal s) = natural s)
    {c : Fin G.nE → ℕ} {F : Stock G} (feas : Feasible G c F)
    (optimalPrice : ∀ i, value F = dualCost G c (lengthOf (maps i)))
    (core : ∀ i e, ordinary e → CoreSite (maps i (G.edge e).1) ∧ CoreSite (maps i (G.edge e).2))
    {e : Fin G.nE} (marked : IsSleeve ordinary maps e) :
    load F e = (c e : ℝ) ∧ ∀ (p : Route G) (a : ℝ), (p,a) ∈ F → 0 < a → p.uses e →
      dist p.src p.dst = 2 := by
  obtain ⟨ord,i,ne⟩ := marked
  have sep : 0 < siteDist (maps i (G.edge e).1) (maps i (G.edge e).2) :=
    Nat.pos_of_ne_zero (fun h => ne ((siteDist_eq_zero _ _).mp h))
  have pos : 0 < lengthOf (maps i) e := by unfold lengthOf; positivity
  refine ⟨full_of_positive_price (pinned_admissible _ (pins i)) feas (optimalPrice i) pos, ?_⟩
  intro p a mem ha used
  have nc : dist p.src p.dst ≠ 1 := fun h =>
    ne (cross_route_edge_equal _ (pins i) feas (optimalPrice i) mem ha h used
      (core i e ord).1 (core i e ord).2)
  have nd := p.distinct
  generalize p.src = s at nc nd ⊢
  generalize p.dst = t at nc nd ⊢
  cases s <;> cases t <;> simp_all [dist]

/-- Unindexed pieces can be pooled across routes. A piece stores its physical
endpoints, oriented walk, and whether it is an uncut run or one priced edge. -/
inductive Fragment (G : Network n m) (marked : Fin G.nE → Prop) where
  | run (u v : Fin G.nV) (xs : PhysicalSteps G) (walk : G.WalksTo u xs v)
      (clear : ∀ z ∈ xs, ¬ marked z.1)
  | sleeve (u v : Fin G.nV) (e : Fin G.nE) (priced : marked e) (joins : G.Joins e u v)

variable {marked : Fin G.nE → Prop}

def Fragment.steps : Fragment G marked → PhysicalSteps G
  | .run _ _ xs _ _ => xs
  | .sleeve _ v e _ _ => [(e,v)]

def CutWalk.fragments {u v xs} (pieces : CutWalk G marked u xs v) : List (Fragment G marked) :=
  match pieces with
    | .last run walk clear => [.run _ _ run walk clear]
    | .sleeve run walk clear e priced joins rest =>
      .run _ _ run walk clear :: .sleeve _ _ e priced joins :: rest.fragments

theorem CutWalk.reassemble {u v xs} (pieces : CutWalk G marked u xs v) :
    (pieces.fragments.flatMap Fragment.steps) = xs := by
  induction pieces with
  | last => simp [CutWalk.fragments, Fragment.steps]
  | sleeve _ _ _ _ _ _ _ ih => simp [CutWalk.fragments, Fragment.steps, ih]

/-- Each local piece remembers the endpoint colors and mass of its original
route, so per-color loads can be recovered even after collecting the pieces. -/
structure WeightedFragment (G : Network n m) (marked : Fin G.nE → Prop) where
  path : Route G
  weight : ℝ
  piece : Fragment G marked

noncomputable def cutStock (marked : Fin G.nE → Prop) (F : Stock G) :
    List (WeightedFragment G marked) := by
  classical
  exact F.flatMap fun (p,a) =>
    (cutWalk marked p.steps p.walksTo).fragments.map fun q => ⟨p,a,q⟩

noncomputable def fragmentLoad (H : List (WeightedFragment G marked)) (e : Fin G.nE) : ℝ :=
  (H.map fun h => ((h.piece.steps.map Prod.fst).count e : ℝ) * h.weight).sum

private theorem load_tagged_fragments (qs : List (Fragment G marked)) (p : Route G) (a : ℝ)
    (e : Fin G.nE) :
    fragmentLoad (qs.map fun q => ⟨p,a,q⟩) e =
      (((qs.flatMap Fragment.steps).map Prod.fst).count e : ℝ) * a := by
  induction qs with
  | nil => simp [fragmentLoad]
  | cons q qs ih =>
    simpa [fragmentLoad, List.count_append, add_mul] using
      congrArg ((((q.steps.map Prod.fst).count e : ℝ) * a) + ·) ih

/-- Exact load conservation on each physical edge, including on a sleeve.
Applying it to a sublist of paths of a fixed color gives the same conservation
statement for that color. -/
theorem cutStock_load (marked : Fin G.nE → Prop) (F : Stock G) (e : Fin G.nE) :
    fragmentLoad (cutStock marked F) e = load F e := by
  classical
  induction F with
  | nil => simp [cutStock, fragmentLoad, load]
  | cons pa F ih =>
    obtain ⟨p,a⟩ := pa
    let pieces := cutWalk marked p.steps p.walksTo
    have one := load_tagged_fragments pieces.fragments p a e
    rw [pieces.reassemble, List.count_eq_of_nodup (edges_nodup p.steps p.walksTo p.simple)] at one
    have add (A B : List (WeightedFragment G marked)) :
        fragmentLoad (A ++ B) e = fragmentLoad A e + fragmentLoad B e := by simp [fragmentLoad]
    change fragmentLoad (pieces.fragments.map (fun q => ⟨p,a,q⟩) ++ cutStock marked F) e =
      (if p.uses e then a else 0) + load F e
    rw [add, one, ih]
    by_cases used : e ∈ p.steps.map Prod.fst <;> simp [Route.uses, List.contains_iff_mem, used]

theorem fragment_mem_cutStock {F : Stock G} {h : WeightedFragment G marked}
    (mem : h ∈ cutStock marked F) :
    (h.path,h.weight) ∈ F ∧ ∀ z ∈ h.piece.steps, z ∈ h.path.steps := by
  classical
  unfold cutStock at mem
  obtain ⟨⟨p,a⟩,pa,hm⟩ := List.mem_flatMap.mp mem
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
  refine ⟨pa,?_⟩
  intro z hz
  change z ∈ p.steps
  rw [← (cutWalk marked p.steps p.walksTo).reassemble]
  exact List.mem_flatMap.mpr ⟨q,hq,hz⟩

/-- Use all minimizing potentials on this supply to locate the ordinary
sleeves. Every positive route of any optimum that touches a sleeve has
same-color terminal endpoints. -/
theorem minimizing_sleeve_full_same_color (c : Fin G.nE → ℕ) (dual : PinnedDuality G)
    (ordinary : Fin G.nE → Prop)
    (core : ∀ f ∈ minimizers G c, ∀ e, ordinary e →
      CoreSite (f.val (G.edge e).1) ∧ CoreSite (f.val (G.edge e).2))
    {F : Stock G} (opt : Optimal G c F) {e : Fin G.nE} (ord : ordinary e)
    (hp : 0 < cutLength c e) :
    load F e = (c e : ℝ) ∧ ∀ (p : Route G) (a : ℝ), (p,a) ∈ F → 0 < a → p.uses e →
      dist p.src p.dst = 2 := by
  classical
  let maps : (↑(minimizers G c)) → Fin G.nV → Site n m := fun i => i.val.val
  have marked : IsSleeve ordinary maps e := by
    refine ⟨ord,?_⟩
    by_contra h
    apply hp.ne'
    apply (cutLength_zero_iff c e).2
    intro f hf
    by_contra ne
    exact h ⟨⟨f,hf⟩,ne⟩
  exact sleeve_full_same_color ordinary maps (fun i => i.val.property) opt.1
    (fun i => tight_at_minimizer c dual opt i.property)
    (fun i => core i.val i.property) marked

/-- A physical edge whose two endpoints are both nonterminal. -/
def IsOrdinaryEdge (G : Network n m) (e : Fin G.nE) : Prop :=
  (∀ s, (G.edge e).1 ≠ G.terminal s) ∧ (∀ s, (G.edge e).2 ≠ G.terminal s)

/-- Cut a real optimum into a pooled, weighted local family on the supplied
network. Each physical edge obeys its capacity, each positive-capacity
zero-price edge is slack, and every ordinary sleeve is full with exclusively
same-color positive traffic. -/
theorem exists_optimal_cut_stock (c : Fin G.nE → ℕ) (dual : PinnedDuality G)
    (core : ∀ f ∈ minimizers G c, ∀ v, (∀ s, v ≠ G.terminal s) → CoreSite (f.val v)) :
    ∃ F : Stock G, Optimal G c F ∧
      let H := cutStock (fun e => IsOrdinaryEdge G e ∧ 0 < cutLength c e) F
      (∀ h ∈ H, 0 ≤ h.weight) ∧ (∀ e, fragmentLoad H e ≤ (c e : ℝ)) ∧
      (∀ e, 0 < c e → cutLength c e = 0 → fragmentLoad H e < (c e : ℝ)) ∧
      ∀ e, IsOrdinaryEdge G e → 0 < cutLength c e → fragmentLoad H e = (c e : ℝ) ∧
        ∀ h ∈ H, 0 < h.weight → e ∈ h.piece.steps.map Prod.fst →
          dist h.path.src h.path.dst = 2 := by
  obtain ⟨_,_,F,opt,_,slack⟩ := all_minimizers_price c dual
  refine ⟨F,opt,?_⟩
  dsimp only
  simp only [cutStock_load]
  refine ⟨fun h hh => opt.1.1 _ (fragment_mem_cutStock hh).1, opt.1.2, slack, ?_⟩
  intro e ord hp
  obtain ⟨full,same⟩ := minimizing_sleeve_full_same_color c dual (IsOrdinaryEdge G)
    (fun f hf _ ho => ⟨core f hf _ ho.1, core f hf _ ho.2⟩) opt ord hp
  refine ⟨full,?_⟩
  intro h hh pos he
  obtain ⟨pa,steps⟩ := fragment_mem_cutStock hh
  apply same _ _ pa pos
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
  simpa only [Route.uses, List.contains_iff_mem] using List.mem_map_of_mem (f := Prod.fst) (steps z hz)

end Multiflow.DoubleClique.Island

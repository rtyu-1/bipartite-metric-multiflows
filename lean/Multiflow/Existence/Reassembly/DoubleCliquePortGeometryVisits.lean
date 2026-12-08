import Multiflow.Existence.Reassembly.DoubleCliquePortGeometryMidpoint
import Multiflow.Algorithm.PathRecovery.DoubleCliqueLocalRestriction

/-! Recover canonical boundary-port data from the actual visits of positive
original routes into an ordinary zero component. -/
namespace Multiflow.DoubleClique.Island.PortGeometry

open CutParity.Restriction
variable {n m : ℕ} {G : Network n m}

private theorem append_walk {u v w : Fin G.nV} {xs ys : PhysicalSteps G}
    (h : G.WalksTo u xs v) (j : G.WalksTo v ys w) : G.WalksTo u (xs ++ ys) w := by
  induction xs generalizing u with
  | nil => exact h ▸ j
  | cons z zs ih => exact ⟨h.1,ih h.2⟩

/-- A physical boundary edge to another ordinary vertex is positive by
maximality; a boundary edge to a true terminal separates a core site from
its pinned corner. -/
theorem boundary_positive (c : Fin G.nE → ℕ) (dual : PinnedDuality G)
    {base u v} {e : Fin G.nE} (adj : G.Joins e u v)
    (hu : u ∈ CutParity.zeroComponent G c base) (hv : v ∉ CutParity.zeroComponent G c base)
    (core : ∀ f ∈ minimizers G c, CoreSite (f.val u)) : 0 < cutLength c e := by
  classical
  by_cases ordinary : CutParity.Ordinary G v
  · exact CutParity.positive_of_ordinary_crossing G c e adj hu hv ordinary
  unfold CutParity.Ordinary at ordinary
  push_neg at ordinary
  obtain ⟨t,rfl⟩ := ordinary
  have norm := (all_minimizers_price c dual).1
  unfold cutScale at norm
  obtain ⟨f,hf⟩ := Finset.card_pos.mp (show 0 < (minimizers G c).card by omega)
  apply Nat.pos_of_ne_zero
  intro zero
  have eq := (cutLength_zero_iff c e).mp zero f hf
  have pin := f.property t
  have loc := core f hf
  have id : f.val u = natural t := by
    rcases adj with edge | edge <;> simp only [edge] at eq
    · exact eq.trans pin
    · exact eq.symm.trans pin
  rw [id] at loc
  cases t <;> cases loc

/-- Read the two oriented height crossings directly from the parser's
subwalk occurrence in a positive original route. -/
theorem visit_crossings (c : Fin G.nE → ℕ) (dual : PinnedDuality G)
    {F : Stock G} (opt : Optimal G c F) {r : Route G} {w : ℝ} (mem : (r,w) ∈ F) (pos : 0 < w)
    (same : dist r.src r.dst = 2) (U : Finset (Fin G.nV)) (ordinary : ∀ t, G.terminal t ∉ U)
    (v : Visit G U) (hv : v ∈ routesVisits U ordinary r)
    (pin : 0 < cutLength c v.enter) (pout : 0 < cutLength c v.leave) :
    Crossing c (terminalBlue r.src) v.enter v.a.val v.src r.dst r.src ∧
      Crossing c (terminalBlue r.src) v.leave v.b.val v.dst r.src r.dst := by
  obtain ⟨pre,post,full,first,last⟩ := visits_occur U ordinary r v hv
  have mid : G.WalksTo v.a.val (v.mid ++ (v.leave,v.dst)::post) (G.terminal r.dst) :=
    append_walk v.walk ⟨v.left,last⟩
  have start : G.WalksTo (G.terminal r.src) (pre ++ (v.enter,v.a.val)::v.mid) v.b.val :=
    append_walk first ⟨v.entered,v.walk⟩
  have entering := crossing_of_positive_route c dual opt mem pos same pin pre _ (by
    simpa [Visit.steps,List.append_assoc] using full) first v.entered mid
  have leaving := crossing_of_positive_route c dual opt mem pos same pout _ post (by
    simpa [Visit.steps,List.append_assoc] using full) start v.left last
  exact ⟨entering.reverse,leaving⟩

/-- Every actual same-color visit to a zero component of the ordinary core
enters and leaves in opposite rooted roles or with two distinct neutral
labels, including visits bounded by true-terminal arms. -/
theorem roles_of_parsed_visit (c : Fin G.nE → ℕ) (dual : PinnedDuality G)
    {F : Stock G} (opt : Optimal G c F) {r : Route G} {w : ℝ} (mem : (r,w) ∈ F) (pos : 0 < w)
    (same : dist r.src r.dst = 2) (base : Fin G.nV)
    (ordinary : ∀ t, G.terminal t ∉ CutParity.zeroComponent G c base)
    (core : ∀ u ∈ CutParity.zeroComponent G c base, ∀ f ∈ minimizers G c, CoreSite (f.val u))
    (v : Visit G (CutParity.zeroComponent G c base))
    (hv : v ∈ routesVisits _ ordinary r) :
    let b := terminalBlue r.src
    (role c b v.a.val v.src = some (.toward r.src) ∧ role c b v.b.val v.dst = some (.away r.src)) ∨
    (role c b v.a.val v.src = some (.away r.dst) ∧ role c b v.b.val v.dst = some (.toward r.dst)) ∨
    (role c b v.a.val v.src = some (.neutral r.src) ∧ role c b v.b.val v.dst = some (.neutral r.dst)
      ∧ r.src ≠ r.dst) := by
  obtain ⟨h,j⟩ := visit_crossings c dual opt mem pos same _ ordinary v hv
    (boundary_positive c dual v.entered.symm v.a.property v.src_out (core _ v.a.property))
    (boundary_positive c dual v.left v.b.property v.dst_out (core _ v.b.property))
  exact roles_of_island_visit h j v.a.property v.b.property

/-- A positive color load gives an oriented geodesic crossing with root
identities on either requested orientation of the same physical sleeve. -/
theorem sleeve_crossing_of_load (c : Fin G.nE → ℕ) (dual : PinnedDuality G)
    (ordinary : Fin G.nE → Prop) (core : ∀ f ∈ minimizers G c, ∀ e, ordinary e →
      CoreSite (f.val (G.edge e).1) ∧ CoreSite (f.val (G.edge e).2))
    {F : Stock G} (opt : Optimal G c F) {e u v b} (ord : ordinary e) (hp : 0 < cutLength c e)
    (adj : G.Joins e u v) (traffic : 0 < tagColorLoad F e (fun p => terminalBlue p.src) b) :
    ∃ s t, Crossing c b e u v s t := by
  obtain ⟨⟨p,w⟩,mem,pos,used,color⟩ := (tagColorLoad_pos_iff F opt.1.1 _ _ _).mp traffic
  have same := (minimizing_sleeve_full_same_color c dual ordinary core opt ord hp).2 p w mem pos used
  obtain ⟨pre,post,x,y,shape,first,edge,last⟩ :=
    factor_used_edge p.steps p.walksTo (List.contains_iff_mem.mp used)
  have found := crossing_of_positive_route c dual opt mem pos same hp pre post shape first edge last
  change terminalBlue p.src = b at color
  rw [color] at found
  rcases adj with a|a <;> rcases edge with d|d <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj (a.symm.trans d)
  · exact ⟨_,_,found⟩
  · exact ⟨_,_,found.reverse⟩
  · exact ⟨_,_,found.reverse⟩
  · exact ⟨_,_,found⟩

end Multiflow.DoubleClique.Island.PortGeometry

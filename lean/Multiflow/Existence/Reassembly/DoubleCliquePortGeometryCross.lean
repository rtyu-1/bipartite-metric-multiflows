import Multiflow.Existence.Reassembly.DoubleCliquePortGeometryVisits

/-! Mixed-color visits use two actual owner arms of a single pure midpoint
component in a normalized core. -/
namespace Multiflow.DoubleClique.Island.PortGeometry

open CutParity.Restriction
variable {n m : ℕ} {G : Network n m}

private theorem walk_cat {u v w : Fin G.nV} {xs ys : PhysicalSteps G}
    (h : G.WalksTo u xs v) (j : G.WalksTo v ys w) : G.WalksTo u (xs ++ ys) w := by
  induction xs generalizing u with
  | nil => exact h ▸ j
  | cons z zs ih => exact ⟨h.1,ih h.2⟩

theorem interval_at_enter (c : Fin G.nE → ℕ) (dual : PinnedDuality G)
    {F : Stock G} (opt : Optimal G c F) {r : Route G} {w : ℝ} (mem : (r,w) ∈ F) (pos : 0 < w)
    (U : Finset (Fin G.nV)) (ordinary : ∀ t, G.terminal t ∉ U)
    (v : Visit G U) (hv : v ∈ routesVisits U ordinary r) :
    rootHeight c r.src v.a.val + rootHeight c r.dst v.a.val = cutScale G c * dist r.src r.dst := by
  obtain ⟨pre,post,full,first,last⟩ := visits_occur U ordinary r v hv
  have left : G.WalksTo (G.terminal r.src) (pre ++ [(v.enter,v.a.val)]) v.a.val :=
    walk_cat first ⟨v.entered,rfl⟩
  have right : G.WalksTo v.a.val (v.mid ++ (v.leave,v.dst)::post) (G.terminal r.dst) :=
    walk_cat v.walk ⟨v.left,last⟩
  have tight := seam_price_of_positive c dual opt mem pos _ [] _ (by
    simpa [Visit.steps,List.append_assoc] using full) left rfl right
  simpa [cutWalkLength] using tight

/-- The parsed cross-color visit pins the whole island, even if its two
gates are at different vertices of the zero component. -/
theorem pure_of_parsed_cross (c : Fin G.nE → ℕ) (dual : PinnedDuality G)
    {F : Stock G} (opt : Optimal G c F) {r : Route G} {w : ℝ} (mem : (r,w) ∈ F) (pos : 0 < w)
    {a : Fin n} {d : Fin m}
    (pair : (r.src = .inl a ∧ r.dst = .inr d) ∨ (r.src = .inr d ∧ r.dst = .inl a))
    (base : Fin G.nV) (ordinary : ∀ t, G.terminal t ∉ CutParity.zeroComponent G c base)
    (v : Visit G (CutParity.zeroComponent G c base)) (hv : v ∈ routesVisits _ ordinary r)
    (core : ∀ f ∈ minimizers G c, CoreSite (f.val v.a.val)) :
    ∀ f ∈ minimizers G c, f.val base = .midpoint a d := by
  have tight := interval_at_enter c dual opt mem pos _ ordinary v hv
  have sum : rootHeight c (.inl a) v.a.val + rootHeight c (.inr d) v.a.val = cutScale G c := by
    rcases pair with ⟨s,t⟩ | ⟨s,t⟩ <;> simpa [s,t,dist,Nat.add_comm] using tight
  intro f hf
  exact (CutParity.zeroComponent_constant G c v.a.property f hf).trans (cross_visit_pure c sum core f hf)

private theorem true_root_of_lt {c : Fin G.nE → ℕ} (s t : Terminal n m)
    (lt : rootHeight c s (G.terminal t) < cutScale G c) : s = t := by
  rw [rootHeight_terminal] at lt
  cases s <;> cases t <;> simp [dist] at * <;> split_ifs at lt <;> simp_all <;> omega

/-- A mixed-color original path never uses a sleeve. In any of its parsed
visits both exterior endpoints are its true terminals, in order. -/
theorem arms_of_parsed_cross (c : Fin G.nE → ℕ) (dual : PinnedDuality G)
    {F : Stock G} (opt : Optimal G c F) {r : Route G} {w : ℝ} (mem : (r,w) ∈ F) (pos : 0 < w)
    (cross : dist r.src r.dst = 1) (base : Fin G.nV)
    (ordinary : ∀ t, G.terminal t ∉ CutParity.zeroComponent G c base)
    (core : ∀ x, CutParity.Ordinary G x → ∀ f ∈ minimizers G c, CoreSite (f.val x))
    (v : Visit G (CutParity.zeroComponent G c base)) (hv : v ∈ routesVisits _ ordinary r) :
    v.src = G.terminal r.src ∧ v.dst = G.terminal r.dst := by
  classical
  have oa := CutParity.zeroComponent_ordinary G c v.a.property
  have ob := CutParity.zeroComponent_ordinary G c v.b.property
  have pin := boundary_positive c dual v.entered.symm v.a.property v.src_out (core _ oa)
  have pout := boundary_positive c dual v.left v.b.property v.dst_out (core _ ob)
  obtain ⟨pre,post,full,first,last⟩ := visits_occur _ ordinary r v hv
  have tight := seam_price_of_positive c dual opt mem pos pre v.steps post full first v.walks last
  rw [cross,Nat.mul_one] at tight
  have large : cutLength c v.enter ≤ cutWalkLength c v.steps := by simp [Visit.steps,cutWalkLength]
  let interiorEdge := fun e : Fin G.nE =>
    CutParity.Ordinary G (G.edge e).1 ∧ CutParity.Ordinary G (G.edge e).2
  have exclude {e x y} (adj : G.Joins e x y) (hp : 0 < cutLength c e) (used : r.uses e = true)
      (ox : CutParity.Ordinary G x) (oy : CutParity.Ordinary G y) : False := by
    have oe : interiorEdge e := by
      rcases adj with edge | edge <;> simp [interiorEdge,edge,ox,oy]
    have same := (minimizing_sleeve_full_same_color c dual interiorEdge
      (fun f hf j o => ⟨core _ o.1 f hf,core _ o.2 f hf⟩) opt oe hp).2 r w mem pos used
    omega
  have ports {e : Fin G.nE} (h : e ∈ v.steps.map Prod.fst) : r.uses e = true := by
    apply List.contains_iff_mem.mpr
    simp only [full,List.map_append,List.mem_append]
    tauto
  have es := ports (e := v.enter) (by simp [Visit.steps])
  have ex := ports (e := v.leave) (by simp [Visit.steps])
  have ns : ¬CutParity.Ordinary G v.src := fun os => exclude v.entered pin es os oa
  have nt : ¬CutParity.Ordinary G v.dst := fun ot => exclude v.left pout ex ob ot
  unfold CutParity.Ordinary at ns nt
  push_neg at ns nt
  obtain ⟨s,hs⟩ := ns
  obtain ⟨t,ht⟩ := nt
  rw [hs,ht] at tight
  have sEq := true_root_of_lt r.src s (c := c) (by omega)
  have tEq := true_root_of_lt r.dst t (c := c) (by omega)
  exact ⟨sEq ▸ hs,tEq ▸ ht⟩

end Multiflow.DoubleClique.Island.PortGeometry

import Multiflow.Existence.Reassembly.DoubleCliquePortGeometryLabels

/-! Every parsed positive visit pays the exact boundary fees of its
physical local labels, in doubled natural-number distance units. -/
namespace Multiflow.DoubleClique.Island.PortGeometry

open CutParity.Restriction
variable {n m : ℕ} {G : Network n m}

def Pays {p q : ℕ} (site : Site p q) (s t : Terminal p q) : Prop :=
  siteDist (natural s) site + siteDist (natural t) site ≤ 2 * dist s t

theorem pair_cases (r : Route G) : dist r.src r.dst = 2 ∨ ∃ a d,
    (r.src = .inl a ∧ r.dst = .inr d) ∨ (r.src = .inr d ∧ r.dst = .inl a) := by
  have ne := r.distinct
  generalize hs : r.src = s at ne ⊢
  generalize ht : r.dst = t at ne ⊢
  cases s <;> cases t <;> simp_all [dist]

private theorem center_label_at (c : Fin G.nE → ℕ) (U : Finset (Fin G.nV)) (fallback : Terminal n m)
    {e u v s} (adj : G.Joins e u v) (hu : u ∈ U) (hv : v ∉ U) (b copy : Bool)
    (color : actualColor G v copy = b) (neutral : role c b u v = some (.neutral s)) :
    centerLabel c U fallback e copy = s := by
  simp [centerLabel,gates_of_crossing U adj hu hv,color,neutral,roleRoot]

open scoped Classical in
theorem pooled_label_at (c : Fin G.nE → ℕ) (U : Finset (Fin G.nV)) (a : Fin n) (d : Fin m)
    {e u v} (adj : G.Joins e u v) (hu : u ∈ U) (hv : v ∉ U) (b copy : Bool)
    (color : actualColor G v copy = b) :
    pooledLabel c U a d e copy = bankTerminal b (decide (towardOwner c (owner b a d) u v)) := by
  unfold pooledLabel
  rw [gates_of_crossing U adj hu hv]
  dsimp only
  rw [color]

private theorem center_cost (s : Terminal n m) : siteDist (natural s) .center = 2 := by cases s <;> rfl

private theorem center_not_cross (c : Fin G.nE → ℕ) (dual : PinnedDuality G)
    {base : Fin G.nV} (center : ∀ f ∈ minimizers G c, f.val base = .center) {a d}
    (pure : ∀ f ∈ minimizers G c, f.val base = .midpoint a d) : False := by
  have norm := (all_minimizers_price c dual).1
  unfold cutScale at norm
  obtain ⟨f,hf⟩ := Finset.card_pos.mp (show 0 < (minimizers G c).card by omega)
  have bad := (center f hf).symm.trans (pure f hf)
  contradiction

theorem center_visit_pays (c : Fin G.nE → ℕ) (dual : PinnedDuality G) (base : Fin G.nV)
    (ordinary : ∀ t, G.terminal t ∉ CutParity.zeroComponent G c base)
    (core : ∀ x, CutParity.Ordinary G x → ∀ f ∈ minimizers G c, CoreSite (f.val x))
    (center : ∀ f ∈ minimizers G c, f.val base = .center) (fallback : Terminal n m)
    {F : Stock G} (opt : Optimal G c F) {r : Route G} {w : ℝ} (mem : (r,w) ∈ F) (pos : 0 < w)
    (v : Visit G (CutParity.zeroComponent G c base)) (hv : v ∈ routesVisits _ ordinary r) (copy : Bool) :
    let idx := assignment (pricedSleeve c) (fun p => !terminalBlue p.src) copy r
    let label := centerLabel c (CutParity.zeroComponent G c base) fallback
    Pays .center (label v.enter (idx v.enter)) (label v.leave (idx v.leave)) := by
  rcases pair_cases r with same | ⟨a,d,pair⟩
  · obtain ⟨p,q⟩ := visit_colors c dual base ordinary core r same v hv copy
    have ca := core _ (CutParity.zeroComponent_ordinary G c v.a.property)
    have cb := core _ (CutParity.zeroComponent_ordinary G c v.b.property)
    obtain ⟨l,h⟩ := visit_crossings c dual opt mem pos same _ ordinary v hv
      (boundary_positive c dual v.entered.symm v.a.property v.src_out ca)
      (boundary_positive c dual v.left v.b.property v.dst_out cb)
    have ht (x : ↥(CutParity.zeroComponent G c base)) (s : Terminal n m) :
        rootHeight c s x.val = cutScale G c := (height_on_island c x.property s).trans (height_all_center c center s)
    have lp := center_label_at c _ fallback v.entered.symm v.a.property v.src_out _ _ p
      (show role c _ v.a.val v.src = some (.neutral r.src) by simp [l.outward_role,ht])
    have rp := center_label_at c _ fallback v.left v.b.property v.dst_out _ _ q
      (show role c _ v.b.val v.dst = some (.neutral r.dst) by simp [h.outward_role,ht])
    dsimp only
    rw [lp,rp]
    simp [Pays,center_cost,same]
  · exact (center_not_cross c dual center (pure_of_parsed_cross c dual opt mem pos pair base ordinary v hv
      (core _ (CutParity.zeroComponent_ordinary G c v.a.property)))).elim

private theorem opposite_pay (site : Site 2 2) (allowed : site = .center ∨ site = .midpoint 0 0)
    (b x y : Bool) (diff : x ≠ y) : Pays site (bankTerminal b x) (bankTerminal b y) := by
  rcases allowed with rfl|rfl <;> cases b <;> cases x <;> cases y <;> first | contradiction | unfold Pays; decide

private theorem cross_pay {s t : Terminal n m} {a : Fin n} {d : Fin m}
    (pair : (s = .inl a ∧ t = .inr d) ∨ (s = .inr d ∧ t = .inl a)) :
    Pays (.midpoint 0 0) (bankTerminal (terminalBlue s) true) (bankTerminal (terminalBlue t) true) := by
  rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp only [terminalBlue,Pays] <;> decide

theorem pooled_visit_pays (c : Fin G.nE → ℕ) (dual : PinnedDuality G) (base : Fin G.nV)
    (ordinary : ∀ t, G.terminal t ∉ CutParity.zeroComponent G c base)
    (core : ∀ x, CutParity.Ordinary G x → ∀ f ∈ minimizers G c, CoreSite (f.val x))
    (f : Pinned G) (hf : f ∈ minimizers G c) {a d} (mid : f.val base = .midpoint a d)
    {F : Stock G} (opt : Optimal G c F) {r : Route G} {w : ℝ} (mem : (r,w) ∈ F) (pos : 0 < w)
    (v : Visit G (CutParity.zeroComponent G c base)) (hv : v ∈ routesVisits _ ordinary r) (copy : Bool) :
    let idx := assignment (pricedSleeve c) (fun p => !terminalBlue p.src) copy r
    let label := pooledLabel c (CutParity.zeroComponent G c base) a d
    Pays (pooledSite c base a d) (label v.enter (idx v.enter)) (label v.leave (idx v.leave)) := by
  classical
  let idx := assignment (pricedSleeve c) (fun p => !terminalBlue p.src) copy r
  dsimp only
  have ca := core _ (CutParity.zeroComponent_ordinary G c v.a.property)
  have cb := core _ (CutParity.zeroComponent_ordinary G c v.b.property)
  rcases pair_cases r with same | ⟨i,j,pair⟩
  · obtain ⟨p,q⟩ := visit_colors c dual base ordinary core r same v hv copy
    obtain ⟨l,h⟩ := visit_crossings c dual opt mem pos same _ ordinary v hv
      (boundary_positive c dual v.entered.symm v.a.property v.src_out ca)
      (boundary_positive c dual v.left v.b.property v.dst_out cb)
    rw [pooled_label_at c _ a d v.entered.symm v.a.property v.src_out _ _ p,
      pooled_label_at c _ a d v.left v.b.property v.dst_out _ _ q]
    have opp := (midpoint_banks_of_visit l h v.a.property f hf mid).2.2
    apply opposite_pay _ (by unfold pooledSite; split <;> simp)
    by_cases hit : towardOwner c (owner (terminalBlue r.src) a d) v.a.val v.src
    · simp [hit,opp.mp hit]
    · have hit' := Classical.byContradiction (fun neg => hit (opp.mpr neg))
      simp [hit,hit']
  · have pure := pure_of_parsed_cross c dual opt mem pos pair base ordinary v hv ca
    obtain ⟨rfl,rfl⟩ := Site.midpoint.inj (mid.symm.trans (pure f hf))
    have cross : dist r.src r.dst = 1 := by rcases pair with ⟨s,t⟩|⟨s,t⟩ <;> simp [s,t,dist]
    obtain ⟨ls,rs⟩ := arms_of_parsed_cross c dual opt mem pos cross base ordinary core v hv
    have get (x : ↥(CutParity.zeroComponent G c base)) (z : Terminal n m)
        (owns : owner (terminalBlue z) a d = z) :
        towardOwner c (owner (terminalBlue z) a d) x.val (G.terminal z) :=
      (pure_terminal_bank c dual (terminalBlue z) a d
        (fun g hg => (CutParity.zeroComponent_constant G c x.property g hg).symm.trans (pure g hg)) z rfl).mpr owns
    have owns : owner (terminalBlue r.src) a d = r.src ∧ owner (terminalBlue r.dst) a d = r.dst := by
      rcases pair with ⟨s,t⟩|⟨s,t⟩ <;> simp [s,t,owner,terminalBlue]
    rw [pooled_label_at c _ a d v.entered.symm v.a.property v.src_out _ (idx v.enter)
      (show actualColor G v.src _ = terminalBlue r.src by rw [ls,actualColor_terminal]),
      pooled_label_at c _ a d v.left v.b.property v.dst_out _ (idx v.leave)
      (show actualColor G v.dst _ = terminalBlue r.dst by rw [rs,actualColor_terminal])]
    have site : pooledSite c base a d = .midpoint 0 0 := if_pos pure
    simpa [ls,rs,get v.a r.src owns.1,get v.b r.dst owns.2,site] using cross_pay pair

end Multiflow.DoubleClique.Island.PortGeometry

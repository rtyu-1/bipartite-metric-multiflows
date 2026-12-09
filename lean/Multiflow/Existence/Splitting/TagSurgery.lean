import Multiflow.Existence.Reassembly.FullEdgeTags

/-! Cut and close a true crossing into two physical paths in the tagged
multigraph. Both new paths use disjoint pieces of the original crossing,
along with their own private tags. -/
namespace Multiflow.FullEdgeTags
open Gamma
variable {G : Instance}

def leftTag (G : Instance) (s : Bool) : Fin (G.nE + 4) :=
  Fin.natAdd G.nE (if s then 2 else 0)
def rightTag (G : Instance) (s : Bool) : Fin (G.nE + 4) :=
  Fin.natAdd G.nE (if s then 3 else 1)

private def oldStep (G : Instance) (p : Fin G.nE × Fin G.nV) :
    Fin (G.nE+4) × Fin G.nV := (p.1.castAdd 4,p.2)

private theorem walkOld (e : Fin G.nE) (B : Bool → Bank)
    {a b : Fin G.nV} (W : List (Fin G.nE × Fin G.nV)) (h : G.WalksTo a W b) :
    (tagged G e B).WalksTo a (W.map (oldStep G)) b := by
  induction W generalizing a with
  | nil => exact h
  | cons w W ih =>
    obtain ⟨edge,tail⟩ := h
    exact ⟨by simpa [oldStep,Instance.Joins,tagged,Fin.addCases_left] using edge, ih tail⟩

private theorem leftJoins (e : Fin G.nE) (B : Bool → Bank) (s : Bool) :
    (tagged G e B).Joins (leftTag G s) (G.edge e).1 (G.terminal s (B s).rightEnd) := by
  left
  cases s <;> simp only [leftTag,rightTag,tagged,Fin.addCases_right] <;> rfl

private theorem rightJoins (e : Fin G.nE) (B : Bool → Bank) (s : Bool) :
    (tagged G e B).Joins (rightTag G s) (G.terminal s (B s).leftEnd) (G.edge e).2 := by
  right
  cases s <;> simp only [leftTag,rightTag,tagged,Fin.addCases_right] <;> rfl

theorem Bank.pair_ends (B : Bank) : bankPair B.leftEnd B.rightEnd = B.pair := by
  obtain ⟨p,f,m⟩ := B
  cases p <;> cases f <;> rfl

/-- The two new pair labels are the old pair and the representative pair
as an unordered list. This also proves the endpoints of both are distinct. -/
theorem cut_labels {s : Bool} {p q : Label} {b : Bank} {i j : Fin 3} (diff : p ≠ q)
    (rep : Crosses s p q b.leftEnd b.rightEnd) (orig : Crosses s p q i j) :
    i ≠ b.rightEnd ∧ b.leftEnd ≠ j ∧
      ([bankPair i b.rightEnd, bankPair b.leftEnd j] : List Pair).Perm [bankPair i j,b.pair] := by
  rcases (crossing_banks p q s _ _ diff rep).1 with hl | hr
  · obtain rfl := hl _ _ orig
    exact ⟨rep.1,orig.1,by rw [b.pair_ends]; exact List.Perm.swap ..⟩
  · obtain rfl := hr _ _ orig
    exact ⟨orig.1,rep.1,by rw [b.pair_ends]⟩

/-- The edge support bounds identify the separate physical private tags.
If the given fragments came from a simple old path, their original edge
supports are disjoint. Erasing potential loops on closing them can only
decrease the claimed loads. -/
theorem cut_crossing (e : Fin G.nE) (B : Bool → Bank) {s : Bool} {i j : Fin 3} {p q : Label}
    (diff : p ≠ q) (rep : Crosses s p q (B s).leftEnd (B s).rightEnd) (orig : Crosses s p q i j)
    (L R : List (Fin G.nE × Fin G.nV))
    (left : G.WalksTo (G.terminal s i) L (G.edge e).1)
    (right : G.WalksTo (G.edge e).2 R (G.terminal s j)) :
    ∃ a b : Route (tagged G e B),
      ([a.commodity,b.commodity] : List Commodity).Perm [⟨s,bankPair i j⟩,⟨s,(B s).pair⟩] ∧
      (∀ f, a.uses f → f = leftTag G s ∨ ∃ old ∈ L.map Prod.fst, old.castAdd 4 = f) ∧
      (∀ f, b.uses f → f = rightTag G s ∨ ∃ old ∈ R.map Prod.fst, old.castAdd 4 = f) := by
  let H := tagged G e B
  obtain ⟨il,rj,pairs⟩ := cut_labels diff rep orig
  let L' := L.map (oldStep G) ++ [(leftTag G s,G.terminal s (B s).rightEnd)]
  let R' := (rightTag G s,(G.edge e).2)::R.map (oldStep G)
  have hl : H.WalksTo (H.terminal s i) L' (H.terminal s (B s).rightEnd) :=
    walk_append _ _ (walkOld e B L left) ⟨leftJoins e B s,rfl⟩
  have hr : H.WalksTo (H.terminal s (B s).leftEnd) R' (H.terminal s j) :=
    ⟨rightJoins e B s,walkOld e B R right⟩
  obtain ⟨a,ha,sa⟩ := routed_walk (G := H) (h := s) il L' hl
  obtain ⟨b,hb,sb⟩ := routed_walk (G := H) (h := s) rj R' hr
  refine ⟨a,b,?_,?_,?_⟩
  · rw [ha,hb]
    exact pairs.map (fun k => (⟨s,k⟩ : Commodity))
  · intro f hf
    have mem := sa _ hf
    simp only [L',List.map_append,List.mem_append,List.map_map,List.map_cons,List.map_nil,
      List.mem_singleton] at mem
    rcases mem with h | h
    · obtain ⟨w,hw,hf⟩ := List.mem_map.mp h
      exact Or.inr ⟨w.1,List.mem_map_of_mem hw,hf⟩
    · exact Or.inl h
  · intro f hf
    have mem := sb _ hf
    simp only [R',List.map_cons,List.mem_cons,List.map_map] at mem
    rcases mem with h | h
    · exact Or.inl h
    · obtain ⟨w,hw,hf⟩ := List.mem_map.mp h
      exact Or.inr ⟨w.1,List.mem_map_of_mem hw,hf⟩


private theorem bank_ori (k : Commodity) :
    bankPair k.pair.left k.pair.right = k.pair ∧
    bankPair k.pair.right k.pair.left = k.pair ∧
    k.pair.left ≠ k.pair.right ∧
    dist (naturalLabel k.side k.pair.left) (naturalLabel k.side k.pair.right) = 4 := by
  obtain ⟨s,p⟩ := k
  cases p <;> cases s <;> decide

private theorem cross_rev {s : Bool} {p q : Label} {i j : Fin 3}
    (h : Crosses s p q i j) : Crosses s q p j i := by
  refine ⟨Ne.symm h.1, ?_⟩
  have eq := h.2
  rw [dist_symm (naturalLabel s j) q, dist_symm q p, dist_symm p (naturalLabel s i)]
  omega

/-- Orient an actual positive crossing according to the distinguished
physical edge rather than the commodity's indexing convention. The two
emitted banks are edge-disjoint and avoid the old crossing edge. -/
theorem orient_crossing (e : Fin G.nE) (r : Route G) (f : Fin G.nV → Label)
    (pin : NaturalPins G f) (geo : routeLength f r = 4) (uses : r.uses e) :
    ∃ i j L R, Crosses r.commodity.side (f (G.edge e).1) (f (G.edge e).2) i j ∧
      bankPair i j = r.commodity.pair ∧
      G.WalksTo (G.terminal r.commodity.side i) L (G.edge e).1 ∧
      G.WalksTo (G.edge e).2 R (G.terminal r.commodity.side j) ∧
      (∀ g ∈ L.map Prod.fst, g ≠ e ∧ r.uses g ∧ g ∉ R.map Prod.fst) ∧
      (∀ g ∈ R.map Prod.fst, g ≠ e ∧ r.uses g) := by
  obtain ⟨u,v,L,R,sp,wl,ed,wr⟩ := split_at_edge _ r.walksTo (List.contains_iff_mem.mp uses)
  have hl := walk_bound f L wl
  have hr := walk_bound f R wr
  change (dist (f (G.terminal r.commodity.side r.commodity.pair.left)) (f u) : ℝ) ≤ _ at hl
  change (dist (f v) (f (G.terminal r.commodity.side r.commodity.pair.right)) : ℝ) ≤ _ at hr
  rw [pin] at hl hr
  rw [routeLength_eq_steps, sp,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at geo
  have mid : edgePrice f e = (dist (f u) (f v) : ℝ) := by
    rcases ed with eq | eq
    · simp [edgePrice, eq]
    · simp only [edgePrice, eq]; rw [dist_symm]
  rw [mid] at geo
  let k := r.commodity
  have sumle : (dist (naturalLabel k.side k.pair.left) (f u) : ℝ) + dist (f u) (f v) +
      dist (f v) (naturalLabel k.side k.pair.right) ≤ 4 := by linarith only [hl,hr,geo]
  have nle : dist (naturalLabel k.side k.pair.left) (f u) + dist (f u) (f v) +
      dist (f v) (naturalLabel k.side k.pair.right) ≤ 4 := by exact_mod_cast sumle
  obtain ⟨lp,rp,ne,eq⟩ := bank_ori k
  have c : Crosses k.side (f u) (f v) k.pair.left k.pair.right := by
    refine ⟨ne, nle.antisymm ?_⟩
    have h₁ := dist_triangle (naturalLabel k.side k.pair.left) (f v) (naturalLabel k.side k.pair.right)
    have h₂ := dist_triangle (naturalLabel k.side k.pair.left) (f u) (f v)
    omega
  have ns := edges_nodup _ r.walksTo r.simple
  rw [sp,List.map_append,List.map_cons] at ns
  have sep := (List.nodup_append.mp ns).2.2
  have nR := (List.nodup_cons.mp (List.nodup_append.mp ns).2.1).1
  have lhs (g) (hg : g ∈ L.map Prod.fst) : g ≠ e ∧ r.uses g ∧ g ∉ R.map Prod.fst := by
    have dis := sep hg
    refine ⟨fun eq => dis (eq ▸ List.mem_cons_self),?_,fun h => dis (List.mem_cons_of_mem _ h)⟩
    apply List.contains_iff_mem.mpr
    rw [sp,List.map_append]; exact List.mem_append_left _ hg
  have rhs (g) (hg : g ∈ R.map Prod.fst) : g ≠ e ∧ r.uses g := by
    refine ⟨fun eq => nR (eq ▸ hg),?_⟩
    apply List.contains_iff_mem.mpr
    rw [sp,List.map_append]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ hg)
  rcases ed with h | h
  · exact ⟨k.pair.left,k.pair.right,L,R,h ▸ c,lp,h ▸ wl,h ▸ wr,lhs,rhs⟩
  · obtain ⟨R',r',sr⟩ := reverse_walk R wr
    obtain ⟨L',l',sl⟩ := reverse_walk L wl
    refine ⟨k.pair.right,k.pair.left,R',L',h ▸ cross_rev c,rp,h ▸ r',h ▸ l',?_,?_⟩
    · intro g hg
      have hr := sr g hg
      exact ⟨(rhs _ hr).1,(rhs _ hr).2,fun h => (lhs _ (sl _ h)).2.2 hr⟩
    · intro g hg
      exact ⟨(lhs _ (sl _ hg)).1,(lhs _ (sl _ hg)).2.1⟩


private theorem old_ne_tag (g : Fin G.nE) (i : Fin 4) : g.castAdd 4 ≠ i.natAdd G.nE := by
  intro h
  have eq := congrArg Fin.val h
  have lt := g.isLt
  change g.val = G.nE + i.val at eq
  omega

private def retainRoute (e : Fin G.nE) (B : Bool → Bank) (r : Route G) : Route (tagged G e B) where
  commodity := r.commodity
  steps := r.steps.map (oldStep G)
  walksTo := walkOld e B _ r.walksTo
  simple := by simpa [oldStep,List.map_map,Function.comp_def] using r.simple

private theorem old_uses (e : Fin G.nE) (B : Bool → Bank) (r : Route G) (j : Fin G.nE) :
    (retainRoute e B r).uses (j.castAdd 4) = r.uses j := by
  apply Bool.eq_iff_iff.mpr
  simp [retainRoute,Route.uses,oldStep,List.contains_iff_mem,List.mem_map, List.map_map,Function.comp_def,Fin.castAdd_inj]
  constructor
  · rintro ⟨a,ha,eq⟩
    simpa [Fin.castAdd_inj.mp eq] using ha
  · intro hj; exact ⟨j,hj,rfl⟩

private theorem tag_uses (e : Fin G.nE) (B : Bool → Bank) (r : Route G) (i : Fin 4) :
    (retainRoute e B r).uses (i.natAdd G.nE) = false := by
  simp [retainRoute,Route.uses,oldStep,List.contains_iff_mem,List.mem_map,List.map_map,
    Function.comp_def, old_ne_tag]

/-- Copy a single original unit. A crossing becomes two auxiliary paths
with the additional representative quota. Neither of them can use the
zeroed edge, and no other physical edge is charged twice. Each new tag is
charged at most once, in the appropriate color. -/
theorem replace_one (e : Fin G.nE) (B : Bool → Bank) (r : Route G) (f : Fin G.nV → Label)
    (pin : NaturalPins G f) (diff : f (G.edge e).1 ≠ f (G.edge e).2)
    (geo : routeLength f r = 4)
    (rep : r.uses e → Crosses r.commodity.side (f (G.edge e).1) (f (G.edge e).2)
      (B r.commodity.side).leftEnd (B r.commodity.side).rightEnd) :
    ∃ F : NatStock (tagged G e B),
      (∀ k, F.amount k = (if r.commodity = k then 1 else 0) +
        (if r.uses e ∧ (⟨r.commodity.side,(B r.commodity.side).pair⟩ : Commodity) = k then 1 else 0)) ∧
      (∀ j : Fin G.nE, F.load (j.castAdd 4) ≤ (if j ≠ e ∧ r.uses j then 1 else 0)) ∧
      (∀ i : Fin 4, F.load (i.natAdd G.nE) ≤
        (if r.uses e ∧ r.commodity.side = decide (2 ≤ i.val) then 1 else 0)) := by
  by_cases cross : r.uses e
  · obtain ⟨i,j,L,R,c,k,wl,wr,ls,rs⟩ := orient_crossing e r f pin geo cross
    obtain ⟨a,b,labels,left,right⟩ := cut_crossing e B diff (rep cross) c L R wl wr
    rw [k] at labels
    change ([a.commodity,b.commodity] : List Commodity).Perm [r.commodity,⟨r.commodity.side,(B r.commodity.side).pair⟩] at labels
    refine ⟨[(a,1),(b,1)],?_,?_,?_⟩
    · intro k
      have cnt := labels.count_eq k
      simp [Stock.amount,NatStock.amount,Stock.weightWhere,cross,List.count_cons] at cnt ⊢
      omega
    · intro g
      have leftOld (h : a.uses (g.castAdd 4)) : g ∈ L.map Prod.fst := by
        rcases left _ h with h | ⟨j,hj,eq⟩
        · exact False.elim (old_ne_tag _ _ h)
        · simpa [Fin.castAdd_inj.mp eq] using hj
      have rightOld (h : b.uses (g.castAdd 4)) : g ∈ R.map Prod.fst := by
        rcases right _ h with h | ⟨j,hj,eq⟩
        · exact False.elim (old_ne_tag _ _ h)
        · simpa [Fin.castAdd_inj.mp eq] using hj
      by_cases ha : a.uses (g.castAdd 4) <;> by_cases hb : b.uses (g.castAdd 4)
      · exact False.elim ((ls g (leftOld ha)).2.2 (rightOld hb))
      · have h := ls g (leftOld ha)
        simp [NatStock.load,Stock.load,Stock.weightWhere,ha,hb,h.1,h.2.1]
      · have h := rs g (rightOld hb)
        simp [NatStock.load,Stock.load,Stock.weightWhere,ha,hb,h.1,h.2]
      · simp [NatStock.load,Stock.load,Stock.weightWhere,ha,hb]
    · intro g
      have Ltag (h : a.uses (g.natAdd G.nE)) :
          g.val = (if r.commodity.side then 2 else 0 : Nat) := by
        rcases left _ h with eq | ⟨j,_,eq⟩
        · have hv := congrArg Fin.val eq
          cases hs : r.commodity.side <;> simpa [hs,leftTag] using hv
        · exact False.elim (old_ne_tag _ _ eq)
      have Rtag (h : b.uses (g.natAdd G.nE)) :
          g.val = (if r.commodity.side then 3 else 1 : Nat) := by
        rcases right _ h with eq | ⟨j,_,eq⟩
        · have hv := congrArg Fin.val eq
          cases hs : r.commodity.side <;> simpa [hs,rightTag] using hv
        · exact False.elim (old_ne_tag _ _ eq)
      by_cases ha : a.uses (g.natAdd G.nE) <;> by_cases hb : b.uses (g.natAdd G.nE)
      · have hl := Ltag ha
        have hr := Rtag hb
        cases hs : r.commodity.side <;> simp [hs] at hl hr <;> omega
      · have hl := Ltag ha
        cases hs : r.commodity.side <;> simp [hs] at hl <;>
          simp [NatStock.load,Stock.load,Stock.weightWhere,ha,hb,cross,hs,hl] at *
        simp_all
      · have hr := Rtag hb
        cases hs : r.commodity.side <;> simp [hs] at hr <;>
          simp [NatStock.load,Stock.load,Stock.weightWhere,ha,hb,cross,hs,hr] at *
      · simp [NatStock.load,Stock.load,Stock.weightWhere,ha,hb]
  · refine ⟨[(retainRoute e B r,1)],?_,?_,?_⟩
    · intro k
      simp [NatStock.amount,Stock.amount,Stock.weightWhere,retainRoute,cross]
    · intro g
      by_cases he : g=e <;>
        simp [NatStock.load,Stock.load,Stock.weightWhere,old_uses,he,cross]
    · intro g
      simp [NatStock.load,Stock.load,Stock.weightWhere,tag_uses]


end Multiflow.FullEdgeTags

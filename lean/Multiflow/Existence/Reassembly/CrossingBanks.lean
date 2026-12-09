import Multiflow.Model.Duality.GammaDuality

/-! # Cartesian banks on a positively priced edge

The crossing table records which terminal labels can be joined across
a cut edge. Independently chosen fragments with compatible labels can
be joined into a simple undirected walk using their edges and the
restored link.
-/
namespace Multiflow.Gamma

def Crosses (h : Bool) (p q : Label) (s t : Fin 3) : Prop :=
  s ≠ t ∧ dist (naturalLabel h s) p + dist p q + dist q (naturalLabel h t) = 4

instance (h p q s t) : Decidable (Crosses h p q s t) := by unfold Crosses; infer_instance

def LeftBank (h : Bool) (p : Label) (t₀ s : Fin 3) : Prop :=
  s ≠ t₀ ∧ dist (naturalLabel h s) p + dist p (naturalLabel h t₀) = 4

def RightBank (h : Bool) (q : Label) (s₀ t : Fin 3) : Prop :=
  t ≠ s₀ ∧ dist (naturalLabel h s₀) q + dist q (naturalLabel h t) = 4

instance (h p t s) : Decidable (LeftBank h p t s) := by unfold LeftBank; infer_instance
instance (h q s t) : Decidable (RightBank h q s t) := by unfold RightBank; infer_instance

/-- For every representative, all crossings of that color are anchored
at one common end, have the same prefix lengths, and allow arbitrary
Cartesian recombination of the two local banks. -/
theorem crossing_banks : ∀ p q : Label, ∀ h : Bool, ∀ s₀ t₀ : Fin 3,
    p ≠ q → Crosses h p q s₀ t₀ →
    ((∀ s t, Crosses h p q s t → s = s₀) ∨ (∀ s t, Crosses h p q s t → t = t₀)) ∧
    (∀ s t, Crosses h p q s t → dist (naturalLabel h s) p = dist (naturalLabel h s₀) p ∧
      dist q (naturalLabel h t) = dist q (naturalLabel h t₀)) ∧
    dist p (naturalLabel h t₀) + dist q (naturalLabel h s₀) = 4 + dist p q ∧
    (∀ s t, LeftBank h p t₀ s → RightBank h q s₀ t → Crosses h p q s t) := by
  set_option maxHeartbeats 0 in
    apply allLabels <;> apply allLabels <;> decide +kernel

/-- The cost of the two same-color replacement tags already exceeds the
entire cost of one tight path, even if the gates have an alternate route. -/
theorem tag_price_exceeds_four {p q : Label} {h} {s₀ t₀ : Fin 3}
    (different : p ≠ q) (rep : Crosses h p q s₀ t₀) :
    4 < dist p (naturalLabel h t₀) + dist q (naturalLabel h s₀) := by
  have hd : dist p q ≠ 0 := fun hz => different ((dist_eq_zero p q).mp hz)
  rw [(crossing_banks p q h s₀ t₀ different rep).2.2.1]
  omega

/-- For an arbitrary amount on each color, the tagged price increases
by four times the restored edge mass. The old edge charge is removed. -/
theorem tag_price_change {p q : Label} (different : p ≠ q) {a b c d : Fin 3}
    (ha : Crosses false p q a b) (hb : Crosses true p q c d) (x y : ℝ) :
    x * (dist p (naturalLabel false b) + dist q (naturalLabel false a) : Nat) +
      y * (dist p (naturalLabel true d) + dist q (naturalLabel true c) : Nat) =
      (x+y) * (dist p q : ℝ) + 4 * (x+y) := by
  rw [(crossing_banks p q false a b different ha).2.2.1,
      (crossing_banks p q true c d different hb).2.2.1, Nat.cast_add]
  push_cast
  ring

theorem split_at_edge {G : Instance} {a b : Fin G.nV} {e : Fin G.nE}
    (steps : List (Fin G.nE × Fin G.nV)) (hw : G.WalksTo a steps b) (used : e ∈ steps.map Prod.fst) :
    ∃ u v L R, steps = L ++ (e,v) :: R ∧ G.WalksTo a L u ∧ G.Joins e u v ∧ G.WalksTo v R b := by
  induction steps generalizing a with
  | nil => simp at used
  | cons step rest ih =>
    rcases step with ⟨g,z⟩
    rcases List.mem_cons.mp used with rfl | he
    · exact ⟨a,z,[],rest,rfl,rfl,hw.1,hw.2⟩
    · obtain ⟨u,v,L,R,eq,hl,edge,hr⟩ := ih hw.2 he
      exact ⟨u,v,(g,z)::L,R,congrArg ((g,z) :: ·) eq,⟨hw.1,hl⟩,edge,hr⟩

/-- A positive physical route using this edge supplies a crossing-table
representative in one of its two orientations. -/
theorem crossing_of_positive_route {G : Instance} {F : RealStock G}
    (hn : ∀ x ∈ F, 0 ≤ x.2) (hq : ∀ k, F.amount k = (G.demand k : ℝ))
    (hc : ∀ e, F.load e ≤ (G.capacity e : ℝ)) {f : Fin G.nV → Label}
    (pin : NaturalPins G f) (tight : mapCost G f = targetCost G)
    {entry : Route G × ℝ} (mem : entry ∈ F) (pos : 0 < entry.2)
    {e : Fin G.nE} (uses : entry.1.uses e = true) :
    let k := entry.1.commodity
    Crosses k.side (f (G.edge e).1) (f (G.edge e).2) k.pair.left k.pair.right ∨
    Crosses k.side (f (G.edge e).2) (f (G.edge e).1) k.pair.left k.pair.right := by
  let k := entry.1.commodity
  let s := naturalLabel k.side k.pair.left
  let t := naturalLabel k.side k.pair.right
  have fstPin : f (G.source k) = s := pin _ _
  have sndPin : f (G.target k) = t := pin _ _
  have ends (j : Commodity) : j.pair.left ≠ j.pair.right ∧
      dist (naturalLabel j.side j.pair.left) (naturalLabel j.side j.pair.right) = 4 := by
    rcases j with ⟨b,j⟩; cases b <;> cases j <;> decide
  obtain ⟨u,v,L,R,sp,wl,edge,wr⟩ := split_at_edge _ entry.1.walksTo (List.contains_iff_mem.mp uses)
  have hl := walk_bound f L wl
  have hr := walk_bound f R wr
  change (dist (f (G.source k)) (f u) : ℝ) ≤ _ at hl
  change (dist (f v) (f (G.target k)) : ℝ) ≤ _ at hr
  rw [fstPin] at hl
  rw [sndPin] at hr
  have length := (tight_stock f pin F hn hq hc tight).2 entry mem pos
  rw [routeLength_eq_steps, sp, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at length
  have mid : edgePrice f e = (dist (f u) (f v) : ℝ) := by
    rcases edge with eq | eq
    · simp [edgePrice, eq]
    · simp only [edgePrice, eq]; rw [dist_symm]
  rw [mid] at length
  have upper : (dist s (f u) : ℝ) + (dist (f u) (f v) : ℝ) + (dist (f v) t : ℝ) ≤ 4 := by
    linarith only [hl,hr,length]
  have up : dist s (f u) + dist (f u) (f v) + dist (f v) t ≤ 4 := by exact_mod_cast upper
  have d : dist s t = 4 := (ends k).2
  have pass : Crosses k.side (f u) (f v) k.pair.left k.pair.right := by
    refine ⟨(ends k).1, up.antisymm ?_⟩
    have ht := dist_triangle s (f v) t
    have hp := dist_triangle s (f u) (f v)
    omega
  rcases edge with eq | eq
  · exact Or.inl (by simpa [eq] using pass)
  · exact Or.inr (by simpa [eq] using pass)

theorem walk_append {G : Instance} {a b c : Fin G.nV}
    (L R : List (Fin G.nE × Fin G.nV)) (hl : G.WalksTo a L b) (hr : G.WalksTo b R c) :
    G.WalksTo a (L ++ R) c := by
  induction L generalizing a with
  | nil => change a = b at hl; simpa [hl] using hr
  | cons e L ih => exact ⟨hl.1, ih hl.2⟩

private theorem suffix_at {G : Instance} {a b z : Fin G.nV}
    (steps : List (Fin G.nE × Fin G.nV)) (hw : G.WalksTo a steps b)
    (nd : (a :: steps.map Prod.snd).Nodup) (hz : z ∈ a :: steps.map Prod.snd) :
    ∃ t, G.WalksTo z t b ∧ (z :: t.map Prod.snd).Nodup ∧ t.Sublist steps := by
  induction steps generalizing a with
  | nil =>
    obtain rfl : z = a := by simpa using hz
    exact ⟨[], hw, nd, .slnil⟩
  | cons step rest ih =>
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨_,hw,nd,List.Sublist.refl _⟩
    · obtain ⟨t,ht,hs,hsub⟩ := ih hw.2 (List.nodup_cons.mp nd).2 hz
      exact ⟨t,ht,hs,hsub.cons step⟩

/-- Erasing closed subwalks leaves a sublist of the same physical steps. -/
theorem erase_walk {G : Instance} {a b : Fin G.nV} (steps : List (Fin G.nE × Fin G.nV))
    (hw : G.WalksTo a steps b) :
    ∃ t, G.WalksTo a t b ∧ (a :: t.map Prod.snd).Nodup ∧ t.Sublist steps := by
  induction steps generalizing a with
  | nil => exact ⟨[],hw,by simp,.slnil⟩
  | cons step rest ih =>
    obtain ⟨t,ht,hs,hsub⟩ := ih hw.2
    by_cases h : a ∈ step.2 :: t.map Prod.snd
    · obtain ⟨v,hv,sv,hvsub⟩ := suffix_at t ht hs h
      exact ⟨v,hv,sv,(hvsub.trans hsub).cons step⟩
    · exact ⟨step :: t, ⟨hw.1,ht⟩, List.nodup_cons.mpr ⟨h,hs⟩, hsub.cons₂ step⟩

/-- Splice any two compatible fragments. The result is a simple path
between distinct true labels and can use no edge outside the original
fragments and bridge. This applies to each half-unit independently. -/
theorem sew_fragments {G : Instance} {h : Bool} {s₀ t₀ s t : Fin 3} {u v : Fin G.nV}
    {p q : Label} {e : Fin G.nE} (different : p ≠ q) (rep : Crosses h p q s₀ t₀)
    (leftOK : LeftBank h p t₀ s) (rightOK : RightBank h q s₀ t)
    (link : G.Joins e u v) (L R : List (Fin G.nE × Fin G.nV))
    (left : G.WalksTo (G.terminal h s) L u) (right : G.WalksTo v R (G.terminal h t)) :
    Crosses h p q s t ∧ ∃ path, G.WalksTo (G.terminal h s) path (G.terminal h t) ∧
      (G.terminal h s :: path.map Prod.snd).Nodup ∧ path.Sublist (L ++ (e,v) :: R) := by
  refine ⟨(crossing_banks p q h s₀ t₀ different rep).2.2.2 s t leftOK rightOK, ?_⟩
  exact erase_walk _ (walk_append L ((e,v) :: R) left ⟨link,right⟩)

theorem reverse_walk {G : Instance} {a b : Fin G.nV}
    (steps : List (Fin G.nE × Fin G.nV)) (hw : G.WalksTo a steps b) :
    ∃ rev, G.WalksTo b rev a ∧ ∀ e ∈ rev.map Prod.fst, e ∈ steps.map Prod.fst := by
  induction steps generalizing a with
  | nil => exact ⟨[],hw.symm,by simp⟩
  | cons step rest ih =>
    rcases step with ⟨edge,z⟩
    obtain ⟨r,hr,subset⟩ := ih hw.2
    have last : G.WalksTo z [(edge,a)] a := ⟨hw.1.symm,rfl⟩
    refine ⟨r ++ [(edge,a)],walk_append _ _ hr last,?_⟩
    intro e he
    simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil,
      List.mem_singleton] at he
    rcases he with hin | rfl
    · exact List.mem_cons_of_mem _ (subset _ hin)
    · exact List.mem_cons_self

/-- Commodity identifier for an unordered pair of distinct terminal indices. -/
def bankPair (s t : Fin 3) : Pair :=
  if s = 0 ∨ t = 0 then (if s = 1 ∨ t = 1 then .p01 else .p02) else .p12

theorem bankPair_ends : ∀ s t : Fin 3, s ≠ t →
    ((bankPair s t).left = s ∧ (bankPair s t).right = t) ∨
    ((bankPair s t).left = t ∧ (bankPair s t).right = s) := by decide

theorem routed_walk {G : Instance} {h} {s t : Fin 3} (different : s ≠ t)
    (steps : List (Fin G.nE × Fin G.nV)) (hw : G.WalksTo (G.terminal h s) steps (G.terminal h t)) :
    ∃ r : Route G, r.commodity = ⟨h,bankPair s t⟩ ∧
      ∀ e, r.uses e = true → e ∈ steps.map Prod.fst := by
  let k : Commodity := ⟨h,bankPair s t⟩
  have make (xs : List (Fin G.nE × Fin G.nV)) (w : G.WalksTo (G.source k) xs (G.target k))
      (keep : ∀ e ∈ xs.map Prod.fst, e ∈ steps.map Prod.fst) :
      ∃ r : Route G, r.commodity = k ∧ ∀ e, r.uses e = true → e ∈ steps.map Prod.fst := by
    obtain ⟨ys,hy,nd,sub⟩ := erase_walk xs w
    let r : Route G := ⟨k,ys,hy,nd⟩
    exact ⟨r,rfl,fun e he => keep _ ((sub.map Prod.fst).subset (List.contains_iff_mem.mp he))⟩
  rcases bankPair_ends s t different with hs | hs
  · exact make steps (by simpa [Instance.source,Instance.target,k,hs] using hw) (fun _ he => he)
  · obtain ⟨rev,rwlk,keep⟩ := reverse_walk steps hw
    exact make rev (by simpa [Instance.source,Instance.target,k,hs] using rwlk) keep

/-- Two equally-sized banks on the doubled grid can be paired in *any*
chosen order. One unit per pair is a half-unit in the original problem.
The output is an actual stock of simple routes, reports all six commodity
counts, and bounds every physical edge load by its number of available
paired fragments. -/
theorem sew_half_units {G : Instance} {h : Bool} {p q : Label} {s₀ t₀ : Fin 3}
    (different : p ≠ q) (rep : Crosses h p q s₀ t₀)
    {u v : Fin G.nV} {e : Fin G.nE} (link : G.Joins e u v) {n : Nat}
    (s t : Fin n → Fin 3) (L R : Fin n → List (Fin G.nE × Fin G.nV))
    (lb : ∀ i, LeftBank h p t₀ (s i)) (rb : ∀ i, RightBank h q s₀ (t i))
    (left : ∀ i, G.WalksTo (G.terminal h (s i)) (L i) u)
    (right : ∀ i, G.WalksTo v (R i) (G.terminal h (t i))) :
    ∃ F : NatStock G,
      (∀ k, F.amount k = ((List.finRange n).filter fun i => (⟨h,bankPair (s i) (t i)⟩ : Commodity) == k).length) ∧
      ∀ edge, F.load edge ≤ ((List.finRange n).filter fun i =>
        ((L i ++ (e,v) :: R i).map Prod.fst).contains edge).length := by
  let joined (i : Fin n) := L i ++ (e,v) :: R i
  have one (i : Fin n) : ∃ route : Route G,
      route.commodity = ⟨h,bankPair (s i) (t i)⟩ ∧
      ∀ edge, route.uses edge = true → edge ∈ (joined i).map Prod.fst := by
    have hc := (crossing_banks p q h s₀ t₀ different rep).2.2.2 _ _ (lb i) (rb i)
    exact routed_walk hc.1 _ (walk_append _ _ (left i) ⟨link,right i⟩)
  choose route labels keep using one
  have counts (ids : List (Fin n)) : ∃ F : NatStock G,
      (∀ k, F.amount k = (ids.filter fun i => (⟨h,bankPair (s i) (t i)⟩ : Commodity) == k).length) ∧
      ∀ edge, F.load edge ≤ (ids.filter fun i => ((joined i).map Prod.fst).contains edge).length := by
    induction ids with
    | nil => exact ⟨[],by simp,by simp⟩
    | cons i ids ih =>
      obtain ⟨F,qs,caps⟩ := ih
      refine ⟨(route i,1) :: F,?_,?_⟩
      · intro k
        change (if decide ((route i).commodity = k) then 1 else 0) + F.amount k = _
        rw [labels,qs]
        by_cases eq : (⟨h,bankPair (s i) (t i)⟩ : Commodity) = k <;>
          simp [List.filter_cons,eq,Nat.add_comm]
      · intro edge
        change (if (route i).uses edge then 1 else 0) + F.load edge ≤ _
        have cap := caps edge
        let marked (i : Fin n) := ((joined i).map Prod.fst).contains edge
        change (if (route i).uses edge then 1 else 0) + F.load edge ≤ ((i :: ids).filter marked).length
        change F.load edge ≤ (ids.filter marked).length at cap
        by_cases present : marked i = true
        · rw [List.filter_cons_of_pos present, List.length_cons]
          split <;> omega
        · rw [List.filter_cons_of_neg present]
          have absent : ¬ (route i).uses edge = true :=
            fun use => present (List.contains_iff_mem.mpr (keep i edge use))
          simp only [if_neg absent, Nat.zero_add]
          exact cap
  exact counts _

end Multiflow.Gamma

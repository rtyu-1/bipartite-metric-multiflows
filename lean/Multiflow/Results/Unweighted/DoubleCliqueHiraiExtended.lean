import Multiflow.Results.Unweighted.DoubleCliqueHiraiRegions

/-! The leg graph of Hirai's extended complex for the two-clique scheme.
The two coordinates contract the two complementary sets of edge orbits.
An edge changes exactly one coordinate. -/
namespace Multiflow.DoubleClique.HiraiExtended
open HiraiPaths
open private HiraiRegions.height HiraiRegions.height_step HiraiRegions.height_zero
  HiraiRegions.height_region from Multiflow.Results.Unweighted.DoubleCliqueHiraiRegions
open private HiraiGeometry.height HiraiGeometry.height_step from Multiflow.Results.Unweighted.DoubleCliqueHiraiGeometry
variable {n m : ℕ}

inductive Node (n m : ℕ) where
  | origin
  | r (a : Fin n) (b : Fin m)
  | q (a : Fin n) (b : Fin m)
  | p (a : Fin n) (b : Fin m)
  | pD (s : Terminal n m)
  | pOD (s : Terminal n m)
  | qAD (s : Terminal n m) (a : Fin n) (b : Fin m) (h : s = .inl a ∨ s = .inr b)
  | pAD (s : Terminal n m) (a : Fin n) (b : Fin m) (h : s = .inl a ∨ s = .inr b)
  deriving DecidableEq

def hard : Node n m → HiraiRegions.Node n m
  | .origin | .r .. | .pOD .. => .core .center
  | .p a b | .pAD _ a b _ => .tip a b
  | .q a b | .qAD _ a b _ => .core (.mid a b)
  | .pD s => .core (.terminal s)

def smooth : Node n m → HiraiGeometry.Node n m
  | .origin => .center
  | .r a b | .q a b | .p a b => .mid a b
  | .pD s | .pOD s | .qAD s .. | .pAD s .. => .terminal s

private def adjacent (u v : Node n m) : Prop :=
  ((HiraiRegions.graph n m).Adj (hard u) (hard v) ∧ smooth u = smooth v) ∨
    (hard u = hard v ∧ (HiraiGeometry.graph n m).Adj (smooth u) (smooth v))

def graph (n m : ℕ) : SimpleGraph (Node n m) where
  Adj := adjacent
  symm := by
    rintro u v (⟨h,e⟩|⟨e,h⟩)
    · exact Or.inl ⟨(HiraiRegions.graph n m).symm h,e.symm⟩
    · exact Or.inr ⟨e.symm,(HiraiGeometry.graph n m).symm h⟩
  loopless := by
    rintro u (⟨h,_⟩|⟨_,h⟩)
    · exact (HiraiRegions.graph n m).loopless _ h
    · exact (HiraiGeometry.graph n m).loopless _ h

def region (s : Terminal n m) (u : Node n m) : Prop :=
  HiraiRegions.region s (hard u) ∧ smooth u = .terminal s

def reward (s t : Terminal n m) : ℕ := 4 * commodity s t + 2 * dist s t

private def height (s : Terminal n m) (u : Node n m) : ℕ :=
  HiraiRegions.height s (hard u) + HiraiGeometry.height s (smooth u)

private theorem height_step (s : Terminal n m) {u v : Node n m} (h : (graph n m).Adj u v) :
    height s v ≤ height s u + 1 := by
  unfold height
  rcases h with ⟨leg,eq⟩ | ⟨eq,leg⟩
  · have hs := HiraiRegions.height_step s leg
    rw [eq]
    omega
  · have hs := HiraiGeometry.height_step s leg
    rw [eq]
    omega

theorem walk_lower {s t : Terminal n m} {u v : Node n m} (hu : region s u) (hv : region t v)
    (w : (graph n m).Walk u v) : reward s t ≤ w.length := by
  have step {x y : Node n m} (p : (graph n m).Walk x y) : height s y ≤ height s x + p.length := by
    induction p with
    | nil => simp
    | cons h p ih =>
      have st := height_step s h
      simp only [SimpleGraph.Walk.length_cons]
      omega
  have bound := step w
  have endpoint := HiraiRegions.height_region s t hv.1
  have zero : dist s s = 0 := by cases s <;> simp [dist]
  simpa [height,HiraiRegions.height_zero s hu.1,hu.2,hv.2,HiraiGeometry.height,zero,reward] using
    (show 4 * commodity s t + HiraiGeometry.height s (smooth v) ≤ height s u + w.length from
      (Nat.add_le_add_right endpoint _).trans bound)

private def fromTip (s : Terminal n m) (a : Fin n) (b : Fin m) (h : s = .inl a ∨ s = .inr b) :
    (graph n m).Walk (.pAD s a b h) (.p a b) :=
  .cons (show (graph n m).Adj (.pAD s a b h) (.p a b) from Or.inr ⟨rfl,h⟩) .nil

private def toOrigin (s : Terminal n m) (a : Fin n) (b : Fin m) (h : s = .inl a ∨ s = .inr b) :
    (graph n m).Walk (.pAD s a b h) .origin :=
  (fromTip s a b h).append
    (.cons (show (graph n m).Adj (.p a b) (.q a b) from Or.inl ⟨rfl,rfl⟩)
      (.cons (show (graph n m).Adj (.q a b) (.r a b) from Or.inl ⟨True.intro,rfl⟩)
        (.cons (show (graph n m).Adj (.r a b) .origin from Or.inr ⟨rfl,True.intro⟩) .nil)))

private theorem tip_region {s : Terminal n m} (a : Fin n) (b : Fin m) (h : s = .inl a ∨ s = .inr b) :
    region s (.pAD s a b h) := ⟨h,rfl⟩

theorem exists_shortest (hn : 0 < n) (hm : 0 < m) (s t : Terminal n m) :
    ∃ u v, region s u ∧ region t v ∧ ∃ w : (graph n m).Walk u v, w.length = reward s t := by
  by_cases eq : s = t
  · subst t
    have d : dist s s = 0 := by cases s <;> simp [dist]
    exact ⟨.pD s,.pD s,⟨rfl,rfl⟩,⟨rfl,rfl⟩,.nil,by simp [reward,commodity,d]⟩
  cases s with
  | inl a =>
    cases t with
    | inl c =>
      have ne : a ≠ c := fun h => eq (congrArg Sum.inl h)
      let b : Fin m := ⟨0,hm⟩
      have ha : (Sum.inl a : Terminal n m) = Sum.inl a ∨ (Sum.inl a : Terminal n m) = Sum.inr b := Or.inl rfl
      have hc : (Sum.inl c : Terminal n m) = Sum.inl c ∨ (Sum.inl c : Terminal n m) = Sum.inr b := Or.inl rfl
      exact ⟨_,_,tip_region a b ha,tip_region c b hc,(toOrigin _ a b ha).append (toOrigin _ c b hc).reverse,
        by simp [toOrigin,fromTip,reward,commodity,dist,ne]⟩
    | inr b =>
      exact ⟨_,_,tip_region a b (Or.inl rfl),tip_region a b (Or.inr rfl),
        (fromTip _ a b (Or.inl rfl)).append (fromTip _ a b (Or.inr rfl)).reverse,
        by simp [fromTip,reward,commodity,dist]⟩
  | inr b =>
    cases t with
    | inl a =>
      exact ⟨_,_,tip_region a b (Or.inr rfl),tip_region a b (Or.inl rfl),
        (fromTip _ a b (Or.inr rfl)).append (fromTip _ a b (Or.inl rfl)).reverse,
        by simp [fromTip,reward,commodity,dist]⟩
    | inr d =>
      have ne : b ≠ d := fun h => eq (congrArg Sum.inr h)
      let a : Fin n := ⟨0,hn⟩
      have hb : (Sum.inr b : Terminal n m) = Sum.inl a ∨ (Sum.inr b : Terminal n m) = Sum.inr b := Or.inr rfl
      have hd : (Sum.inr d : Terminal n m) = Sum.inl a ∨ (Sum.inr d : Terminal n m) = Sum.inr d := Or.inr rfl
      exact ⟨_,_,tip_region a b hb,tip_region a d hd,(toOrigin _ a b hb).append (toOrigin _ a d hd).reverse,
        by simp [toOrigin,fromTip,reward,commodity,dist,ne]⟩

private theorem named_pair (hn : 0 < n) (hm : 0 < m) (s : Terminal n m) :
    ∃ a : Fin n, ∃ b : Fin m, s = .inl a ∨ s = .inr b := by
  cases s with
  | inl a => exact ⟨a,⟨0,hm⟩,Or.inl rfl⟩
  | inr b => exact ⟨⟨0,hn⟩,b,Or.inr rfl⟩

private theorem reaches_origin (hn : 0 < n) (hm : 0 < m) (x : Node n m) :
    (graph n m).Reachable x .origin := by
  have r (a : Fin n) (b : Fin m) : (graph n m).Reachable (.r a b) .origin :=
    (show (graph n m).Adj (.r a b) .origin from Or.inr ⟨rfl,True.intro⟩).reachable
  have q (a : Fin n) (b : Fin m) : (graph n m).Reachable (.q a b) .origin :=
    (show (graph n m).Adj (.q a b) (.r a b) from Or.inl ⟨True.intro,rfl⟩).reachable.trans (r a b)
  have fiber (s : Terminal n m) (a : Fin n) (b : Fin m) (h : s = .inl a ∨ s = .inr b) :
      (graph n m).Reachable (.qAD s a b h) .origin :=
    (show (graph n m).Adj (.qAD s a b h) (.q a b) from Or.inr ⟨rfl,h⟩).reachable.trans (q a b)
  cases x with
  | origin => exact ⟨.nil⟩
  | r a b => exact r a b
  | q a b => exact q a b
  | p a b => exact (show (graph n m).Adj (.p a b) (.q a b) from Or.inl ⟨rfl,rfl⟩).reachable.trans (q a b)
  | pD s =>
    obtain ⟨a,b,h⟩ := named_pair hn hm s
    exact (show (graph n m).Adj (.pD s) (.qAD s a b h) from Or.inl ⟨h,rfl⟩).reachable.trans (fiber s a b h)
  | pOD s =>
    obtain ⟨a,b,h⟩ := named_pair hn hm s
    exact (show (graph n m).Adj (.pOD s) (.r a b) from Or.inr ⟨rfl,h⟩).reachable.trans (r a b)
  | qAD s a b h => exact fiber s a b h
  | pAD s a b h => exact ⟨toOrigin s a b h⟩

/-- The extended reward is the sum of the two appropriately normalized
rewards. The statement uses the actual shortest region distance. -/
theorem region_distance (hn : 0 < n) (hm : 0 < m) (s t : Terminal n m) :
    IsLeast {d | ∃ u v, region s u ∧ region t v ∧ (graph n m).dist u v = d} (reward s t) := by
  have lower {u v : Node n m} (hu : region s u) (hv : region t v) :
      reward s t ≤ (graph n m).dist u v := by
    have link := (reaches_origin hn hm u).trans (reaches_origin hn hm v).symm
    obtain ⟨w,hw⟩ := link.exists_walk_length_eq_dist
    exact (walk_lower hu hv w).trans_eq hw
  constructor
  · obtain ⟨u,v,hu,hv,w,hw⟩ := exists_shortest hn hm s t
    exact ⟨u,v,hu,hv,le_antisymm ((SimpleGraph.dist_le w).trans_eq hw) (lower hu hv)⟩
  · rintro d ⟨u,v,hu,hv,rfl⟩
    exact lower hu hv

private theorem project_walk {u v : Node n m} (w : (graph n m).Walk u v) :
    ∃ a : (HiraiRegions.graph n m).Walk (hard u) (hard v),
    ∃ b : (HiraiGeometry.graph n m).Walk (smooth u) (smooth v), a.length + b.length = w.length := by
  induction w with
  | nil => exact ⟨.nil,.nil,rfl⟩
  | cons h w ih =>
    obtain ⟨a,b,hp⟩ := ih
    rcases h with ⟨leg,eq⟩ | ⟨eq,leg⟩
    · exact ⟨.cons leg a,b.copy eq.symm rfl,by simpa [Nat.succ_add] using congrArg Nat.succ hp⟩
    · exact ⟨a.copy eq.symm rfl,.cons leg b,by simp only [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_cons]; omega⟩

theorem projection_distance (hn : 0 < n) (hm : 0 < m) (u v : Node n m) :
    (HiraiRegions.graph n m).dist (hard u) (hard v) +
      (HiraiGeometry.graph n m).dist (smooth u) (smooth v) ≤ (graph n m).dist u v := by
  have link := (reaches_origin hn hm u).trans (reaches_origin hn hm v).symm
  obtain ⟨w,hw⟩ := link.exists_walk_length_eq_dist
  obtain ⟨a,b,hp⟩ := project_walk w
  exact (Nat.add_le_add (SimpleGraph.dist_le a) (SimpleGraph.dist_le b)).trans_eq (hp.trans hw)

variable {G : Network n m}

noncomputable def legLength (G : Network n m) (ρ : Fin G.nV → Node n m) (e : Fin G.nE) : ℝ :=
  ((graph n m).dist (ρ (G.edge e).1) (ρ (G.edge e).2) : ℝ)

private noncomputable def smoothLength (G : Network n m) (ρ : Fin G.nV → Node n m) (e : Fin G.nE) : ℝ :=
  ((HiraiGeometry.graph n m).dist (smooth (ρ (G.edge e).1)) (smooth (ρ (G.edge e).2)) : ℝ)

private theorem smooth_price (hn : 0 < n) (hm : 0 < m) (ρ : Fin G.nV → Node n m)
    (pin : ∀ s, region s (ρ (G.terminal s))) (p : Path G) :
    2 * (dist p.src p.dst : ℝ) ≤ ∑ e, if p.uses e then smoothLength G ρ e else 0 := by
  let f (v : Fin G.nV) : ℝ := HiraiGeometry.height p.src (smooth (ρ v))
  have edgeBound (e u v) (hj : G.Joins e u v) : f v - f u ≤ smoothLength G ρ e := by
    have conn := (reaches_origin hn hm (ρ u)).trans (reaches_origin hn hm (ρ v)).symm
    obtain ⟨w⟩ := conn
    obtain ⟨_,b,_⟩ := project_walk w
    obtain ⟨w',hw'⟩ := b.reachable.exists_walk_length_eq_dist
    have heights {x y : HiraiGeometry.Node n m} (walk : (HiraiGeometry.graph n m).Walk x y) :
        HiraiGeometry.height p.src y ≤ HiraiGeometry.height p.src x + walk.length := by
      induction walk with
      | nil => simp
      | cons h _ ih =>
        have leg := HiraiGeometry.height_step p.src h
        simp only [SimpleGraph.Walk.length_cons]
        omega
    have hp := heights w'
    rw [hw'] at hp
    have hreal : f v ≤ f u + (HiraiGeometry.graph n m).dist (smooth (ρ u)) (smooth (ρ v)) :=
      by dsimp [f]; exact_mod_cast hp
    rcases hj with h | h
    · simpa [smoothLength,h] using sub_le_iff_le_add'.mpr hreal
    · simpa [smoothLength,h,SimpleGraph.dist_comm] using sub_le_iff_le_add'.mpr hreal
  have ep : 2 * (dist p.src p.dst : ℝ) = f (G.terminal p.dst) - f (G.terminal p.src) := by
    have zero : dist p.src p.src = 0 := by cases p.src <;> simp [dist]
    simp [f,(pin _).2,HiraiGeometry.height,zero]
  have eq : Finset.univ.filter (fun e => p.uses e = true) = (p.steps.map Prod.fst).toFinset := by
    ext e
    simp [Path.uses,List.contains_iff_mem]
  rw [← Finset.sum_filter,eq,List.sum_toFinset _ (edges_nodup _ p.walksTo p.simple)]
  simpa [List.map_map,Function.comp_def] using
    ep.le.trans (potential_bound (smoothLength G ρ) f edgeBound _ p.walksTo)

theorem reward_value (F : Paths G) :
    pathValue reward F = 4 * pathValue commodity F + 2 * pathValue dist F := by
  induction F with
  | nil => simp [pathValue]
  | cons a F ih =>
    change (reward a.1.src a.1.dst : ℝ) * a.2 + pathValue reward F =
      4 * (_ * a.2 + pathValue commodity F) + 2 * (_ * a.2 + pathValue dist F)
    rw [ih]
    unfold reward
    push_cast
    ring

private theorem component_bounds (hn : 0 < n) (hm : 0 < m) (ρ : Fin G.nV → Node n m)
    (pin : ∀ s, region s (ρ (G.terminal s))) (c : Fin G.nE → ℕ) :
    (∀ H : Paths G, Valid c H → 4 * pathValue commodity H ≤
      dualCost G c (HiraiRegions.legLength G (hard ∘ ρ))) ∧
    (∀ H : Paths G, Valid c H → 2 * pathValue dist H ≤ dualCost G c (smoothLength G ρ)) ∧
    dualCost G c (HiraiRegions.legLength G (hard ∘ ρ)) + dualCost G c (smoothLength G ρ) ≤
      dualCost G c (legLength G ρ) := by
  let h := HiraiRegions.legLength G (hard ∘ ρ)
  let l := smoothLength G ρ
  have hardBound {H : Paths G} (v : Valid c H) : 4 * pathValue commodity H ≤ dualCost G c h :=
    HiraiRegions.weak_duality hn hm (hard ∘ ρ) (fun s => (pin s).1) v
  have smoothBound {H : Paths G} (v : Valid c H) : 2 * pathValue dist H ≤ dualCost G c l :=
    (HiraiRegions.price_stock dist 2 l (smooth_price hn hm ρ pin) H v.1).trans
      (Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (v.2 e) (Nat.cast_nonneg _))
  have prices : dualCost G c h + dualCost G c l ≤ dualCost G c (legLength G ρ) := by
    unfold dualCost
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro e _
    rw [←add_mul]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    dsimp only [h,l,HiraiRegions.legLength,smoothLength,legLength,Function.comp_apply]
    exact_mod_cast projection_distance hn hm (ρ (G.edge e).1) (ρ (G.edge e).2)
  exact ⟨fun _ v => hardBound v,fun _ v => smoothBound v,prices⟩

theorem weak_duality (hn : 0 < n) (hm : 0 < m) (ρ : Fin G.nV → Node n m)
    (pin : ∀ s, region s (ρ (G.terminal s))) {c : Fin G.nE → ℕ} {F : Paths G}
    (valid : Valid c F) : pathValue reward F ≤ dualCost G c (legLength G ρ) := by
  obtain ⟨hardBound,smoothBound,prices⟩ := component_bounds hn hm ρ pin c
  rw [reward_value]
  exact (add_le_add (hardBound _ valid) (smoothBound _ valid)).trans prices

/-- A matching extended primal and dual witnesses optimality separately for
each of the summand objectives on the original physical network. -/
theorem summand_optimality (hn : 0 < n) (hm : 0 < m) (ρ : Fin G.nV → Node n m)
    (pin : ∀ s, region s (ρ (G.terminal s))) {c : Fin G.nE → ℕ} {F : Paths G}
    (valid : Valid c F) (tight : pathValue reward F = dualCost G c (legLength G ρ)) :
    (∀ H : Paths G, Valid c H → pathValue commodity H ≤ pathValue commodity F) ∧
    (∀ H : Paths G, Valid c H → pathValue dist H ≤ pathValue dist F) := by
  obtain ⟨hardBound,smoothBound,prices⟩ := component_bounds hn hm ρ pin c
  rw [reward_value] at tight
  have a := hardBound _ valid
  have b := smoothBound _ valid
  constructor
  · intro H v
    linarith [hardBound _ v]
  · intro H v
    linarith [smoothBound _ v]

theorem indicatorGrid_of_extended_certificate (hn : 0 < n) (hm : 0 < m) (ρ : Fin G.nV → Node n m)
    (pin : ∀ s, region s (ρ (G.terminal s))) {c : Fin G.nE → ℕ} {k : ℕ} {F : Paths G}
    (valid : Valid c F) (tight : pathValue reward F = dualCost G c (legLength G ρ))
    (grid : Grid k F) : IndicatorGrid G c k :=
  ⟨F,valid,(summand_optimality hn hm ρ pin valid tight).1,grid⟩

end Multiflow.DoubleClique.HiraiExtended

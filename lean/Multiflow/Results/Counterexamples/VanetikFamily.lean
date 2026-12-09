import Multiflow.Results.Counterexamples.VanetikAugmentation
import Multiflow.Results.Counterexamples.VanetikFamilyCuts
import Multiflow.Results.Counterexamples.VanetikTerminalEdges
import Multiflow.Results.Unweighted.DoubleCliqueHiraiTransfer

/-! Attach each extra red (blue) terminal to the old terminal b₂ (a₂) by
one unit edge. Neither endpoint belongs to the exceptional pair {a₁,b₁}. -/
namespace Multiflow.DoubleClique.Vanetik
namespace Family
open private Multiflow.DoubleClique.Padding.stock_surjective from Multiflow.Model.TerminalMetrics.DoubleCliquePadding

private def tagged (p q : ℕ) : Terminal 3 3 → Terminal (3+p) (3+q)
  | .inl i => .inl (i.castAdd p)
  | .inr j => .inr (j.castAdd q)

private def numbered (p q : ℕ) : Terminal (3+p) (3+q) → Fin (7+(p+q))
  | .inl i => if h : i.val<3 then ⟨i.val, by omega⟩ else ⟨7+(i.val-3), by omega⟩
  | .inr j => if h : j.val<3 then ⟨3+j.val, by omega⟩ else ⟨7+p+(j.val-3), by omega⟩

private theorem numbered_inj (p q : ℕ) : Function.Injective (numbered p q) := by
  intro a b eq
  have h := congrArg Fin.val eq
  cases a <;> cases b
  · apply congrArg Sum.inl
    apply Fin.ext
    simp only [numbered] at h
    split_ifs at h <;> simp only at h <;> omega
  · simp only [numbered] at h
    split_ifs at h <;> simp only at h <;> omega
  · simp only [numbered] at h
    split_ifs at h <;> simp only at h <;> omega
  · apply congrArg Sum.inr
    apply Fin.ext
    simp only [numbered] at h
    split_ifs at h <;> simp only at h <;> omega

def pad (p q : ℕ) : Padding graph (3+p) (3+q) where
  size := 7+(p+q)
  vertex := ⟨Fin.castAdd (p+q), Fin.castAdd_injective _ _⟩
  tag := ⟨tagged p q, by
    intro x y eq
    cases x <;> cases y <;> simp_all [tagged]⟩
  site := ⟨numbered p q, numbered_inj p q⟩
  commute t := by
    cases t with
    | inl i => simp [tagged,numbered,graph,site,i.isLt]
    | inr j => simp [tagged,numbered,graph,site,j.isLt]
  oldSite t v eq := by
    change numbered p q t = v.castAdd (p+q) at eq
    have h := congrArg Fin.val eq
    have hv : v.val<7 := v.isLt
    cases t with
    | inl i =>
      by_cases hi : i.val<3
      · exact ⟨.inl ⟨i.val,hi⟩,rfl⟩
      · simp [numbered,hi] at h; omega
    | inr j =>
      by_cases hj : j.val<3
      · exact ⟨.inr ⟨j.val,hj⟩,rfl⟩
      · simp [numbered,hj] at h; omega
  metric s t := by cases s <;> cases t <;> simp [tagged,dist]

def extra (p q : ℕ) (i : Fin (p+q)) : Terminal (3+p) (3+q) :=
  if h : i.val<p then .inl ⟨3+i.val,by omega⟩ else .inr ⟨3+(i.val-p),by omega⟩

def anchor (p q : ℕ) (i : Fin (p+q)) : Terminal 3 3 :=
  if i.val<p then b2 else a2

def attachments (p q : ℕ) (i : Fin (p+q)) : Terminal (3+p) (3+q) × Terminal (3+p) (3+q) :=
  (extra p q i, (pad p q).tag (anchor p q i))

theorem cross (p q : ℕ) (i : Fin (p+q)) :
    dist (attachments p q i).1 (attachments p q i).2 = 1 := by
  by_cases h : i.val<p <;> simp [attachments,extra,anchor,pad,tagged,h,dist]

private theorem extra_site (p q : ℕ) (i : Fin (p+q)) :
    (pad p q).site (extra p q i) = i.natAdd 7 := by
  apply Fin.ext
  by_cases h : i.val<p <;> simp [extra,pad,numbered,h]
  omega

private theorem extra_ne_old (p q : ℕ) (i : Fin (p+q)) (t : Terminal 3 3) :
    extra p q i ≠ (pad p q).tag t := by
  intro eq
  have e := congrArg (pad p q).site eq
  rw [extra_site,(pad p q).commute] at e
  have h := congrArg Fin.val e
  change 7+i.val = (graph.terminal t).val at h
  have := (graph.terminal t).isLt
  change (graph.terminal t).val < 7 at this
  omega

private theorem avoids (p q : ℕ) (i : Fin (p+q)) :
    (attachments p q i).1 ∉ ({a1,b1} : Finset _).map (pad p q).tag ∧
    (attachments p q i).2 ∉ ({a1,b1} : Finset _).map (pad p q).tag := by
  constructor
  · intro mem
    obtain ⟨t,_,eq⟩ := Finset.mem_map.mp mem
    exact extra_ne_old p q i t eq.symm
  · change (pad p q).tag (anchor p q i) ∉ _
    rw [Finset.mem_map']
    unfold anchor
    split <;> decide

def network (p q : ℕ) := withTerminalEdges (pad p q).network (attachments p q)
def capacities (p q : ℕ) : Fin (network p q).nE → ℕ :=
  withUnitCapacity (pad p q).network capacity (p+q)

theorem unit (p q : ℕ) : ∀ e, capacities p q e = 1 :=
  Fin.addCases (fun e => withUnitCapacity_old _ _ e) (fun i => withUnitCapacity_new _ _ i)

private theorem original_connected (p q : ℕ) (v : Fin graph.nV) :
    ∃ xs, (network p q).WalksTo ((pad p q).vertex (6 : Fin 7)) xs ((pad p q).vertex v) := by
  let D := pad p q
  obtain ⟨xs,h⟩ := connected_to_center v
  have lift (u v : Fin graph.nV) (xs : List (Fin graph.nE × Fin graph.nV)) (h : graph.WalksTo u xs v) :
      (network p q).WalksTo (D.vertex u)
        (xs.map fun a => (a.1.castAdd (p+q), D.vertex a.2)) (D.vertex v) := by
    induction xs generalizing u with
    | nil => exact congrArg D.vertex h
    | cons a xs ih =>
      obtain ⟨e,w⟩ := a
      obtain ⟨first,rest⟩ := h
      refine ⟨?_,ih _ rest⟩
      change (withTerminalEdges D.network (attachments p q)).Joins _ (D.vertex u) (D.vertex w)
      unfold Network.Joins
      rw [withTerminalEdges_old]
      change (D.vertex (graph.edge e).1,D.vertex (graph.edge e).2) = _ ∨ _ = _
      rcases first with eq|eq
      · left; rw [eq]
      · right; exact congrArg (Prod.map D.vertex D.vertex) eq
  exact ⟨_,lift _ _ xs h⟩

private theorem append_step {n m : ℕ} {G : Network n m} {u v w : Fin G.nV}
    (xs : List (Fin G.nE × Fin G.nV)) (path : G.WalksTo u xs v)
    (e : Fin G.nE) (last : G.Joins e v w) : G.WalksTo u (xs++[(e,w)]) w := by
  induction xs generalizing u with
  | nil => change u=v at path; exact ⟨path ▸ last,rfl⟩
  | cons a xs ih => exact ⟨path.1,ih path.2⟩

theorem connected (p q : ℕ) (v : Fin (network p q).nV) :
    ∃ xs, (network p q).WalksTo ((pad p q).vertex (6 : Fin 7)) xs v := by
  change Fin (7+(p+q)) at v
  refine Fin.addCases (fun v => original_connected p q v) (fun i => ?_) v
  let D := pad p q
  let t := anchor p q i
  obtain ⟨xs,path⟩ := original_connected p q (graph.terminal t)
  refine ⟨_,append_step xs path (i.natAdd graph.nE) ?_⟩
  right
  rw [show (network p q).edge (i.natAdd graph.nE) = _ from withTerminalEdges_new _ _ i]
  exact Prod.ext (extra_site p q i) (D.commute t)

/-- The unique unit incidence of each new terminal is its added edge. -/
theorem leaf_degree (p q : ℕ) (i : Fin (p+q)) :
    degree (network p q) (capacities p q) ((pad p q).site (extra p q i)) = 1 := by
  let D := pad p q
  have off (v : Fin graph.nV) : D.vertex v ≠ i.natAdd 7 := by
    intro eq
    have h := congrArg Fin.val eq
    change v.val=7+i.val at h
    have hv : v.val<7 := v.isLt
    omega
  rw [extra_site]
  unfold degree
  change (∑ e : Fin (graph.nE+(p+q)),
    ((if ((network p q).edge e).1 = i.natAdd 7 then capacities p q e else 0) +
    (if ((network p q).edge e).2 = i.natAdd 7 then capacities p q e else 0))) = 1
  rw [Fin.sum_univ_add]
  have old (e : Fin graph.nE) : ((network p q).edge (e.castAdd (p+q))).1 ≠ i.natAdd 7 ∧
      ((network p q).edge (e.castAdd (p+q))).2 ≠ i.natAdd 7 := by
    change ((withTerminalEdges D.network _).edge _).1 ≠ _ ∧ ((withTerminalEdges D.network _).edge _).2 ≠ _
    rw [withTerminalEdges_old]
    exact ⟨off _,off _⟩
  have newEdge (j : Fin (p+q)) : (network p q).edge (j.natAdd graph.nE) =
      (j.natAdd 7, D.vertex (graph.terminal (anchor p q j))) := by
    rw [show (network p q).edge (j.natAdd graph.nE) = _ from withTerminalEdges_new _ _ j]
    exact Prod.ext (extra_site p q j) (D.commute _)
  have inj (j : Fin (p+q)) : j.natAdd 7 = i.natAdd 7 ↔ j=i := by
    constructor
    · intro eq
      apply Fin.ext
      have h := congrArg Fin.val eq
      change 7+j.val=7+i.val at h
      omega
    · rintro rfl; rfl
  simp only [unit,if_neg (old _).1,if_neg (old _).2,zero_add,Finset.sum_const_zero,
    newEdge,if_neg (off _),add_zero,inj]
  simp

private theorem pad_optimal (p q : ℕ) :
    Optimal (pad p q).network capacity ((pad p q).stock flow) := by
  let D := pad p q
  refine ⟨(D.feasible capacity flow).2 flow_feasible,?_⟩
  intro H h
  obtain ⟨F,rfl⟩ := D.stock_surjective H
  rw [D.values,D.values]
  exact flow_optimal.2 F ((D.feasible capacity F).1 h)

private theorem pad_grid (p q : ℕ) : OnGrid 1 ((pad p q).stock flow) := by
  intro row mem
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
  exact flow_integral x hx

private theorem pad_amount (p q : ℕ) :
    endpointAmount ((pad p q).stock flow) (({a1,b1} : Finset _).map (pad p q).tag) = 0 := by
  rw [←flow_pair]
  simp [endpointAmount,Padding.stock,Padding.route,List.map_map,Function.comp_def]

def pair (p q : ℕ) : Finset (Terminal (3+p) (3+q)) := {(pad p q).tag a1,(pad p q).tag b1}

theorem cuts (p q : ℕ) :
    lambda (network p q) (capacities p q) {(pad p q).tag a1} = 2 ∧
    lambda (network p q) (capacities p q) {(pad p q).tag b1} = 1 ∧
    lambda (network p q) (capacities p q) (pair p q) = 1 := by
  apply extension_three_cuts
  intro i
  simpa using avoids p q i

theorem deficit_target (p q : ℕ) : beta (network p q) (capacities p q) (pair p q) = 1 := by
  obtain ⟨a,b,ab⟩ := cuts p q
  have ne : (pad p q).tag a1 ≠ (pad p q).tag b1 := fun eq => (by decide : a1 ≠ b1) ((pad p q).tag.injective eq)
  unfold beta
  rw [ab]
  simp [pair,ne,a,b]

theorem maximal (p q : ℕ) : SameColourPacking.MaximalStable (↑(pair p q) : Set (Terminal (3+p) (3+q))) := by
  apply (SameColourPacking.maximalStable_iff (by omega) (by omega) _).2
  refine ⟨(0 : Fin 3).castAdd p, (0 : Fin 3).castAdd q,?_⟩
  ext t
  simp [pair,pad,tagged,SameColourPacking.crossPair]

theorem euler (p q : ℕ) : InnerEuler (network p q) (capacities p q) :=
  augment_innerEuler _ _ _ ((pad p q).innerEuler capacity inner_euler)

theorem disjoint (p q : ℕ) : SupplyDisjoint (network p q) :=
  augment_disjoint _ _ (padding_disjoint _ supply_demand_disjoint) (cross p q)

noncomputable def witness (p q : ℕ) : Stock (network p q) :=
  augmented (pad p q).network (attachments p q) (cross p q) ((pad p q).stock flow)

theorem optimal (p q : ℕ) : Optimal (network p q) (capacities p q) (witness p q) :=
  augmented_optimal (pad p q).network (attachments p q) (cross p q) capacity _ (pad_optimal p q)

theorem integral (p q : ℕ) : OnGrid 1 (witness p q) :=
  augmented_grid _ _ _ _ (pad_grid p q)

theorem reward_eq (p q : ℕ) : reward (witness p q) = (5 + (p+q : ℕ)) / 2 := by
  rw [reward,witness,augmented_value,Padding.values,flow_value]

theorem amount_eq (p q : ℕ) : endpointAmount (witness p q) (pair p q) = 0 := by
  rw [witness,augmented_amount]
  · simpa [pair] using pad_amount p q
  · intro i
    simpa [pair] using (avoids p q i).1

end Family

/-- A connected unit-capacity supply with an integral global optimum violating
the strict augmentation inequality by half a unit. -/
structure FamilyCounterexample {p q : ℕ} (G : Network p q) (c : Fin G.nE → ℕ)
    (F : Stock G) (X : Finset (Terminal p q)) : Prop where
  connected : ∃ center, ∀ v, ∃ xs, G.WalksTo center xs v
  unit : ∀ e, c e = 1
  innerEuler : InnerEuler G c
  disjoint : SupplyDisjoint G
  simple : SimpleClutter p q
  k_condition : HiraiPaths.PropertyP p q
  maximal : SameColourPacking.MaximalStable (↑X : Set (Terminal p q))
  integral : OnGrid 1 F
  optimal : Optimal G c F
  amount : endpointAmount F X = 0
  target : beta G c X = 1
  objective : reward F = (5 + (p+q-6 : ℕ)) / 2
  no_gain : ¬ ∃ H : Stock G, Feasible G c H ∧
    reward F + (beta G c X - endpointAmount F X)/2 ≤ reward H

/-- For any two clique sizes at least three, attach the additional terminals
as cross-colour leaves to the seven-edge example. -/
theorem family_counterexample {p q : ℕ} (hp : 3≤p) (hq : 3≤q) :
    ∃ (G : Network p q) (c : Fin G.nE → ℕ) (F : Stock G) (X : Finset (Terminal p q)),
      FamilyCounterexample G c F X := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hq
  refine ⟨Family.network r s, Family.capacities r s, Family.witness r s, Family.pair r s,
    ⟨⟨_,Family.connected r s⟩,Family.unit r s,Family.euler r s,Family.disjoint r s,
      simple_clutter (by omega) (by omega),
      (clutter_conditions (n := 3+r) (m := 3+s) (by omega) (by omega)).2,
      Family.maximal r s,Family.integral r s,Family.optimal r s,Family.amount_eq r s,
      Family.deficit_target r s,?_,no_gain_of_optimal (Family.optimal r s) ?_⟩⟩
  · rw [Family.reward_eq,show 3+r+(3+s)-6=r+s by omega]
  · rw [Family.deficit_target,Family.amount_eq]
    norm_num

end Multiflow.DoubleClique.Vanetik

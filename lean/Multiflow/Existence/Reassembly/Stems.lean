import Multiflow.Model.Networks.Model
import Multiflow.Model.Networks.ChangeData
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.FinRange

/-! Normalization by adding a private stem to each of the six terminals. -/
namespace Multiflow
namespace Stems

def tag (s : Bool) (i : Fin 3) : Fin 6 :=
  if s then Fin.natAdd 3 i else Fin.castAdd 3 i

def site (G : Instance) (a : Fin 6) : Fin G.nV :=
  Fin.addCases (G.terminal false) (G.terminal true) a

@[simp] theorem site_tag (G : Instance) (s : Bool) (i : Fin 3) :
    site G (tag s i) = G.terminal s i := by cases s <;> simp only [tag, site, Bool.false_eq_true, ↓reduceIte, Fin.addCases_left, Fin.addCases_right]

theorem tag_inj : ∀ (s : Bool) (i : Fin 3) (t : Bool) (j : Fin 3),
    tag s i = tag t j → s = t ∧ i = j := by decide

theorem tag_surj : ∀ a : Fin 6, ∃ s i, tag s i = a := by
  intro a
  exact Fin.addCases (motive := fun a => ∃ s i, tag s i = a)
    (fun i => ⟨false, i, rfl⟩) (fun i => ⟨true, i, rfl⟩) a

theorem site_injective (G : Instance) : Function.Injective (site G) := by
  intro a b h
  obtain ⟨s,i,rfl⟩ := tag_surj a
  obtain ⟨t,j,rfl⟩ := tag_surj b
  simp only [site_tag] at h
  obtain ⟨rfl,rfl⟩ := G.terminal_injective h
  rfl

abbrev old {n : Nat} (x : Fin n) : Fin (n+6) := Fin.castAdd 6 x
abbrev fresh (n : Nat) (a : Fin 6) : Fin (n+6) := Fin.natAdd n a

@[simp] theorem old_inj {n : Nat} {x y : Fin n} : old x = old y ↔ x = y := by
  constructor
  · exact fun h => Fin.ext (congrArg (@Fin.val (n+6)) h)
  · exact congrArg old

@[simp] theorem fresh_inj {n : Nat} {a b : Fin 6} : fresh n a = fresh n b ↔ a = b := by
  simp [fresh, Fin.ext_iff, Fin.natAdd]

@[simp] theorem old_ne_fresh {n : Nat} (x : Fin n) (a : Fin 6) : old x ≠ fresh n a := by
  intro h
  have h' := congrArg Fin.val h
  change x.val = n + a.val at h'
  omega

@[simp] theorem fresh_ne_old {n : Nat} (a : Fin 6) (x : Fin n) : fresh n a ≠ old x :=
  Ne.symm (old_ne_fresh x a)

/-- Retain all old vertices and edges and add six fresh leaves and six new edges. -/
def attach (G : Instance) : Instance where
  nV := G.nV + 6
  nE := G.nE + 6
  edge := Fin.addCases (fun e => (old (G.edge e).1, old (G.edge e).2))
    (fun a => (old (site G a), fresh G.nV a))
  capacity := Fin.addCases G.capacity (fun a => G.demandDegree (site G a))
  terminal := fun s i => fresh G.nV (tag s i)
  terminal_injective := fun {s i t j} h => tag_inj s i t j (fresh_inj.mp h)
  demand := G.demand

@[simp] theorem edge_old (G : Instance) (e : Fin G.nE) :
    (attach G).edge (old e) = (old (G.edge e).1, old (G.edge e).2) := by simp only [attach, old, Fin.addCases_left]
@[simp] theorem edge_fresh (G : Instance) (a : Fin 6) :
    (attach G).edge (fresh G.nE a) = (old (site G a), fresh G.nV a) := by simp only [attach, fresh, Fin.addCases_right]
@[simp] theorem cap_old (G : Instance) (e : Fin G.nE) :
    (attach G).capacity (old e) = G.capacity e := by simp only [attach, old, Fin.addCases_left]
@[simp] theorem cap_fresh (G : Instance) (a : Fin 6) :
    (attach G).capacity (fresh G.nE a) = G.demandDegree (site G a) := by simp only [attach, fresh, Fin.addCases_right]

def startTag (k : Commodity) := tag k.side k.pair.left
def endTag (k : Commodity) := tag k.side k.pair.right

theorem ends_distinct : ∀ k : Commodity, startTag k ≠ endTag k := by
  intro ⟨s,p⟩
  cases s <;> cases p <;> decide

@[simp] theorem source_attach (G : Instance) (k : Commodity) :
    (attach G).source k = fresh G.nV (startTag k) := rfl
@[simp] theorem target_attach (G : Instance) (k : Commodity) :
    (attach G).target k = fresh G.nV (endTag k) := rfl
@[simp] theorem site_start (G : Instance) (k : Commodity) :
    site G (startTag k) = G.source k := site_tag _ _ _
@[simp] theorem site_end (G : Instance) (k : Commodity) :
    site G (endTag k) = G.target k := site_tag _ _ _

private def oldStep {G : Instance} (x : Fin G.nE × Fin G.nV) :
    Fin (G.nE+6) × Fin (G.nV+6) := (old x.1, old x.2)

private theorem walk_attach {G : Instance} {s : List (Fin G.nE × Fin G.nV)}
    {u v : Fin G.nV} (h : G.WalksTo u s v) (a : Fin 6) (ha : site G a = v) :
    (attach G).WalksTo (old u)
      (s.map oldStep ++ [(fresh G.nE a, fresh G.nV a)]) (fresh G.nV a) := by
  induction s generalizing u with
  | nil =>
    change u = v at h
    subst u
    exact ⟨Or.inl (by simp [ha]), rfl⟩
  | cons entry rest ih =>
    obtain ⟨e,w⟩ := entry
    obtain ⟨he, hw⟩ := h
    refine ⟨?_, ih hw⟩
    change (attach G).Joins (old e) (old u) (old w)
    rcases he with h | h
    · left; rw [edge_old, h]
    · right; rw [edge_old, h]

/-- Extend a path by the private stems of its endpoints. -/
def extend {G : Instance} (p : Route G) : Route (attach G) where
  commodity := p.commodity
  steps := (fresh G.nE (startTag p.commodity), old (G.source p.commodity)) ::
    (p.steps.map oldStep ++ [(fresh G.nE (endTag p.commodity), fresh G.nV (endTag p.commodity))])
  walksTo := ⟨Or.inr (by simp), walk_attach p.walksTo _ (site_end _ _)⟩
  simple := by
    let k := p.commodity
    have hmid := p.simple.map (fun x y h => old_inj.mp h :
      Function.Injective (@old G.nV))
    have hd : fresh G.nV (startTag k) ≠ fresh G.nV (endTag k) :=
      fun h => ends_distinct k (fresh_inj.mp h)
    have hcons : (fresh G.nV (startTag k) ::
        (G.source k :: p.steps.map Prod.snd).map old ++ [fresh G.nV (endTag k)]).Nodup := by
      apply List.nodup_cons.mpr
      constructor
      · simp [hd, fun a => (fresh_ne_old (startTag k) a).symm]
      · change (_ ++ [_]).Nodup
        rw [List.nodup_append]
        exact ⟨hmid, by simp, fun x hx hy => by
          obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
          exact old_ne_fresh _ _ (List.mem_singleton.mp hy)⟩
    simpa [k, Function.comp_def, oldStep, List.map_append, List.map_map] using hcons


/-- Every internal vertex of an extended path belongs to the old graph. -/
theorem extend_interior {G : Instance} (p : Route G) :
    ((extend p).steps.map Prod.snd).dropLast =
      (G.source p.commodity :: p.steps.map Prod.snd).map old := by
  simp only [extend, List.map_cons, List.map_append, List.map_nil, List.map_map]
  rw [← List.cons_append, List.dropLast_concat]
  rfl

def inc (k : Commodity) (a : Fin 6) : Bool :=
  decide (startTag k = a ∨ endTag k = a)

def taggedDegree {W : Type} [AddMonoid W] (d : Commodity → W) (a : Fin 6) : W :=
  (Commodity.all.map fun k => if inc k a then d k else 0).sum

theorem demandDegree_site (G : Instance) (a : Fin 6) :
    G.demandDegree (site G a) = taggedDegree G.demand a := by
  unfold Instance.demandDegree taggedDegree
  congr 1
  apply List.map_congr_left
  intro k _
  rw [← site_start, ← site_end]
  simp only [(site_injective G).eq_iff]
  by_cases h : startTag k = a
  · have hn : endTag k ≠ a := fun h' => ends_distinct k (h.trans h'.symm)
    simp [inc, h, hn]
  · by_cases h' : endTag k = a <;> simp [inc, h, h']

theorem demandDegree_fresh (G : Instance) (a : Fin 6) :
    (attach G).demandDegree (fresh G.nV a) = G.demandDegree (site G a) := by
  unfold Instance.demandDegree
  congr 1
  apply List.map_congr_left
  intro k _
  rw [← site_start G, ← site_end G]
  simp only [(site_injective G).eq_iff, source_attach, target_attach, fresh_inj]
  rfl

theorem sum_finRange_split {m n : Nat} (f : Fin (m+n) → Nat) :
    ((List.finRange (m+n)).map f).sum =
    ((List.finRange m).map (fun i => f (Fin.castAdd n i))).sum +
    ((List.finRange n).map (fun i => f (Fin.natAdd m i))).sum := by
  simp only [List.finRange, List.map_ofFn, Function.comp_def]
  rw [List.ofFn_add (m:=m) (n:=n), List.sum_append]

theorem sum_if_one {n : Nat} (a : Fin n) (f : Fin n → Nat) :
    ((List.finRange n).map fun i => if i = a then f i else 0).sum = f a := by
  rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ h; simp [h]
  · simp

theorem sum_zero {α : Type} (l : List α) : (l.map (fun _ => (0:Nat))).sum = 0 := by
  induction l <;> simp [*]

private theorem stem_degrees (G : Instance) (v : Fin G.nV) :
    ((List.finRange 6).map fun a => if site G a = v then G.demandDegree (site G a) else 0).sum =
    G.demandDegree v := by
  by_cases hx : ∃ a, site G a = v
  · obtain ⟨a,rfl⟩ := hx
    simp only [(site_injective G).eq_iff]
    exact sum_if_one _ _
  · have no : ∀ a, site G a ≠ v := fun a h => hx ⟨a,h⟩
    simp only [no, if_false, sum_zero]
    unfold Instance.demandDegree
    simp only [← site_start, ← site_end, no, if_false, Nat.zero_add, sum_zero]

theorem supplyDegree_fresh (G : Instance) (a : Fin 6) :
    (attach G).supplyDegree (fresh G.nV a) = G.demandDegree (site G a) := by
  unfold Instance.supplyDegree
  change ((List.finRange (G.nE+6)).map _).sum = _
  rw [sum_finRange_split (m := G.nE) (n := 6)]
  simp only [← old.eq_def, ← fresh.eq_def, edge_old, cap_old, edge_fresh, cap_fresh,
    old_ne_fresh, fresh_inj, if_false, Nat.zero_add, sum_zero]
  exact sum_if_one a _

/-- The six fresh terminals are the only demand vertices. A stem contributes the
old terminal's demand degree at its old endpoint and the same quantity at its leaf. -/
theorem jointEuler_iff (G : Instance) : (attach G).JointEuler ↔ G.JointEuler := by
  have old_degree (v : Fin G.nV) :
      (attach G).supplyDegree (old v) = G.supplyDegree v + G.demandDegree v := by
    unfold Instance.supplyDegree
    change ((List.finRange (G.nE+6)).map _).sum = _
    rw [sum_finRange_split (m := G.nE) (n := 6)]
    simp only [← old.eq_def, ← fresh.eq_def, edge_old, cap_old, edge_fresh, cap_fresh,
      old_inj, fresh_ne_old, if_false, Nat.add_zero]
    rw [stem_degrees]
  have old_demand (v : Fin G.nV) : (attach G).demandDegree (old v) = 0 := by
    unfold Instance.demandDegree
    simp only [source_attach, target_attach, fresh_ne_old, if_false, Nat.zero_add, sum_zero]
  constructor
  · intro h v
    simpa only [old_degree, old_demand, Nat.add_zero] using h (old v)
  · intro h v
    refine Fin.addCases (motive := fun v =>
      ((attach G).supplyDegree v + (attach G).demandDegree v) % 2 = 0) ?_ ?_ v
    · intro w
      simpa only [← old.eq_def, old_degree, old_demand, Nat.add_zero] using h w
    · intro a
      change ((attach G).supplyDegree (fresh G.nV a) + (attach G).demandDegree (fresh G.nV a)) % 2 = 0
      rw [supplyDegree_fresh, demandDegree_fresh]
      omega


@[simp] theorem extend_uses_old {G : Instance} (p : Route G) (e : Fin G.nE) :
    (extend p).uses (old e) = p.uses e := by
  apply Bool.eq_iff_iff.mpr
  simp [Route.uses, extend, oldStep, List.mem_map, Function.comp_def, List.map_map]

theorem extend_uses_fresh {G : Instance} (p : Route G) (a : Fin 6) :
    (extend p).uses (fresh G.nE a) = inc p.commodity a := by
  apply Bool.eq_iff_iff.mpr
  simp [Route.uses, extend, oldStep, inc, List.mem_map, Function.comp_def, List.map_map]
  exact or_congr eq_comm eq_comm

theorem taggedDegree_add {W : Type} [AddCommMonoid W] (f g : Commodity → W) (a : Fin 6) :
    taggedDegree (fun k => f k + g k) a = taggedDegree f a + taggedDegree g a := by
  unfold taggedDegree
  induction Commodity.all with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    by_cases hx : inc x a <;> simp [hx, add_assoc, add_left_comm, add_comm]

theorem taggedDegree_single {W : Type} [AddCommMonoid W] (k : Commodity) (w : W)
    (a : Fin 6) :
    taggedDegree (fun j => if k = j then w else 0) a = if inc k a then w else 0 := by
  obtain ⟨s,p⟩ := k
  cases s <;> cases p <;> simp [taggedDegree, Commodity.all, Commodity.mk.injEq]

theorem load_on_stem {G : Instance} {W : Type} [AddCommMonoid W] (F : Stock G W)
    (a : Fin 6) :
    Stock.weightWhere F (fun p => inc p.commodity a) = taggedDegree (Stock.amount F) a := by
  induction F with
  | nil => simp [Stock.weightWhere, taggedDegree, Stock.amount, Commodity.all]
  | cons entry tail ih =>
    obtain ⟨p,w⟩ := entry
    simp only [Stock.weightWhere, ih]
    change _ = taggedDegree (fun j => (if decide (p.commodity = j) then w else 0) +
      Stock.amount tail j) a
    rw [taggedDegree_add]
    simp only [decide_eq_true_eq, taggedDegree_single]

def extendStock {G : Instance} {W : Type} (F : Stock G W) : Stock (attach G) W :=
  F.map fun pw => (extend pw.1, pw.2)

private theorem extend_weight {G : Instance} {W : Type} [AddCommMonoid W] (F : Stock G W)
    (test : Route (attach G) → Bool) :
    Stock.weightWhere (extendStock F) test = Stock.weightWhere F (fun p => test (extend p)) :=
  Stock.weightWhere_map F extend id rfl (fun _ _ => rfl) test

theorem extend_amount {G : Instance} {W : Type} [AddCommMonoid W] (F : Stock G W)
    (k : Commodity) : Stock.amount (extendStock F) k = Stock.amount F k :=
  extend_weight F _

theorem extend_load_old {G : Instance} {W : Type} [AddCommMonoid W] (F : Stock G W)
    (e : Fin G.nE) : Stock.load (extendStock F) (old e) = Stock.load F e := by
  simp [Stock.load, extend_weight]

theorem extend_load_fresh {G : Instance} {W : Type} [AddCommMonoid W] (F : Stock G W)
    (a : Fin 6) : Stock.load (extendStock F) (fresh G.nE a) = taggedDegree (Stock.amount F) a := by
  simp only [Stock.load, extend_weight, extend_uses_fresh, load_on_stem]

theorem taggedDegree_natCast (d : Commodity → Nat) (a : Fin 6) :
    taggedDegree (fun k => (d k : ℝ)) a = (taggedDegree d a : Nat) := by
  unfold taggedDegree
  induction Commodity.all with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
    by_cases hx : inc x a <;> simp [hx]

/-- A real stock lifts by extending every path; every new stem then carries
exactly its terminal degree. -/
theorem extend_fractional {G : Instance} (h : G.FractionallyFeasible) :
    (attach G).FractionallyFeasible := by
  obtain ⟨F,hn,hq,hc⟩ := h
  refine ⟨extendStock F, ?_, ?_, ?_⟩
  · intro entry he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    exact hn p hp
  · intro k
    exact (extend_amount F k).trans (hq k)
  · intro e
    refine Fin.addCases (motive := fun e => Stock.load (extendStock F) e ≤
      ((attach G).capacity e : ℝ)) ?_ ?_ e
    · intro x
      simpa only [← old.eq_def, extend_load_old, cap_old] using hc x
    · intro a
      change Stock.load (extendStock F) (fresh G.nE a) ≤ ((attach G).capacity (fresh G.nE a) : ℝ)
      rw [extend_load_fresh, cap_fresh, demandDegree_site, show Stock.amount F =
        (fun k => (G.demand k : ℝ)) from funext hq, taggedDegree_natCast]


/-- The private stem is the sole supply edge incident to its fresh leaf. -/
private theorem leaf_exit {G : Instance} {a : Fin 6} {v : Fin (G.nV+6)} {e : Fin (G.nE+6)}
    (h : (attach G).Joins e (fresh G.nV a) v) :
    e = fresh G.nE a ∧ v = old (site G a) := by
  revert h
  refine Fin.addCases (motive := fun e =>
    (attach G).Joins e (fresh G.nV a) v → e = fresh G.nE a ∧ v = old (site G a)) ?_ ?_ e
  · intro x
    simp [Instance.Joins, ← old.eq_def, Prod.mk.injEq]
  · intro b
    simp only [← fresh.eq_def, Instance.Joins, edge_fresh, Prod.mk.injEq, old_ne_fresh,
      false_and, false_or, fresh_inj]
    intro ⟨hv, hba⟩
    exact ⟨hba, hba ▸ hv.symm⟩

private theorem old_step_from {G : Instance} {e : Fin G.nE} {u : Fin G.nV} {w : Fin (G.nV+6)}
    (h : (attach G).Joins (old e) (old u) w) :
    ∃ v, w = old v ∧ G.Joins e u v := by
  simp only [Instance.Joins, edge_old, Prod.mk.injEq, old_inj] at h
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact ⟨(G.edge e).2, h₂.symm, Or.inl (Prod.ext h₁ rfl)⟩
  · exact ⟨(G.edge e).1, h₁.symm, Or.inr (Prod.ext rfl h₂)⟩

private theorem erase_nodup {G : Instance} {u : Fin G.nV}
    {s : List (Fin G.nE × Fin G.nV)} {a : Fin 6}
    (h : (old u :: (s.map oldStep ++ [(fresh G.nE a, fresh G.nV a)]).map Prod.snd).Nodup) :
    (u :: s.map Prod.snd).Nodup := by
  have h' : ((u :: s.map Prod.snd).map old ++ [fresh G.nV a]).Nodup := by
    simpa [oldStep, Function.comp_def, List.map_map] using h
  exact List.Nodup.of_map _ (List.nodup_append.mp h').1

private theorem strip_final {G : Instance} {u : Fin G.nV} {a : Fin 6}
    {xs : List (Fin (G.nE+6) × Fin (G.nV+6))}
    (hw : (attach G).WalksTo (old u) xs (fresh G.nV a))
    (hn : (old u :: xs.map Prod.snd).Nodup) :
    ∃ s : List (Fin G.nE × Fin G.nV),
      G.WalksTo u s (site G a) ∧ xs = s.map oldStep ++ [(fresh G.nE a, fresh G.nV a)] := by
  induction xs generalizing u with
  | nil => exact False.elim (old_ne_fresh u a hw)
  | cons step xs ih =>
    obtain ⟨e,w⟩ := step
    obtain ⟨he,ht⟩ := hw
    revert he
    refine Fin.addCases (motive := fun e => (attach G).Joins e (old u) w →
      ∃ s : List (Fin G.nE × Fin G.nV), G.WalksTo u s (site G a) ∧
        (e,w) :: xs = s.map oldStep ++ [(fresh G.nE a, fresh G.nV a)]) ?_ ?_ e
    · intro e₀ he
      obtain ⟨v,rfl,hv⟩ := old_step_from he
      have htail : (old v :: xs.map Prod.snd).Nodup := (List.nodup_cons.mp hn).2
      obtain ⟨s,hs,hxs⟩ := ih ht htail
      exact ⟨(e₀,v)::s, ⟨hv,hs⟩, by simp [oldStep,hxs]⟩
    · intro b he
      change (attach G).Joins (fresh G.nE b) (old u) w at he
      simp only [Instance.Joins, edge_fresh, Prod.mk.injEq, old_inj, fresh_ne_old, and_false,
        or_false] at he
      obtain ⟨hu,rfl⟩ := he
      cases xs with
      | nil =>
        change fresh G.nV b = fresh G.nV a at ht
        obtain rfl := fresh_inj.mp ht
        exact ⟨[], hu.symm, rfl⟩
      | cons next tail =>
        obtain ⟨e',v⟩ := next
        obtain ⟨_, hv⟩ := leaf_exit (e:=e') (a:=b) (v:=v) ht.1
        have hn' := (List.nodup_cons.mp hn).1
        have hh : old u = v := by rw [hv,hu]
        exact False.elim (hn' (by simp [hh]))

theorem extend_surjective {G : Instance} (p : Route (attach G)) :
    ∃ q : Route G, extend q = p := by
  obtain ⟨k,xs,hw,hn⟩ := p
  cases xs with
  | nil =>
    exact False.elim (ends_distinct k (fresh_inj.mp hw))
  | cons entry xs =>
    obtain ⟨e,w⟩ := entry
    obtain ⟨he,ht⟩ := hw
    obtain ⟨rfl,rfl⟩ := leaf_exit (a:=startTag k) he
    obtain ⟨s,hs,hxs⟩ := strip_final (a:=endTag k) ht (List.nodup_cons.mp hn).2
    have hsimp := erase_nodup (a:=endTag k) (s:=s) (u:=site G (startTag k))
      (hxs ▸ (List.nodup_cons.mp hn).2)
    let q : Route G := ⟨k, s, by simpa only [site_start,site_end] using hs,
      by simpa only [site_start] using hsimp⟩
    refine ⟨q, ?_⟩
    subst xs
    simp only [site_start]
    rfl

/-- Delete both private stems from any simple physical route in the normalized graph. -/
noncomputable def project {G : Instance} (p : Route (attach G)) : Route G :=
  Classical.choose (extend_surjective p)

@[simp] theorem extend_project {G : Instance} (p : Route (attach G)) : extend (project p) = p :=
  Classical.choose_spec (extend_surjective p)

private theorem project_commodity {G : Instance} (p : Route (attach G)) :
    (project p).commodity = p.commodity := congrArg Route.commodity (extend_project p)

private theorem project_uses {G : Instance} (p : Route (attach G)) (e : Fin G.nE) :
    (project p).uses e = p.uses (old e) := by
  rw [← extend_uses_old, extend_project]

private noncomputable def projectStock {G : Instance} {W : Type} (F : Stock (attach G) W) :
    Stock G W := F.map fun pw => (project pw.1, pw.2)

private theorem project_weight {G : Instance} {W : Type} [AddCommMonoid W] (F : Stock (attach G) W)
    (test : Route G → Bool) :
    Stock.weightWhere (projectStock F) test = Stock.weightWhere F (fun p => test (project p)) :=
  Stock.weightWhere_map F project id rfl (fun _ _ => rfl) test

private theorem project_amount {G : Instance} {W : Type} [AddCommMonoid W] (F : Stock (attach G) W)
    (k : Commodity) : Stock.amount (projectStock F) k = Stock.amount F k := by
  simp only [Stock.amount, project_weight, project_commodity]

private theorem project_load {G : Instance} {W : Type} [AddCommMonoid W] (F : Stock (attach G) W)
    (e : Fin G.nE) : Stock.load (projectStock F) e = Stock.load F (old e) := by
  simp only [Stock.load, project_weight, project_uses]

/-- In any normalized stock, including stocks chosen independently of the lift,
meeting the six quotas saturates each private stem. -/
theorem stem_saturated_real {G : Instance} (F : RealStock (attach G))
    (hq : ∀ k, F.amount k = (G.demand k : ℝ)) (a : Fin 6) :
    F.load (fresh G.nE a) = ((attach G).capacity (fresh G.nE a) : ℝ) := by
  have use_stem (p : Route (attach G)) : p.uses (fresh G.nE a) = inc p.commodity a := by
    calc
      _ = (extend (project p)).uses (fresh G.nE a) := by rw [extend_project]
      _ = _ := (extend_uses_fresh _ _).trans (congrArg (fun k => inc k a) (project_commodity p))
  have hpres : Stock.weightWhere F (fun p => inc p.commodity a) =
      Stock.weightWhere (projectStock F) (fun p => inc p.commodity a) := by
    simp [project_weight, project_commodity]
  have hquot : Stock.amount (projectStock F) = fun k => (G.demand k : ℝ) :=
    funext fun k => (project_amount F k).trans (hq k)
  simp only [RealStock.load, Stock.load, use_stem, hpres, load_on_stem, hquot,
    taggedDegree_natCast, cap_fresh, demandDegree_site]

/-- Physical projection retains integer counts of half-units on the original paths. -/
theorem project_counts {G : Instance} (F : NatStock (attach G)) :
    ∃ P : NatStock G, (∀ k, P.amount k = F.amount k) ∧
      ∀ e, P.load e = F.load (old e) :=
  ⟨projectStock F, project_amount F, project_load F⟩

/-- Project a half-integral solution by deleting its two endpoint stems. -/
theorem project_half {G : Instance} (h : (attach G).HalfIntegrallyFeasible) :
    G.HalfIntegrallyFeasible := by
  obtain ⟨F,hq,hc⟩ := h
  refine ⟨projectStock F, fun k => (project_amount F k).trans (hq k), fun e => ?_⟩
  simpa only [NatStock.load, project_load, cap_old] using hc (old e)

theorem fractional_iff (G : Instance) :
    (attach G).FractionallyFeasible ↔ G.FractionallyFeasible := by
  refine ⟨?_, extend_fractional⟩
  rintro ⟨F,hn,hq,hc⟩
  refine ⟨projectStock F, ?_, fun k => (project_amount F k).trans (hq k), fun e => ?_⟩
  · intro entry he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    exact hn p hp
  · simpa only [RealStock.load, project_load, cap_old] using hc (old e)

theorem taggedDegree_double (d : Commodity → Nat) (a : Fin 6) :
    taggedDegree (fun k => 2 * d k) a = 2 * taggedDegree d a := by
  simp only [two_mul, taggedDegree_add]

theorem halfIntegral_iff (G : Instance) :
    (attach G).HalfIntegrallyFeasible ↔ G.HalfIntegrallyFeasible := by
  refine ⟨project_half, ?_⟩
  rintro ⟨F,hq,hc⟩
  refine ⟨extendStock F, fun k => (extend_amount F k).trans (hq k), fun e => ?_⟩
  refine Fin.addCases (motive := fun e => Stock.load (extendStock F) e ≤
    2 * (attach G).capacity e) ?_ ?_ e
  · intro x
    simpa only [← old.eq_def, extend_load_old, cap_old] using hc x
  · intro a
    change Stock.load (extendStock F) (fresh G.nE a) ≤ 2 * (attach G).capacity (fresh G.nE a)
    rw [extend_load_fresh, cap_fresh, demandDegree_site, show Stock.amount F =
      (fun k => 2 * G.demand k) from funext hq, taggedDegree_double]

/-- Proving existence for all private-stem instances suffices for the original theorem. -/
theorem existence_iff : DoubleTriangleExistence ↔
    ∀ G : Instance, (attach G).JointEuler → (attach G).FractionallyFeasible →
      (attach G).HalfIntegrallyFeasible := by
  constructor
  · exact fun h G => h (attach G)
  · exact fun h G he hf => project_half (h G ((jointEuler_iff G).mpr he) (extend_fractional hf))

end Stems
end Multiflow

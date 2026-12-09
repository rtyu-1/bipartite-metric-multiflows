import Multiflow.Model.Networks.Enlarged
import Multiflow.Existence.Reassembly.Stems
import Mathlib.Tactic.Linarith

/-! The seven-site construction for synchronized half-odd quotas. -/
namespace Multiflow.Enlarged.Wrapper
open Stems

def quota (G : Instance) (k : Commodity) := (G.demand k + 1) / 2
def stemCap (G : Instance) (a : Fin 6) := G.demandDegree (site G a) / 2

abbrev core {G : Instance} (v : Fin G.nV) : Fin (G.nV + 6 + 1) := (old v).castSucc
abbrev leaf (G : Instance) (a : Fin 6) : Fin (G.nV + 6 + 1) := (fresh G.nV a).castSucc
abbrev hub (G : Instance) : Fin (G.nV + 6 + 1) := Fin.last (G.nV+6)

def network (G : Instance) : Instance where
  nV := G.nV + 6 + 1
  nE := G.nE + 6 + 6
  edge := Fin.addCases (fun e => (((attach G).edge e).1.castSucc, ((attach G).edge e).2.castSucc))
    (fun a => (leaf G a, hub G))
  capacity := Fin.addCases (Fin.addCases G.capacity (stemCap G)) (fun _ => 1)
  terminal := fun s i => leaf G (tag s i)
  terminal_injective := fun {s i t j} h => tag_inj s i t j
    (fresh_inj.mp (Fin.castSucc_injective _ h))
  demand := quota G

@[simp] theorem degree_quota {G : Instance} (odd : ∀ k, G.demand k % 2 = 1) (a : Fin 6) :
    taggedDegree (quota G) a = stemCap G a + 1 := by
  have ht : ∀ a : Fin 6, taggedDegree (fun _ => (1 : Nat)) a = 2 := by decide
  have eq : (fun k => 2 * quota G k) = (fun k => G.demand k + 1) := by
    funext k
    have hk := odd k
    unfold quota
    omega
  have hh := congrArg (fun f => taggedDegree f a) eq
  change taggedDegree (fun k => 2 * quota G k) a = taggedDegree (fun k => G.demand k + 1) a at hh
  rw [taggedDegree_double, taggedDegree_add, ht, ← demandDegree_site] at hh
  unfold stemCap
  omega

private theorem cast_inj {n : Nat} {x y : Fin n} : x.castSucc = y.castSucc ↔ x=y :=
  (Fin.castSucc_injective n).eq_iff

private theorem cast_ne_hub {n : Nat} (v : Fin n) : v.castSucc ≠ Fin.last n := by
  intro h
  have hv := congrArg Fin.val h
  change v.val = n at hv
  omega

private theorem cap_original (G : Instance) (e : Fin G.nE) :
    (network G).capacity (old (old e)) = G.capacity e := by
  simp only [network, old, Fin.addCases_left]

private theorem cap_stem (G : Instance) (a : Fin 6) :
    (network G).capacity (old (fresh G.nE a)) = stemCap G a := by
  simp only [network, old, fresh, Fin.addCases_left, Fin.addCases_right]

private theorem cap_hub (G : Instance) (a : Fin 6) :
    (network G).capacity (fresh (G.nE+6) a) = 1 := by
  simp only [network, fresh, Fin.addCases_right]

private theorem edge_base (G : Instance) (e : Fin (G.nE+6)) :
    (network G).edge (old e) = (((attach G).edge e).1.castSucc, ((attach G).edge e).2.castSucc) := by
  simp only [network, old, Fin.addCases_left]

private theorem edge_hub (G : Instance) (a : Fin 6) :
    (network G).edge (fresh (G.nE+6) a) = (leaf G a, hub G) := by
  simp only [network, fresh, Fin.addCases_right]

private theorem half_at_old (G : Instance) (v : Fin G.nV) :
    ((List.finRange 6).map fun a => if site G a = v then stemCap G a else 0).sum =
    G.demandDegree v / 2 := by
  by_cases hx : ∃ a, site G a = v
  · obtain ⟨a,rfl⟩ := hx
    simp only [(site_injective G).eq_iff]
    exact sum_if_one a _
  · have no : ∀ a, site G a ≠ v := fun a h => hx ⟨a,h⟩
    simp only [no, if_false, sum_zero]
    unfold Instance.demandDegree
    simp only [← site_start, ← site_end, no, if_false, Nat.zero_add, sum_zero]

private theorem degree_core (G : Instance) (v : Fin G.nV) :
    (network G).supplyDegree (core (G:=G) v) = G.supplyDegree v + G.demandDegree v / 2 := by
  unfold Instance.supplyDegree
  change ((List.finRange (G.nE+6+6)).map _).sum = _
  rw [sum_finRange_split (m:=G.nE+6) (n:=6), sum_finRange_split (m:=G.nE) (n:=6)]
  simp only [← old.eq_def, ← fresh.eq_def, edge_base, edge_old, edge_fresh, edge_hub, cap_original,
    cap_stem, cap_hub, core, leaf, hub, cast_inj, fresh_ne_old, old_inj, Ne.symm (cast_ne_hub _),
    if_false, Nat.add_zero, sum_zero, half_at_old]

private theorem degree_leaf (G : Instance) (a : Fin 6) :
    (network G).supplyDegree (leaf G a) = stemCap G a + 1 := by
  unfold Instance.supplyDegree
  change ((List.finRange (G.nE+6+6)).map _).sum = _
  rw [sum_finRange_split (m:=G.nE+6) (n:=6), sum_finRange_split (m:=G.nE) (n:=6)]
  simp only [← old.eq_def, ← fresh.eq_def, edge_base, edge_old, edge_fresh, edge_hub, cap_original,
    cap_stem, cap_hub, leaf, hub, cast_inj, old_ne_fresh, fresh_inj, Ne.symm (cast_ne_hub _),
    if_false, Nat.add_zero, Nat.zero_add, sum_zero, sum_if_one]

private theorem degree_hub (G : Instance) : (network G).supplyDegree (hub G) = 6 := by
  unfold Instance.supplyDegree
  change ((List.finRange (G.nE+6+6)).map _).sum = _
  rw [sum_finRange_split (m:=G.nE+6) (n:=6)]
  simp only [← old.eq_def, ← fresh.eq_def, edge_base, edge_hub, cap_hub, leaf, hub, cast_ne_hub,
    if_false, Nat.zero_add, sum_zero, if_true]
  have hc (e : Fin (G.nE+6)) : ((attach G).edge e).1.castSucc ≠ Fin.last (G.nV+6) ∧
      ((attach G).edge e).2.castSucc ≠ Fin.last (G.nV+6) := ⟨cast_ne_hub _, cast_ne_hub _⟩
  simp only [fun e => (hc e).1, fun e => (hc e).2, if_false, Nat.zero_add, sum_zero]
  decide

private theorem demand_leaf (G : Instance) (a : Fin 6) :
    (network G).demandDegree (leaf G a) = taggedDegree (quota G) a := by
  unfold Instance.demandDegree taggedDegree
  congr 1
  apply List.map_congr_left
  intro k _
  change (if leaf G (startTag k) = leaf G a then quota G k else 0) +
    (if leaf G (endTag k) = leaf G a then quota G k else 0) = _
  simp only [leaf,cast_inj,fresh_inj,inc,decide_eq_true_eq]
  by_cases h : startTag k = a
  · have h' : endTag k ≠ a := fun hh => ends_distinct k (h.trans hh.symm)
    simp [h,h']
  · by_cases h' : endTag k = a <;> simp [h,h']

/-- For synchronized odd numerators the wrapped demands are integers and the
seven new sites and all old sites satisfy the original joint Euler condition. -/
theorem jointEuler {G : Instance} (odd : ∀ k, G.demand k % 2 = 1) (he : JointEuler G) :
    (network G).JointEuler := by
  intro v
  refine Fin.lastCases (motive := fun v =>
    ((network G).supplyDegree v + (network G).demandDegree v) % 2 = 0) ?_ ?_ v
  · change ((network G).supplyDegree (hub G) + _) % 2 = 0
    rw [degree_hub]
    have hd : (network G).demandDegree (hub G) = 0 := by
      unfold Instance.demandDegree
      change (Commodity.all.map fun k => (if leaf G (startTag k) = hub G then quota G k else 0) +
        (if leaf G (endTag k) = hub G then quota G k else 0)).sum = 0
      simp only [leaf,hub,cast_ne_hub,if_false,Nat.add_zero,sum_zero]
    change (6 + (network G).demandDegree (hub G)) % 2 = 0
    rw [hd]
  · intro w
    refine Fin.addCases (motive := fun w =>
      ((network G).supplyDegree w.castSucc + (network G).demandDegree w.castSucc) % 2 = 0) ?_ ?_ w
    · intro u
      change ((network G).supplyDegree (core (G:=G) u) + (network G).demandDegree (core (G:=G) u)) % 2 = 0
      rw [degree_core]
      have hd : (network G).demandDegree (core (G:=G) u) = 0 := by
        unfold Instance.demandDegree
        change (Commodity.all.map fun k => (if leaf G (startTag k) = core (G:=G) u then quota G k else 0) +
          (if leaf G (endTag k) = core (G:=G) u then quota G k else 0)).sum = 0
        simp only [leaf,core,cast_inj,fresh_ne_old,if_false,Nat.zero_add,sum_zero]
      simpa only [hd, Nat.add_zero] using he u
    · intro a
      change ((network G).supplyDegree (leaf G a) + (network G).demandDegree (leaf G a)) % 2 = 0
      rw [degree_leaf,demand_leaf,degree_quota odd]
      omega


private def baseStep {G : Instance} (x : Fin (G.nE+6) × Fin (G.nV+6)) :
    Fin (network G).nE × Fin (network G).nV := (old x.1, x.2.castSucc)

private theorem walk_base {G : Instance} {u v : Fin (G.nV+6)}
    {xs : List (Fin (G.nE+6) × Fin (G.nV+6))} (hw : (attach G).WalksTo u xs v) :
    (network G).WalksTo u.castSucc (xs.map baseStep) v.castSucc := by
  induction xs generalizing u with
  | nil => exact congrArg Fin.castSucc hw
  | cons step xs ih =>
    obtain ⟨e,w⟩ := step
    obtain ⟨he,ht⟩ := hw
    refine ⟨?_,ih ht⟩
    change (network G).Joins (old e) u.castSucc w.castSucc
    rcases he with h | h
    · left; rw [edge_base,h]
    · right; rw [edge_base,h]

/-- A path passing through the old component, including its two private stems. -/
private def inside {G : Instance} (p : Route (attach G)) : Route (network G) where
  commodity := p.commodity
  steps := p.steps.map baseStep
  walksTo := walk_base p.walksTo
  simple := by
    have h := p.simple.map (Fin.castSucc_injective _)
    simpa [List.map_map, Function.comp_def,baseStep,Instance.source,attach,network,leaf] using h

/-- The unique two-edge path through the new hub for this commodity. -/
def viaHub (G : Instance) (k : Commodity) : Route (network G) where
  commodity := k
  steps := [(fresh (G.nE+6) (startTag k), hub G),(fresh (G.nE+6) (endTag k),leaf G (endTag k))]
  walksTo := ⟨Or.inl (edge_hub _ _),Or.inr (edge_hub _ _),rfl⟩
  simple := by
    have hl : leaf G (startTag k) ≠ leaf G (endTag k) := by
      exact fun h => ends_distinct k (fresh_inj.mp (Fin.castSucc_injective _ h))
    change (leaf G (startTag k) :: [hub G,leaf G (endTag k)]).Nodup
    simp [hl,leaf,hub,cast_ne_hub,Ne.symm (cast_ne_hub _), cast_inj, ends_distinct]

private theorem inside_uses_base {G : Instance} (p : Route (attach G)) (e : Fin (G.nE+6)) :
    (inside p).uses (old e) = p.uses e := by
  apply Bool.eq_iff_iff.mpr
  simp [Route.uses,inside,baseStep,List.map_map,Function.comp_def]
  rfl

private theorem inside_uses_hub {G : Instance} (p : Route (attach G)) (a : Fin 6) :
    (inside p).uses (fresh (G.nE+6) a) = false := by
  simp [Route.uses,inside,baseStep,List.map_map,Function.comp_def]

private theorem viaHub_uses_base (G : Instance) (k : Commodity) (e : Fin (G.nE+6)) :
    (viaHub G k).uses (old e) = false := by
  simp [Route.uses,viaHub]

private theorem viaHub_uses_hub (G : Instance) (k : Commodity) (a : Fin 6) :
    (viaHub G k).uses (fresh (G.nE+6) a) = inc k a := by
  apply Bool.eq_iff_iff.mpr
  simp [Route.uses,viaHub,inc]
  exact or_congr eq_comm eq_comm

private def oldStock {G : Instance} (F : RealStock G) : RealStock (network G) :=
  (extendStock F).map fun pw => (inside pw.1, pw.2)

private noncomputable def gift (G : Instance) : RealStock (network G) :=
  Commodity.all.map fun k => (viaHub G k, (1/2:ℝ))

private theorem gift_nonnegative {G : Instance} {x : Route (network G) × ℝ} (h : x ∈ gift G) :
    0 ≤ x.2 := by
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
  norm_num

private theorem old_weight {G : Instance} (F : RealStock G) (t : Route (network G) → Bool) :
    Stock.weightWhere (oldStock F) t = Stock.weightWhere (extendStock F) (fun p => t (inside p)) :=
  Stock.weightWhere_map (extendStock F) inside id rfl (fun _ _ => rfl) t

private theorem wt_append {G : Instance} (F H : RealStock G) (t : Route G → Bool) :
    Stock.weightWhere (F++H) t = Stock.weightWhere F t + Stock.weightWhere H t := by
  induction F with
  | nil => simp [Stock.weightWhere]
  | cons entry xs ih =>
    obtain ⟨p,w⟩ := entry
    simp [Stock.weightWhere,ih,add_assoc]

private theorem wt_false {G : Instance} (F : RealStock G) :
    Stock.weightWhere F (fun _ => false) = 0 := by
  induction F with
  | nil => rfl
  | cons entry xs ih => obtain ⟨_,_⟩ := entry; simp [Stock.weightWhere,ih]

private theorem gift_weight (G : Instance) (t : Route (network G) → Bool) :
    Stock.weightWhere (gift G) t =
    (Commodity.all.map fun k => if t (viaHub G k) then (1/2:ℝ) else 0).sum := by
  unfold gift
  induction Commodity.all with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, Stock.weightWhere, List.sum_cons, ih]

private theorem gift_amount (G : Instance) (k : Commodity) : (gift G).amount k = (1/2:ℝ) := by
  obtain ⟨s,p⟩ := k
  cases s <;> cases p <;> simp [RealStock.amount,Stock.amount,gift_weight,Commodity.all,viaHub]

private theorem gift_hub (G : Instance) (a : Fin 6) : (gift G).load (fresh (G.nE+6) a) = 1 := by
  simp only [RealStock.load,Stock.load,gift_weight,viaHub_uses_hub]
  change taggedDegree (fun _ => (1/2:ℝ)) a = 1
  have hh := taggedDegree_add (fun _ => (1/2:ℝ)) (fun _ => (1/2:ℝ)) a
  have h₁ : (fun _ : Commodity => (1/2:ℝ)+(1/2:ℝ)) = (fun _ => (1:ℝ)) := by
    funext k; norm_num
  have ht : ∀ a : Fin 6, taggedDegree (fun _ => (1:Nat)) a = 2 := by decide
  rw [h₁] at hh
  have one : taggedDegree (fun _ => (1:ℝ)) a = 2 := by
    simpa [ht] using taggedDegree_natCast (fun _ => 1) a
  linarith

private theorem old_amount {G : Instance} (F : RealStock G) (k : Commodity) :
    (oldStock F).amount k = F.amount k := (old_weight F _).trans (extend_amount F k)

private theorem old_stem {G : Instance} (F : RealStock G) (hq : ∀ k, 2 * F.amount k = (G.demand k : ℝ))
    (hi : IntegralDegrees G) (a : Fin 6) : (oldStock F).load (old (fresh G.nE a)) = stemCap G a := by
  simp only [RealStock.load, Stock.load, old_weight, inside_uses_base]
  change Stock.load (extendStock F) (fresh G.nE a) = _
  rw [extend_load_fresh]
  have hq' : (fun k => Stock.amount F k + Stock.amount F k) = (fun k => (G.demand k : ℝ)) := by
    funext k
    simpa only [two_mul] using hq k
  have hh := congrArg (fun d => taggedDegree d a) hq'
  change taggedDegree (fun k => Stock.amount F k + Stock.amount F k) a = taggedDegree _ a at hh
  rw [taggedDegree_add, taggedDegree_natCast, ← demandDegree_site] at hh
  have hn : 2 * stemCap G a = G.demandDegree (site G a) := by
    have := hi (site G a)
    unfold stemCap
    omega
  have hr : 2 * (stemCap G a : ℝ) = (G.demandDegree (site G a) : ℝ) := by exact_mod_cast hn
  linarith

/-- Extend the original real stock physically and give half a unit to each
of the six two-edge hub paths, meeting all six increased integer quotas. -/
theorem extend_fractional {G : Instance} (odd : ∀ k, G.demand k % 2 = 1)
    (hi : IntegralDegrees G) (hf : FractionallyFeasible G) : (network G).FractionallyFeasible := by
  obtain ⟨F,hn,hq,hc⟩ := hf
  refine ⟨oldStock F ++ gift G, ?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with ho | hg
    · obtain ⟨pw,hpw,rfl⟩ := List.mem_map.mp ho
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hpw
      exact hn y hy
    · exact gift_nonnegative hg
  · intro k
    change Stock.weightWhere _ _ = (quota G k : ℝ)
    rw [wt_append]
    change (oldStock F).amount k + (gift G).amount k = _
    rw [old_amount, gift_amount]
    have hkn : 2 * quota G k = G.demand k + 1 := by
      have := odd k
      unfold quota
      omega
    have hkr : 2 * (quota G k : ℝ) = (G.demand k : ℝ) + 1 := by exact_mod_cast hkn
    linarith [hq k]
  · intro e
    have sum_load (e : Fin (network G).nE) : Stock.load (oldStock F ++ gift G) e =
        Stock.load (oldStock F) e + Stock.load (gift G) e := wt_append _ _ _
    rw [show RealStock.load _ e = _ from sum_load e]
    refine Fin.addCases (motive := fun e =>
      Stock.load (oldStock F) e + Stock.load (gift G) e ≤ ((network G).capacity e : ℝ)) ?_ ?_ e
    · intro e
      have hg : Stock.load (gift G) (old e) = 0 := by
        simp only [Stock.load,gift_weight,viaHub_uses_base,Bool.false_eq_true,if_false]
        simp [Commodity.all]
      change Stock.load (oldStock F) (old e) + Stock.load (gift G) (old e) ≤ _
      rw [hg, add_zero]
      simp only [Stock.load,old_weight,inside_uses_base]
      change Stock.load (extendStock F) e ≤ ((network G).capacity (old e) : ℝ)
      refine Fin.addCases (motive := fun e => Stock.load (extendStock F) e ≤
        ((network G).capacity (old e) : ℝ)) ?_ ?_ e
      · intro x
        simpa only [← old.eq_def, extend_load_old, cap_original] using hc x
      · intro a
        have ht := old_stem F hq hi a
        simpa only [RealStock.load, Stock.load, old_weight, inside_uses_base] using
          (show (oldStock F).load (old (fresh G.nE a)) ≤ ((network G).capacity (old (fresh G.nE a)) : ℝ) by
            rw [ht,cap_stem])
    · intro a
      have hh : Stock.load (oldStock F) (fresh (G.nE+6) a) = 0 := by
        simp only [Stock.load,old_weight,inside_uses_hub,wt_false]
      change Stock.load (oldStock F) (fresh (G.nE+6) a) + (gift G).load (fresh (G.nE+6) a) ≤ _
      rw [hh,gift_hub]
      change 0 + 1 ≤ ((network G).capacity (fresh (G.nE+6) a) : ℝ)
      simp [cap_hub]


private abbrev stemEdge (G : Instance) (a : Fin 6) : Fin (network G).nE := old (fresh G.nE a)
private abbrev hubEdge (G : Instance) (a : Fin 6) : Fin (network G).nE := fresh (G.nE+6) a

private theorem leaf_exit {G : Instance} {a : Fin 6} {e : Fin (network G).nE} {v : Fin (network G).nV}
    (hw : (network G).Joins e (leaf G a) v) :
    (e = stemEdge G a ∧ v = core (G:=G) (site G a)) ∨ (e = hubEdge G a ∧ v = hub G) := by
  revert hw
  refine Fin.addCases (motive := fun e => (network G).Joins e (leaf G a) v →
    (e = stemEdge G a ∧ v = core (G:=G) (site G a)) ∨ (e = hubEdge G a ∧ v = hub G)) ?_ ?_ e
  · intro e
    refine Fin.addCases (motive := fun e => (network G).Joins (old e) (leaf G a) v →
      (old e = stemEdge G a ∧ v = core (G:=G) (site G a)) ∨
      (old e = hubEdge G a ∧ v = hub G)) ?_ ?_ e
    · intro x he
      simp only [← old.eq_def, Instance.Joins,edge_base,edge_old,Prod.mk.injEq,leaf,cast_inj,
        old_ne_fresh,false_and,and_false,or_self] at he
    · intro b he
      simp only [← fresh.eq_def, Instance.Joins,edge_base,edge_fresh,Prod.mk.injEq,leaf,cast_inj,
        old_ne_fresh,false_and,false_or,fresh_inj] at he
      obtain ⟨hv,rfl⟩ := he
      exact Or.inl ⟨rfl,hv.symm⟩
  · intro b he
    simp only [← fresh.eq_def, Instance.Joins,edge_hub,Prod.mk.injEq,leaf,hub,cast_inj,
      Ne.symm (cast_ne_hub _),and_false,or_false,fresh_inj] at he
    obtain ⟨rfl, hv⟩ := he
    exact Or.inr ⟨rfl,hv.symm⟩

private theorem joins_symm {G : Instance} {e u v} (h : G.Joins e u v) : G.Joins e v u :=
  h.symm

private theorem enter {G : Instance} {a : Fin 6} {u} {xs}
    (h : (network G).WalksTo u xs (leaf G a)) (hn : u ≠ leaf G a) :
    stemEdge G a ∈ xs.map Prod.fst ∨ hubEdge G a ∈ xs.map Prod.fst := by
  induction xs generalizing u with
  | nil => exact False.elim (hn h)
  | cons step xs ih =>
    obtain ⟨e,w⟩ := step
    obtain ⟨he,ht⟩ := h
    by_cases hx : w = leaf G a
    · subst w
      rcases leaf_exit (joins_symm he) with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp
    · rcases ih ht hx with hh | hh
      · exact Or.inl (List.mem_cons_of_mem _ hh)
      · exact Or.inr (List.mem_cons_of_mem _ hh)

private theorem at_endpoint {G : Instance} (p : Route (network G)) (a : Fin 6) (he : inc p.commodity a) :
    p.uses (stemEdge G a) = true ∨ p.uses (hubEdge G a) = true := by
  have hne : leaf G (startTag p.commodity) ≠ leaf G (endTag p.commodity) :=
    fun hh => ends_distinct _ (fresh_inj.mp (Fin.castSucc_injective _ hh))
  simp only [inc,decide_eq_true_eq] at he
  simp only [Route.uses,List.contains_iff_mem]
  rcases he with rfl | rfl
  · have hw := p.walksTo
    cases hx : p.steps with
    | nil => rw [hx] at hw; exact False.elim (hne hw)
    | cons entry xs =>
      obtain ⟨e,w⟩ := entry
      rw [hx] at hw
      rcases leaf_exit (G:=G) (a:=startTag _) hw.1 with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp
  · exact enter p.walksTo hne

private def extra {G : Instance} (a : Fin 6) (p : Route (network G)) : Bool :=
  !inc p.commodity a && p.uses (hubEdge G a)

private theorem cover {G : Instance} (F : NatStock (network G)) (a : Fin 6) :
    Stock.weightWhere F (fun p => inc p.commodity a) + Stock.weightWhere F (extra a) ≤
      F.load (stemEdge G a) + F.load (hubEdge G a) := by
  induction F with
  | nil => exact Nat.le_refl 0
  | cons entry xs ih =>
    obtain ⟨p,w⟩ := entry
    change _ + _ ≤ Stock.weightWhere ((p,w)::xs) _ + Stock.weightWhere ((p,w)::xs) _
    simp only [Stock.weightWhere,extra]
    have hc := at_endpoint p a
    change _ ≤ Stock.weightWhere xs _ + Stock.weightWhere xs _ at ih
    by_cases hh : inc p.commodity a = true <;> by_cases hs : p.uses (stemEdge G a) = true <;>
      by_cases hu : p.uses (hubEdge G a) = true <;> simp [hh,hs,hu] at hc ⊢ <;> omega

private theorem wt_mem_le {G : Instance} (F : NatStock G) (test : Route G → Bool) {x}
    (hx : x ∈ F) (ht : test x.1) : x.2 ≤ Stock.weightWhere F test := by
  induction F with
  | nil => simp at hx
  | cons entry xs ih =>
    obtain ⟨p,w⟩ := entry
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hm
    · simp [Stock.weightWhere,ht]
    · have := ih hm
      simp only [Stock.weightWhere]
      omega

/-- All six hub spokes are saturated in any half-integral solution of the wrapper.
A positive path can use only the spokes of its own true endpoints. -/
theorem saturated_hub {G : Instance} (odd : ∀ k, G.demand k % 2 = 1) (F : NatStock (network G))
    (hq : ∀ k, F.amount k = 2 * quota G k) (hc : ∀ e, F.load e ≤ 2 * (network G).capacity e)
    (a : Fin 6) :
    F.load (hubEdge G a) = 2 ∧
    ∀ x ∈ F, 0 < x.2 → x.1.uses (hubEdge G a) → inc x.1.commodity a := by
  have hd := cover F a
  have hq' : Stock.amount F = fun k => 2 * quota G k := funext hq
  rw [load_on_stem, hq',taggedDegree_double,degree_quota odd] at hd
  have hs := hc (stemEdge G a)
  have hh := hc (hubEdge G a)
  rw [cap_stem] at hs
  rw [cap_hub] at hh
  refine ⟨by omega,?_⟩
  intro x hx hw hu
  cases ht : inc x.1.commodity a with
  | true => rfl
  | false =>
    have hz := wt_mem_le F (extra a) hx (by simp [extra,ht,hu])
    omega


private theorem target_mem {H : Instance} {xs} {u v} (hw : H.WalksTo u xs v) :
    v ∈ u :: xs.map Prod.snd := by
  induction xs generalizing u with
  | nil => exact List.mem_singleton.mpr hw.symm
  | cons entry xs ih =>
    obtain ⟨_,w⟩ := entry
    exact List.mem_cons_of_mem _ (ih (u:=w) hw.2)

private theorem closed_nil {H : Instance} {xs} {u} (hw : H.WalksTo u xs u)
    (hn : (u :: xs.map Prod.snd).Nodup) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons entry xs =>
    exact False.elim ((List.nodup_cons.mp hn).1 (target_mem hw.2))

private theorem hub_exit {G : Instance} {e v} (he : (network G).Joins e (hub G) v) :
    ∃ a, e = hubEdge G a ∧ v = leaf G a := by
  revert he
  refine Fin.addCases (motive := fun e => (network G).Joins e (hub G) v →
    ∃ a, e = hubEdge G a ∧ v = leaf G a) ?_ ?_ e
  · intro x hx
    simp only [← old.eq_def,Instance.Joins,edge_base,Prod.mk.injEq] at hx
    rcases hx with ⟨h,_⟩ | ⟨_,h⟩ <;> exact False.elim (cast_ne_hub _ h)
  · intro b hx
    simp only [← fresh.eq_def,Instance.Joins,edge_hub,Prod.mk.injEq] at hx
    rcases hx with ⟨h,_⟩ | ⟨h,_⟩
    · exact False.elim (cast_ne_hub _ h)
    · exact ⟨b,rfl,h.symm⟩

private theorem base_join {G : Instance} {x : Fin (G.nE+6)} {u : Fin (G.nV+6)} {v}
    (he : (network G).Joins (old x) u.castSucc v) :
    ∃ w : Fin (G.nV+6), v = w.castSucc ∧ (attach G).Joins x u w := by
  simp only [Instance.Joins,edge_base,Prod.mk.injEq] at he
  rcases he with ⟨h,j⟩ | ⟨j,h⟩
  · exact ⟨_,j.symm,Or.inl (Prod.ext (Fin.castSucc_injective _ h) rfl)⟩
  · exact ⟨_,j.symm,Or.inr (Prod.ext rfl (Fin.castSucc_injective _ h))⟩

private theorem stays_inside {G : Instance} {s t : Fin 6} {v : Fin (G.nV+6)} {xs}
    (hw : (network G).WalksTo v.castSucc xs (leaf G t))
    (hn : (v.castSucc :: xs.map Prod.snd).Nodup)
    (hsource : leaf G s ∉ v.castSucc :: xs.map Prod.snd)
    (hh : ∀ a, hubEdge G a ∈ xs.map Prod.fst → a = s ∨ a = t) :
    ∃ ys, (attach G).WalksTo v ys (fresh G.nV t) ∧ xs = ys.map baseStep := by
  induction xs generalizing v with
  | nil =>
    change v.castSucc = (fresh G.nV t).castSucc at hw
    exact ⟨[],Fin.castSucc_injective _ hw,rfl⟩
  | cons entry xs ih =>
    obtain ⟨e,w⟩ := entry
    obtain ⟨he,ht⟩ := hw
    have hpath := (List.nodup_cons.mp hn).2
    have hs : leaf G s ∉ w :: xs.map Prod.snd := fun hm => hsource (List.mem_cons_of_mem _ hm)
    have htail : ∀ a, hubEdge G a ∈ xs.map Prod.fst → a=s ∨ a=t :=
      fun a hm => hh a (List.mem_cons_of_mem _ hm)
    revert he
    revert hh
    refine Fin.addCases (motive := fun e => (∀ a, hubEdge G a ∈ ((e,w)::xs).map Prod.fst → a=s ∨ a=t) →
      (network G).Joins e v.castSucc w →
      ∃ ys, (attach G).WalksTo v ys (fresh G.nV t) ∧ (e,w)::xs = ys.map baseStep) ?_ ?_ e
    · intro x _ he
      obtain ⟨w',rfl,hjoin⟩ := base_join he
      obtain ⟨ys,hwalk,rfl⟩ := ih ht hpath hs htail
      exact ⟨(x,w')::ys,⟨hjoin,hwalk⟩,rfl⟩
    · intro a hh he
      change (network G).Joins (hubEdge G a) v.castSucc w at he
      have own := hh a List.mem_cons_self
      simp only [hubEdge,Instance.Joins,edge_hub,Prod.mk.injEq] at he
      rcases he with ⟨hv,hw'⟩ | ⟨_,hv⟩
      · rcases own with rfl | rfl
        · exact False.elim (hsource (List.mem_cons.mpr (Or.inl hv)))
        · have hm := target_mem ht
          exact False.elim ((List.nodup_cons.mp hn).1 (hv ▸ hm))
      · exact False.elim (cast_ne_hub _ hv.symm)

private theorem classify {G : Instance} (p : Route (network G))
    (own : ∀ a, p.uses (hubEdge G a) → inc p.commodity a) :
    (∃ q : Route G, inside (extend q) = p) ∨ viaHub G p.commodity = p := by
  obtain ⟨k,xs,hw,hn⟩ := p
  have hne : leaf G (startTag k) ≠ leaf G (endTag k) :=
    fun he => ends_distinct _ (fresh_inj.mp (Fin.castSucc_injective _ he))
  cases xs with
  | nil => exact False.elim (hne hw)
  | cons entry xs =>
    obtain ⟨e,w⟩ := entry
    obtain ⟨he,ht⟩ := hw
    have hall (a) (hm : hubEdge G a ∈ ((e,w)::xs).map Prod.fst) :
        a = startTag k ∨ a = endTag k := by
      have ha := own a (List.contains_iff_mem.mpr hm)
      simp only [inc,decide_eq_true_eq] at ha
      exact ha.imp Eq.symm Eq.symm
    rcases leaf_exit (G:=G) (a:=startTag k) he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · obtain ⟨ys,hwalk,hxs⟩ := stays_inside (s:=startTag k) (t:=endTag k) ht
        (List.nodup_cons.mp hn).2 (List.nodup_cons.mp hn).1
        (fun a hm => hall a (List.mem_cons_of_mem _ hm))
      subst xs
      let baseSteps : List (Fin (G.nE+6) × Fin (G.nV+6)) :=
        (fresh G.nE (startTag k),old (site G (startTag k))) :: ys
      have hbase : (attach G).WalksTo ((attach G).source k) baseSteps ((attach G).target k) :=
        ⟨Or.inr (by simp),hwalk⟩
      have hn' : (((attach G).source k :: baseSteps.map Prod.snd).map Fin.castSucc).Nodup := by
        simpa [baseSteps,baseStep,List.map_map,Function.comp_def,Instance.source,network,attach,
          leaf,core,startTag] using hn
      let r : Route (attach G) := ⟨k,baseSteps,hbase,List.Nodup.of_map _ hn'⟩
      obtain ⟨q,hq⟩ := extend_surjective r
      exact Or.inl ⟨q, (congrArg inside hq).trans rfl⟩
    · cases xs with
      | nil => exact False.elim (cast_ne_hub _ (Eq.symm ht))
      | cons x ys =>
        obtain ⟨e',v⟩ := x
        obtain ⟨a,rfl,rfl⟩ := hub_exit (e:=e') ht.1
        have ho := hall a (by simp)
        rcases ho with rfl | rfl
        · exact False.elim ((List.nodup_cons.mp hn).1 (List.mem_cons_of_mem _ List.mem_cons_self))
        · have hempty := closed_nil (H:=network G) (u:=leaf G (endTag k)) (xs:=ys) ht.2 (List.nodup_cons.mp (List.nodup_cons.mp hn).2).2
          subst ys
          right
          rfl


/-- Partition a stock of nonnegative multiplicities by its physical component.
Zero-weight entries can be discarded and each old path keeps its multiplicity. -/
private theorem partition_stock {G : Instance} (F : NatStock (network G))
    (own : ∀ x ∈ F, 0 < x.2 → ∀ a, x.1.uses (hubEdge G a) → inc x.1.commodity a) :
    ∃ N : NatStock G, ∃ H : NatStock (network G),
      (∀ x ∈ H, viaHub G x.1.commodity = x.1) ∧ ∀ test : Route (network G) → Bool,
      Stock.weightWhere F test = Stock.weightWhere N (fun p => test (inside (extend p))) +
        Stock.weightWhere H test := by
  induction F with
  | nil => exact ⟨[],[],by simp,fun _ => rfl⟩
  | cons x rest ih =>
    obtain ⟨p,w⟩ := x
    obtain ⟨N,H,hh,hs⟩ := ih (fun x hm => own x (List.mem_cons_of_mem _ hm))
    by_cases hw : w = 0
    · exact ⟨N,H,hh,fun test => by simp [Stock.weightWhere,hw,hs]⟩
    · have hown := own (p,w) List.mem_cons_self (Nat.pos_of_ne_zero hw)
      rcases classify p hown with ⟨q,rfl⟩ | hv
      · exact ⟨(q,w)::N,H,hh,fun test => by simp only [Stock.weightWhere,hs,Nat.add_assoc]⟩
      · refine ⟨N,(p,w)::H,?_,?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | he
          · exact hv
          · exact hh _ he
        · intro test
          simp only [Stock.weightWhere,hs]
          omega

private theorem nat_weight_congr {G : Instance} (F : NatStock G) {P Q : Route G → Bool}
    (h : ∀ x ∈ F, P x.1 = Q x.1) : Stock.weightWhere F P = Stock.weightWhere F Q := by
  induction F with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨p,w⟩ := entry
    simp only [Stock.weightWhere,h (p,w) List.mem_cons_self,ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem nat_false {G : Instance} (F : NatStock G) :
    Stock.weightWhere F (fun _ => false) = 0 := by
  induction F with
  | nil => rfl
  | cons entry rest ih => obtain ⟨_,_⟩ := entry; simp [Stock.weightWhere,ih]

/-- Each of the two triangles at the hub has three saturated spokes, each
carrying two half-units. The three hub paths each carry exactly one half-unit. -/
private theorem hub_amounts (d : Commodity → Nat) (hd : ∀ a, taggedDegree d a = 2)
    (k : Commodity) : d k = 1 := by
  obtain ⟨s,p⟩ := k
  have h0 := hd (tag s 0)
  have h1 := hd (tag s 1)
  have h2 := hd (tag s 2)
  cases s <;> cases p <;>
    simp (config := {decide := true}) [taggedDegree,Commodity.all] at h0 h1 h2 <;> omega

/-- Remove the hub portion of an arbitrary feasible half-grid stock. Its six
pair amounts are forced; the remaining original paths meet the old half-odd
quotas on exactly the same half grid. -/
theorem project_half {G : Instance} (odd : ∀ k, G.demand k % 2 = 1)
    (h : (network G).HalfIntegrallyFeasible) : HalfIntegrallyFeasible G := by
  obtain ⟨F,hq,hc⟩ := h
  have hsat := saturated_hub odd F hq hc
  obtain ⟨N,H,hh,hs⟩ := partition_stock F (fun x hm hp a => (hsat a).2 x hm hp)
  have hhub (a : Fin 6) : taggedDegree (Stock.amount H) a = 2 := by
    have hsplit := hs (fun p => p.uses (hubEdge G a))
    simp only [hubEdge,inside_uses_hub,nat_false,Nat.zero_add] at hsplit
    have hh' : Stock.weightWhere H (fun p => p.uses (hubEdge G a)) =
        Stock.weightWhere H (fun p => inc p.commodity a) := by
      apply nat_weight_congr
      intro x hx
      calc
        _ = (viaHub G x.1.commodity).uses (hubEdge G a) := by rw [hh x hx]
        _ = _ := viaHub_uses_hub _ _ _
    rw [← load_on_stem,← hh',← hsplit]
    exact (hsat a).1
  refine ⟨N,?_,?_⟩
  · intro k
    have hsplit := hs (fun p => decide (p.commodity = k))
    change F.amount k = N.amount k + H.amount k at hsplit
    rw [show H.amount k = 1 from hub_amounts _ hhub k,hq k] at hsplit
    change 2 * quota G k = _ at hsplit
    have hko := odd k
    unfold quota at hsplit
    omega
  · intro e
    have hsplit := hs (fun p => p.uses (old (old e)))
    simp only [inside_uses_base,extend_uses_old] at hsplit
    have hcap := hc (old (old e))
    rw [cap_original] at hcap
    change F.load (old (old e)) = N.load e + _ at hsplit
    omega

/-- The enlarged half-quota induction and the original integer-demand statement
are equivalent at the original half-grid resolution. -/
theorem existence_iff_original : Existence ↔ DoubleTriangleExistence := by
  refine ⟨original_of_enlarged, fun h => Enlarged.existence_iff.mpr ⟨h,?_⟩⟩
  intro G ho hi he hf
  exact project_half ho (h (network G) (jointEuler ho he) (extend_fractional ho hi hf))

end Multiflow.Enlarged.Wrapper

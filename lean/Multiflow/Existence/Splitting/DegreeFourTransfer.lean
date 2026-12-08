import Multiflow.Existence.Splitting.UnitSplit
import Multiflow.Existence.Splitting.UnitCopies

/-! Transfer true route stocks through connected incidence gadgets in unit supply graphs. -/
namespace Multiflow.DegreeFour

/-- Undirected reachability in the physical edges satisfying `allowed`. -/
inductive Reach {V E : Type*} (edge : E → V × V) (allowed : E → Prop) : V → V → Prop where
  | refl (v : V) : Reach edge allowed v v
  | edge (e : E) (h : allowed e) : Reach edge allowed (edge e).1 (edge e).2
  | symm {v w} (h : Reach edge allowed v w) : Reach edge allowed w v
  | trans {u v w} (h : Reach edge allowed u v) (k : Reach edge allowed v w) : Reach edge allowed u w

namespace Reach

theorem mono {V E : Type*} {edge : E → V × V} {P Q : E → Prop}
    (h : ∀ e, P e → Q e) {u v} (r : Reach edge P u v) : Reach edge Q u v := by
  induction r with
  | refl _ => exact .refl _
  | edge e he => exact .edge e (h e he)
  | symm _ ih => exact ih.symm
  | trans _ _ i j => exact i.trans j

theorem map {V E W F : Type*} {g : E → V × V} {k : F → W × W} {P : E → Prop} {Q : F → Prop}
    (vmap : V → W) (emap : E → F)
    (hend : ∀ e, k (emap e) = (vmap (g e).1,vmap (g e).2))
    (hok : ∀ e, P e → Q (emap e)) {u v} (r : Reach g P u v) :
    Reach k Q (vmap u) (vmap v) := by
  induction r with
  | refl _ => exact .refl _
  | edge e he =>
    have h := Reach.edge (edge:=k) (emap e) (hok e he)
    simpa only [hend] using h
  | symm _ ih => exact ih.symm
  | trans _ _ i j => exact i.trans j

private theorem append_walk {G : Instance} {u w v : Fin G.nV} {a b}
    (ha : G.WalksTo u a w) (hb : G.WalksTo w b v) : G.WalksTo u (a ++ b) v := by
  induction a generalizing u with
  | nil => change u = w at ha; exact ha ▸ hb
  | cons st rest ih => rcases st with ⟨_,_⟩; exact ⟨ha.1,ih ha.2⟩

private def HasWalk (G : Instance) (P : Fin G.nE → Prop) (u v : Fin G.nV) :=
  ∃ s, G.WalksTo u s v ∧ ∀ e ∈ s.map Prod.fst, P e

private theorem both {G : Instance} {P : Fin G.nE → Prop} {u v w}
    (h : HasWalk G P u v) (k : HasWalk G P v w) : HasWalk G P u w := by
  obtain ⟨s,hs,ho⟩ := h
  obtain ⟨t,ht,hp⟩ := k
  refine ⟨s++t,append_walk hs ht,?_⟩
  intro e he
  rw [List.map_append,List.mem_append] at he
  exact he.elim (ho e) (hp e)

theorem to_walk {G : Instance} {P : Fin G.nE → Prop} {u v} (r : Reach G.edge P u v) :
    ∃ s, G.WalksTo u s v ∧ ∀ e ∈ s.map Prod.fst, P e := by
  suffices HasWalk G P u v ∧ HasWalk G P v u from this.1
  induction r with
  | refl x => constructor <;> exact ⟨[],rfl,by simp⟩
  | edge e h =>
    exact ⟨⟨[(e,(G.edge e).2)],⟨Or.inl (Prod.ext rfl rfl),rfl⟩,by simpa using h⟩,
      ⟨[(e,(G.edge e).1)],⟨Or.inr (Prod.ext rfl rfl),rfl⟩,by simpa using h⟩⟩
  | symm _ ih => exact ih.symm
  | trans _ _ h k => exact ⟨both h.1 k.1, both k.2 h.2⟩

end Reach

def endpoint {G : Instance} (e : Fin G.nE) (b : Bool) : Fin G.nV :=
  if b then (G.edge e).2 else (G.edge e).1

/-- Local tests on a replacement graph. The external edge is unique per old
edge. An internal wire is owned by one old edge, or unused for route lifting. -/
structure Wiring (G H : Instance) where
  anchor : Fin G.nE → Bool → Fin H.nV
  owner : Fin H.nE → Option (Fin G.nE)
  external : Fin G.nE → Fin H.nE
  down : Fin H.nV → Fin G.nV
  pin : ∀ s i, down (H.terminal s i) = G.terminal s i
  quotas : H.demand = G.demand
  external_cap : ∀ e, H.capacity (external e) = G.capacity e
  owner_cap : ∀ f e, owner f = some e → G.capacity e ≤ H.capacity f
  across : ∀ e, Reach H.edge (fun f => owner f = some e) (anchor e false) (anchor e true)
  contact : ∀ e b j c, endpoint e b = endpoint j c →
    Reach H.edge (fun f => owner f = some e ∨ owner f = some j) (anchor e b) (anchor j c)
  start : ∀ s i e b, G.terminal s i = endpoint e b →
    Reach H.edge (fun f => owner f = some e) (H.terminal s i) (anchor e b)
  collapsed : ∀ f, down (H.edge f).1 = down (H.edge f).2 ∨
    ∃ e, external e = f ∧ G.Joins e (down (H.edge f).1) (down (H.edge f).2)

private theorem joins_ends {G : Instance} {e u v} (h : G.Joins e u v) :
    ∃ b c, endpoint e b = u ∧ endpoint e c = v ∧ c = !b := by
  rcases h with h | h
  · exact ⟨false,true,by simp [endpoint,h],by simp [endpoint,h],rfl⟩
  · exact ⟨true,false,by simp [endpoint,h],by simp [endpoint,h],rfl⟩

/-- The old walk through a succession of incidence gadgets. The only wires
available in this construction are owned by the edges actually used. -/
private theorem through {G H : Instance} (D : Wiring G H) {v u : Fin G.nV} {xs}
    (s : Bool) (i : Fin 3) (ht : v=G.terminal s i) (e : Fin G.nE) (b : Bool)
    (head : endpoint e b = u) (w : G.WalksTo u xs v) :
    Reach H.edge (fun f => ∃ j, D.owner f = some j ∧ j ∈ e :: xs.map Prod.fst)
      (D.anchor e b) (H.terminal s i) := by
  induction xs generalizing u e b with
  | nil =>
    change u=v at w
    have hs := D.start s i e b (ht.symm.trans (w.symm.trans head.symm))
    exact (hs.mono (fun _ h => ⟨e,h,List.mem_cons_self⟩)).symm
  | cons step rest ih =>
    obtain ⟨j,next⟩ := step
    obtain ⟨hj,hw⟩ := w
    obtain ⟨c,d,hc,hd,rfl⟩ := joins_ends hj
    have hmeet := D.contact e b j c (head.trans hc.symm)
    have hcross : Reach H.edge (fun f => D.owner f = some j) (D.anchor j c) (D.anchor j (!c)) := by
      cases c
      · exact D.across j
      · exact (D.across j).symm
    have hrest := ih j (!c) hd hw
    refine (hmeet.mono ?_).trans ((hcross.mono ?_).trans (hrest.mono ?_))
    · intro f hf
      rcases hf with h|h
      · exact ⟨e,h,List.mem_cons_self⟩
      · exact ⟨j,h,List.mem_cons_of_mem _ List.mem_cons_self⟩
    · intro f hf; exact ⟨j,hf,List.mem_cons_of_mem _ List.mem_cons_self⟩
    · rintro f ⟨x,hx,hm⟩
      exact ⟨x,hx,List.mem_cons_of_mem _ hm⟩

private theorem lift_reach {G H : Instance} (D : Wiring G H) (p : Route G) :
    Reach H.edge (fun f => ∃ j, D.owner f = some j ∧ p.uses j) (H.source p.commodity) (H.target p.commodity) := by
  obtain ⟨k,xs,hw,hn⟩ := p
  cases xs with
  | nil =>
    change G.source k = G.target k at hw
    have hi := (G.terminal_injective hw).2
    obtain ⟨s,p⟩ := k
    cases p <;> simp [Pair.left,Pair.right] at hi
  | cons step xs =>
    obtain ⟨e,v⟩ := step
    obtain ⟨he,hr⟩ := hw
    obtain ⟨b,c,hb,hc,rfl⟩ := joins_ends he
    have hs := D.start k.side k.pair.left e b hb.symm
    have hcross : Reach H.edge (fun f => D.owner f = some e) (D.anchor e b) (D.anchor e (!b)) := by
      cases b
      · exact D.across e
      · exact (D.across e).symm
    have ht := through D k.side k.pair.right rfl e (!b) hc hr
    refine (hs.mono ?_).trans ((hcross.mono ?_).trans (ht.mono ?_))
    · intro f hf; exact ⟨e,hf,List.contains_iff_mem.mpr List.mem_cons_self⟩
    · intro f hf; exact ⟨e,hf,List.contains_iff_mem.mpr List.mem_cons_self⟩
    · rintro f ⟨j,hj,hm⟩; exact ⟨j,hj,List.contains_iff_mem.mpr hm⟩

private theorem down_reach {G H : Instance} (D : Wiring G H) {v u} {xs}
    (hw : H.WalksTo u xs v) : Reach G.edge (fun e => D.external e ∈ xs.map Prod.fst)
      (D.down u) (D.down v) := by
  induction xs generalizing u with
  | nil => change u=v at hw; subst u; exact .refl _
  | cons step xs ih =>
    obtain ⟨f,w⟩ := step
    obtain ⟨hf,ht⟩ := hw
    have r : Reach G.edge (fun e => D.external e = f) (D.down (H.edge f).1) (D.down (H.edge f).2) := by
      rcases D.collapsed f with h|⟨e,he,hj⟩
      · rw [h]; exact .refl _
      · have hh := Reach.edge (edge:=G.edge) (allowed:=fun e => D.external e=f) e he
        rcases hj with hj|hj
        · simpa only [hj] using hh
        · simpa only [hj] using hh.symm
    have left : Reach G.edge (fun e => D.external e = f) (D.down u) (D.down w) := by
      rcases hf with hf|hf
      · simpa only [hf] using r
      · simpa only [hf] using r.symm
    exact (left.mono (fun e he => List.mem_cons.mpr (Or.inl he))).trans
      ((ih ht).mono (fun _ he => List.mem_cons_of_mem _ he))


/-- A prior graph's terminal pair quotas and one original supporting edge
bound each new physical wire. Unused wires may have no owner. -/
structure Transport (G H : Instance) where
  owner : Fin H.nE → Option (Fin G.nE)
  quota : H.demand = G.demand
  budget : ∀ f e, owner f = some e → G.capacity e ≤ H.capacity f
  lift : ∀ p : Route G, ∃ q : Route H, q.commodity = p.commodity ∧
    ∀ f, q.uses f → ∃ e, owner f = some e ∧ p.uses e

theorem route_of_reach {G : Instance} (k : Commodity) (P : Fin G.nE → Prop)
    (r : Reach G.edge P (G.source k) (G.target k)) :
    ∃ q : Route G, q.commodity = k ∧ ∀ f, q.uses f → P f := by
  obtain ⟨xs,hw,ha⟩ := r.to_walk
  obtain ⟨ys,hn,hd,ho⟩ := UnitSplit.simple_walk_on xs hw ha
  exact ⟨⟨k,ys,hn,hd⟩,rfl,fun f h => ho f (List.contains_iff_mem.mp h)⟩

private def forward {G H : Instance} (D : Wiring G H) : Transport G H :=
  ⟨D.owner,D.quotas,D.owner_cap,fun p => route_of_reach _ _ (lift_reach D p)⟩

private def backward {G H : Instance} (D : Wiring G H) : Transport H G where
  owner e := some (D.external e)
  quota := D.quotas.symm
  budget e _ h := by cases h; exact (D.external_cap e).le
  lift p := by
    have r := down_reach D p.walksTo
    change Reach G.edge _ (D.down (H.terminal _ _)) (D.down (H.terminal _ _)) at r
    rw [D.pin,D.pin] at r
    obtain ⟨q,hq,hm⟩ := route_of_reach p.commodity _ r
    exact ⟨q,hq,fun f hf => ⟨_,rfl,List.contains_iff_mem.mpr (hm f hf)⟩⟩

private theorem weight_mono {G : Instance} {W : Type} [AddCommMonoid W] [PartialOrder W]
    [IsOrderedAddMonoid W] (F : Stock G W) (hn : ∀ x ∈ F, 0 ≤ x.2) {P Q : Route G → Bool}
    (h : ∀ p, P p → Q p) : Stock.weightWhere F P ≤ Stock.weightWhere F Q := by
  induction F with
  | nil => exact le_rfl
  | cons x xs ih =>
    obtain ⟨p,w⟩ := x
    have hw : 0 ≤ w := hn (p,w) List.mem_cons_self
    have ht := ih (fun x hx => hn x (List.mem_cons_of_mem _ hx))
    apply add_le_add _ ht
    cases hp : P p
    · cases hq : Q p <;> simp [hw]
    · simp [h p hp]

private theorem weight_false {G : Instance} {W : Type} [AddCommMonoid W] (F : Stock G W) :
    Stock.weightWhere F (fun _ => false) = 0 := by
  induction F with
  | nil => rfl
  | cons x xs ih => obtain ⟨_,_⟩ := x; simp [Stock.weightWhere,ih]

private theorem Transport.stock {G H : Instance} (t : Transport G H) {W : Type}
    [AddCommMonoid W] [PartialOrder W] [IsOrderedAddMonoid W] (b : Nat → W)
    (hb : Monotone b) (hzero : ∀ n, 0 ≤ b n) (F : Stock G W)
    (hn : ∀ x ∈ F, 0 ≤ x.2) (hc : ∀ e, Stock.load F e ≤ b (G.capacity e)) :
    ∃ N : Stock H W, (∀ x ∈ N, 0 ≤ x.2) ∧ (∀ k, Stock.amount N k = Stock.amount F k) ∧
      ∀ f, Stock.load N f ≤ b (H.capacity f) := by
  classical
  let route (p : Route G) := (t.lift p).choose
  let N := F.map fun x => (route x.1,x.2)
  have tr (P : Route H → Bool) :
      Stock.weightWhere N P = Stock.weightWhere F (fun p => P (route p)) :=
    Stock.weightWhere_map F route id rfl (fun _ _ => rfl) P
  have hd (p) : (route p).commodity = p.commodity := (t.lift p).choose_spec.1
  have hu (p f) := (t.lift p).choose_spec.2 f
  refine ⟨N,?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact hn y hy
  · intro k
    simp only [Stock.amount,tr,hd]
  · intro f
    rw [Stock.load,tr]
    cases h : t.owner f with
    | none =>
      apply (weight_mono F hn (Q:=fun _ => false) ?_).trans
      · simpa [weight_false] using hzero (H.capacity f)
      · intro p hp; obtain ⟨i,hi,_⟩ := hu p f hp; simp [h] at hi
    | some e =>
      refine (weight_mono F hn (Q:=fun p => p.uses e) ?_).trans ((hc e).trans (hb (t.budget f e h)))
      intro p hp
      obtain ⟨i,hi,ht⟩ := hu p f hp
      rw [h] at hi
      obtain rfl := Option.some.inj hi
      exact ht

private theorem Transport.real {G H : Instance} (t : Transport G H) (h : G.FractionallyFeasible) :
    H.FractionallyFeasible := by
  obtain ⟨F,hn,hq,hc⟩ := h
  obtain ⟨N,hh,ha,hl⟩ := t.stock (fun n => (n:ℝ)) (fun _ _ v => Nat.cast_le.mpr v)
    (fun _ => Nat.cast_nonneg _) F hn hc
  exact ⟨N,hh,fun k => (ha k).trans (by rw [t.quota]; exact hq k),hl⟩

private theorem Transport.half {G H : Instance} (t : Transport G H) (h : G.HalfIntegrallyFeasible) :
    H.HalfIntegrallyFeasible := by
  obtain ⟨F,hq,hc⟩ := h
  obtain ⟨N,_,ha,hl⟩ := t.stock (fun n => 2*n) (fun _ _ => Nat.mul_le_mul_left 2)
    (fun _ => Nat.zero_le _) F (fun _ _ => Nat.zero_le _) hc
  exact ⟨N,fun k => (ha k).trans (by rw [t.quota]; exact hq k),hl⟩

theorem Transport.enlarged_real {G H : Instance} (t : Transport G H) (h : Enlarged.FractionallyFeasible G) :
    Enlarged.FractionallyFeasible H := by
  obtain ⟨F,hn,hq,hc⟩ := h
  obtain ⟨N,hh,ha,hl⟩ := t.stock (fun n => (n:ℝ)) (fun _ _ v => Nat.cast_le.mpr v)
    (fun _ => Nat.cast_nonneg _) F hn hc
  exact ⟨N,hh,fun k => (congrArg (2*·) (ha k)).trans (by rw [t.quota]; exact hq k),hl⟩

theorem Transport.enlarged_half {G H : Instance} (t : Transport G H) (h : Enlarged.HalfIntegrallyFeasible G) :
    Enlarged.HalfIntegrallyFeasible H := by
  obtain ⟨F,hq,hc⟩ := h
  obtain ⟨N,_,ha,hl⟩ := t.stock (fun n => 2*n) (fun _ _ => Nat.mul_le_mul_left 2)
    (fun _ => Nat.zero_le _) F (fun _ _ => Nat.zero_le _) hc
  exact ⟨N,fun k => (ha k).trans (by rw [t.quota]; exact hq k),hl⟩

theorem Wiring.feasibility {G H : Instance} (D : Wiring G H) :
    (H.FractionallyFeasible ↔ G.FractionallyFeasible) ∧
    (H.HalfIntegrallyFeasible ↔ G.HalfIntegrallyFeasible) ∧
    (Enlarged.FractionallyFeasible H ↔ Enlarged.FractionallyFeasible G) ∧
    (Enlarged.HalfIntegrallyFeasible H ↔ Enlarged.HalfIntegrallyFeasible G) :=
  ⟨⟨(backward D).real,(forward D).real⟩,⟨(backward D).half,(forward D).half⟩,
   ⟨(backward D).enlarged_real,(forward D).enlarged_real⟩,
   ⟨(backward D).enlarged_half,(forward D).enlarged_half⟩⟩

end Multiflow.DegreeFour

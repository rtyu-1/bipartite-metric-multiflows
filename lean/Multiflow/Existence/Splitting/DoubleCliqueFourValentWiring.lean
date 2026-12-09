import Multiflow.Existence.Splitting.DegreeFourSwitch
import Multiflow.Model.Networks.DoubleCliqueModel

/-! Physical reachability through a replacement of ordinary vertices.
The two directions track original edge owners before any walk is simplified. -/

namespace Multiflow.DoubleClique.FourValent

open Multiflow.DegreeFour (Reach)
variable {n m : ℕ}

private theorem append_walk {G : Network n m} {u w v : Fin G.nV} {a b}
    (ha : G.WalksTo u a w) (hb : G.WalksTo w b v) : G.WalksTo u (a ++ b) v := by
  induction a generalizing u with
  | nil => change u = w at ha; exact ha ▸ hb
  | cons st rest ih => rcases st with ⟨_,_⟩; exact ⟨ha.1,ih ha.2⟩

private def HasWalk (G : Network n m) (P : Fin G.nE → Prop) (u v : Fin G.nV) :=
  ∃ s, G.WalksTo u s v ∧ ∀ e ∈ s.map Prod.fst, P e

private theorem both {G : Network n m} {P : Fin G.nE → Prop} {u v w}
    (h : HasWalk G P u v) (k : HasWalk G P v w) : HasWalk G P u w := by
  obtain ⟨s,hs,ho⟩ := h
  obtain ⟨t,ht,hp⟩ := k
  refine ⟨s++t,append_walk hs ht,?_⟩
  intro e he
  rw [List.map_append,List.mem_append] at he
  exact he.elim (ho e) (hp e)

theorem to_walk {G : Network n m} {P : Fin G.nE → Prop} {u v} (r : Reach G.edge P u v) :
    ∃ s, G.WalksTo u s v ∧ ∀ e ∈ s.map Prod.fst, P e := by
  suffices HasWalk G P u v ∧ HasWalk G P v u from this.1
  induction r with
  | refl x => constructor <;> exact ⟨[],rfl,by simp⟩
  | edge e h =>
    exact ⟨⟨[(e,(G.edge e).2)],⟨Or.inl (Prod.ext rfl rfl),rfl⟩,by simpa using h⟩,
      ⟨[(e,(G.edge e).1)],⟨Or.inr (Prod.ext rfl rfl),rfl⟩,by simpa using h⟩⟩
  | symm _ ih => exact ih.symm
  | trans _ _ h k => exact ⟨both h.1 k.1, both k.2 h.2⟩
def endpoint {G : Network n m} (e : Fin G.nE) (b : Bool) : Fin G.nV :=
  if b then (G.edge e).2 else (G.edge e).1

/-- Local tests on a replacement graph. The external edge is unique per old
edge. An internal wire is owned by one old edge, or unused for route lifting. -/
structure Wiring (G H : Network n m) (c : Fin G.nE → ℕ) (d : Fin H.nE → ℕ) where
  anchor : Fin G.nE → Bool → Fin H.nV
  owner : Fin H.nE → Option (Fin G.nE)
  external : Fin G.nE → Fin H.nE
  down : Fin H.nV → Fin G.nV
  pin : ∀ s, down (H.terminal s) = G.terminal s
  external_cap : ∀ e, d (external e) = c e
  owner_cap : ∀ f e, owner f = some e → c e ≤ d f
  across : ∀ e, Reach H.edge (fun f => owner f = some e) (anchor e false) (anchor e true)
  contact : ∀ e b j c, endpoint e b = endpoint j c →
    Reach H.edge (fun f => owner f = some e ∨ owner f = some j) (anchor e b) (anchor j c)
  start : ∀ s e b, G.terminal s = endpoint e b →
    Reach H.edge (fun f => owner f = some e) (H.terminal s) (anchor e b)
  collapsed : ∀ f, down (H.edge f).1 = down (H.edge f).2 ∨
    ∃ e, external e = f ∧ G.Joins e (down (H.edge f).1) (down (H.edge f).2)

private theorem joins_ends {G : Network n m} {e u v} (h : G.Joins e u v) :
    ∃ b c, endpoint e b = u ∧ endpoint e c = v ∧ c = !b := by
  rcases h with h | h
  · exact ⟨false,true,by simp [endpoint,h],by simp [endpoint,h],rfl⟩
  · exact ⟨true,false,by simp [endpoint,h],by simp [endpoint,h],rfl⟩

/-- The old walk through a succession of incidence gadgets. The only wires
available in this construction are owned by the edges actually used. -/
private theorem through {G H : Network n m} {c : Fin G.nE → ℕ} {d : Fin H.nE → ℕ} (D : Wiring G H c d) {v u : Fin G.nV} {xs}
    (s : Terminal n m) (ht : v=G.terminal s) (e : Fin G.nE) (b : Bool)
    (head : endpoint e b = u) (w : G.WalksTo u xs v) :
    Reach H.edge (fun f => ∃ j, D.owner f = some j ∧ j ∈ e :: xs.map Prod.fst)
      (D.anchor e b) (H.terminal s) := by
  induction xs generalizing u e b with
  | nil =>
    change u=v at w
    have hs := D.start s e b (ht.symm.trans (w.symm.trans head.symm))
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

theorem lift_reach {G H : Network n m} {c : Fin G.nE → ℕ} {d : Fin H.nE → ℕ} (D : Wiring G H c d) (p : Route G) :
    Reach H.edge (fun f => ∃ j, D.owner f = some j ∧ p.uses j) (H.terminal p.src) (H.terminal p.dst) := by
  obtain ⟨src,dst,ne,xs,hw,_,_⟩ := p
  cases xs with
  | nil =>
    exact (ne (G.terminal_injective hw)).elim
  | cons step xs =>
    obtain ⟨e,v⟩ := step
    obtain ⟨he,hr⟩ := hw
    obtain ⟨b,c,hb,hc,rfl⟩ := joins_ends he
    have hs := D.start src e b hb.symm
    have hcross : Reach H.edge (fun f => D.owner f = some e) (D.anchor e b) (D.anchor e (!b)) := by
      cases b
      · exact D.across e
      · exact (D.across e).symm
    have ht := through D dst rfl e (!b) hc hr
    refine (hs.mono ?_).trans ((hcross.mono ?_).trans (ht.mono ?_))
    · intro f hf; exact ⟨e,hf,List.contains_iff_mem.mpr List.mem_cons_self⟩
    · intro f hf; exact ⟨e,hf,List.contains_iff_mem.mpr List.mem_cons_self⟩
    · rintro f ⟨j,hj,hm⟩; exact ⟨j,hj,List.contains_iff_mem.mpr hm⟩

theorem down_reach {G H : Network n m} {c : Fin G.nE → ℕ} {d : Fin H.nE → ℕ} (D : Wiring G H c d) {v u} {xs}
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



end Multiflow.DoubleClique.FourValent


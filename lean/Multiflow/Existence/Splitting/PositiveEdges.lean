import Multiflow.Model.Networks.Enlarged
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Nodup

/-! Delete every zero-capacity edge. Edge identities on the retained graph
index exactly the positive-capacity edges of the original multigraph. -/
namespace Multiflow.PositiveEdges

noncomputable section

abbrev Kept (G : Instance) := {e : Fin G.nE // 0 < G.capacity e}
private def enum (G : Instance) := Fintype.equivFin (Kept G)
def old (G : Instance) (i : Fin (Fintype.card (Kept G))) : Fin G.nE := ((enum G).symm i).val

def graph (G : Instance) : Instance :=
  { G with nE := Fintype.card (Kept G)
           edge := fun i => G.edge (old G i)
           capacity := fun i => G.capacity (old G i) }

theorem positive (G : Instance) (i : Fin (graph G).nE) : 0 < (graph G).capacity i :=
  ((enum G).symm i).property

private theorem old_injective (G : Instance) : Function.Injective (old G) :=
  fun _ _ h => (enum G).symm.injective (Subtype.ext h)

private theorem old_surj {G : Instance} {e : Fin G.nE} (he : 0 < G.capacity e) :
    ∃ i, old G i = e :=
  ⟨enum G ⟨e,he⟩, congrArg Subtype.val ((enum G).symm_apply_apply ⟨e,he⟩)⟩

/-- Reindexing over positive edge IDs preserves any charge vanishing at zero capacity. -/
theorem sum_old (G : Instance) (f : Fin G.nE → Nat)
    (zero : ∀ e, G.capacity e = 0 → f e = 0) :
    ∑ i : Fin (graph G).nE, f (old G i) = ∑ e, f e := by
  calc
    _ = ∑ i : Kept G, f i.val := (enum G).symm.sum_comp (fun i => f i.val)
    _ = ∑ e ∈ Finset.univ.filter (fun e => 0 < G.capacity e), f e :=
      (Finset.sum_subtype _ (by simp) f).symm
    _ = _ := by
      apply Finset.sum_filter_of_ne
      intro e _ hn
      by_contra! hz
      exact hn (zero e (by omega))

theorem supplyDegree (G : Instance) (v : Fin G.nV) : (graph G).supplyDegree v = G.supplyDegree v := by
  let fee (e : Fin G.nE) :=
    (if (G.edge e).1 = v then G.capacity e else 0) +
    (if (G.edge e).2 = v then G.capacity e else 0)
  unfold Instance.supplyDegree
  rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange,
      ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
  change (∑ i, fee (old G i)) = ∑ e, fee e
  exact sum_old G fee (fun e he => by simp [fee,he])

theorem euler_iff (G : Instance) : (graph G).JointEuler ↔ G.JointEuler := by
  unfold Instance.JointEuler
  simp only [supplyDegree]
  rfl

private def embedSteps {G : Instance} (s : List (Fin (graph G).nE × Fin G.nV)) :=
  s.map fun x => (old G x.1,x.2)

private theorem vertices {G : Instance} (s : List (Fin (graph G).nE × Fin G.nV)) :
    (embedSteps s).map Prod.snd = s.map Prod.snd := by simp [embedSteps,List.map_map]

private theorem walks {G : Instance} {u v : Fin G.nV} (s : List (Fin (graph G).nE × Fin G.nV)) :
    G.WalksTo u (embedSteps s) v ↔ (graph G).WalksTo u s v := by
  induction s generalizing u with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨e,w⟩
    exact and_congr Iff.rfl ih

def embed {G : Instance} (p : Route (graph G)) : Route G where
  commodity := p.commodity
  steps := embedSteps p.steps
  walksTo := (walks _).mpr p.walksTo
  simple := by rw [vertices]; exact p.simple

private theorem edge_mem {G : Instance} (p : Route (graph G)) (e : Fin G.nE) :
    (embed p).uses e = true ↔ ∃ i, p.uses i = true ∧ old G i = e := by
  simp only [Route.uses,embed,embedSteps,List.contains_iff_mem,List.map_map,Function.comp_def,List.mem_map]
  constructor
  · rintro ⟨x,hx,he⟩; exact ⟨_,⟨x,hx,rfl⟩,he⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,he⟩; exact ⟨x,hx,he⟩

private theorem uses_old {G : Instance} (p : Route (graph G)) (i) :
    (embed p).uses (old G i) = p.uses i := by
  apply Bool.eq_iff_iff.mpr
  rw [edge_mem]
  exact ⟨fun ⟨j, hj, eq⟩ => (old_injective G eq) ▸ hj, fun h => ⟨i,h,rfl⟩⟩

private theorem no_zero {G : Instance} (p : Route (graph G)) {e} (hz : G.capacity e = 0) :
    (embed p).uses e = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨i,_,rfl⟩ := (edge_mem p e).mp h
  have hp : 0 < G.capacity (old G i) := positive G i
  omega

private theorem lift_steps {G : Instance} (s : List (Fin G.nE × Fin G.nV))
    (good : ∀ e ∈ s.map Prod.fst, 0 < G.capacity e) :
    ∃ t, embedSteps (G := G) t = s := by
  induction s with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    rcases x with ⟨e,w⟩
    obtain ⟨i,hi⟩ := old_surj (good e (.head _))
    obtain ⟨t,ht⟩ := ih (fun f hf => good _ (.tail _ hf))
    exact ⟨(i,w)::t, by change (old G i,w) :: embedSteps t = _; rw [hi,ht]⟩

private theorem lift_route {G : Instance} (p : Route G)
    (good : ∀ e, p.uses e = true → 0 < G.capacity e) : ∃ r, embed r = p := by
  rcases p with ⟨k,s,w,ns⟩
  obtain ⟨t,ht⟩ := lift_steps s (fun e he => good e (List.contains_iff_mem.mpr he))
  subst s
  have nd : ((graph G).source k :: t.map Prod.snd).Nodup := by rw [vertices] at ns; exact ns
  exact ⟨⟨k,t,(walks _).mp w,nd⟩,rfl⟩

private theorem weight_zero {G : Instance} {W : Type} [AddZeroClass W] (F : Stock G W) :
    Stock.weightWhere F (fun _ => false) = 0 := by
  induction F with
  | nil => rfl
  | cons x xs ih => rcases x with ⟨p,w⟩; simp [Stock.weightWhere,ih]

private theorem extract_stock {G : Instance} {W : Type} [AddZeroClass W] (F : Stock G W)
    (ok : ∀ x ∈ F, x.2 ≠ 0 → ∃ r, embed r = x.1) :
    ∃ S : Stock (graph G) W, (∀ test : Route G → Bool,
        Stock.weightWhere S (fun r => test (embed r)) = Stock.weightWhere F test) ∧
      ∀ y ∈ S, ∃ x ∈ F, y.2 = x.2 := by
  classical
  induction F with
  | nil => exact ⟨[],fun _ => rfl,by simp⟩
  | cons t ts ih =>
    rcases t with ⟨p,w⟩
    obtain ⟨S, hsum, mem⟩ := ih (fun x hx => ok _ (.tail _ hx))
    by_cases hw : w = 0
    · refine ⟨S, ?_, ?_⟩
      · intro test; rw [hsum]; simp [Stock.weightWhere,hw]
      · intro y hy; obtain ⟨x,hx,h⟩ := mem y hy; exact ⟨x,.tail _ hx,h⟩
    · obtain ⟨r,he⟩ := ok (p,w) (.head _) hw
      refine ⟨(r,w)::S, ?_, ?_⟩
      · intro test; simp only [Stock.weightWhere,he,hsum]
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | h
        · exact ⟨(p,w),.head _,rfl⟩
        · obtain ⟨x,hx,hxw⟩ := mem y h; exact ⟨x,.tail _ hx,hxw⟩

variable {W : Type} [AddCommMonoid W] [PartialOrder W] [IsOrderedAddMonoid W]

private theorem weight_nonneg {G : Instance} (F : Stock G W) (test : Route G → Bool)
    (pos : ∀ x ∈ F, 0 ≤ x.2) : 0 ≤ Stock.weightWhere F test := by
  induction F with
  | nil => exact le_rfl
  | cons t ts ih =>
    rcases t with ⟨p,w⟩
    exact add_nonneg (by split <;> first | exact pos _ (.head _) | exact le_rfl)
      (ih (fun x hx => pos x (.tail _ hx)))

private theorem entry_le {G : Instance} (F : Stock G W) (test : Route G → Bool)
    (pos : ∀ x ∈ F, 0 ≤ x.2) (x : Route G × W) (hx : x ∈ F) (keep : test x.1 = true) :
    x.2 ≤ Stock.weightWhere F test := by
  induction F with
  | nil => simp at hx
  | cons t ts ih =>
    rcases t with ⟨r,w⟩
    have tailPos := fun y (hy : y ∈ ts) => pos y (.tail _ hy)
    change x.2 ≤ (if test r then w else 0) + Stock.weightWhere ts test
    rcases List.mem_cons.mp hx with rfl | later
    · simp only [keep,if_true]
      exact le_add_of_nonneg_right (weight_nonneg ts test tailPos)
    · apply (ih tailPos later).trans
      apply le_add_of_nonneg_left
      split <;> first | exact pos (r,w) (.head _) | exact le_rfl

/-- Allows an arbitrary per-commodity predicate and arbitrary budget in the
weight type, so original and enlarged scales use the same transport proof. -/
def Routable (G : Instance) (quota : Commodity → W → Prop) (budget : Nat → W) : Prop :=
  ∃ F : Stock G W, (∀ x ∈ F, 0 ≤ x.2) ∧ (∀ k, quota k (Stock.amount F k)) ∧
    ∀ e, Stock.load F e ≤ budget (G.capacity e)

theorem routable_iff (G : Instance) (quota : Commodity → W → Prop) (budget : Nat → W)
    (zero : budget 0 = 0) : Routable (graph G) quota budget ↔ Routable G quota budget := by
  constructor
  · rintro ⟨S,pos,qa,ca⟩
    let F := S.map (fun rw => (embed rw.1,rw.2))
    have measure (test : Route G → Bool) :
        Stock.weightWhere F test = Stock.weightWhere S (fun p => test (embed p)) :=
      Stock.weightWhere_map S embed id rfl (fun _ _ => rfl) test
    refine ⟨F,?_,fun k => ?_, fun e => ?_⟩
    · intro x hx; obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
      exact pos t ht
    · unfold Stock.amount
      rw [measure]
      exact qa k
    · unfold Stock.load
      rw [measure]
      by_cases hp : 0 < G.capacity e
      · obtain ⟨i,rfl⟩ := old_surj hp
        simp only [uses_old]
        exact ca i
      · have hz : G.capacity e = 0 := by omega
        simp only [no_zero _ hz,weight_zero,hz,zero,le_refl]
  · rintro ⟨F,pos,qa,ca⟩
    have ok (x) (hx : x ∈ F) (nz : x.2 ≠ 0) : ∃ r, embed r = x.1 := by
      apply lift_route
      intro e he
      by_contra! h
      have hz : G.capacity e = 0 := by omega
      have bound := (entry_le F (fun r => r.uses e) pos x hx he).trans (ca e)
      simp only [hz,zero] at bound
      exact nz (le_antisymm bound (pos x hx))
    obtain ⟨S,hs,hm⟩ := extract_stock F ok
    refine ⟨S,?_,fun k => ?_,fun e => ?_⟩
    · intro y hy; obtain ⟨x,hx,h⟩ := hm y hy
      rw [h]; exact pos x hx
    · have h := hs (fun r => decide (r.commodity = k))
      change Stock.amount S k = Stock.amount F k at h
      rw [h]; exact qa k
    · have h := hs (fun r => r.uses (old G e))
      simp only [uses_old] at h
      exact h.le.trans (ca _)

private theorem nat_routable (G : Instance) (q : Commodity → Nat → Prop) (b : Nat → Nat) :
    Routable G q b ↔ ∃ F : NatStock G, (∀ k, q k (F.amount k)) ∧ ∀ e, F.load e ≤ b (G.capacity e) :=
  ⟨fun ⟨F,_,h,hh⟩ => ⟨F,h,hh⟩, fun ⟨F,h,hh⟩ => ⟨F,fun _ _ => Nat.zero_le _,h,hh⟩⟩

theorem fractional_iff (G : Instance) : (graph G).FractionallyFeasible ↔ G.FractionallyFeasible :=
  routable_iff G (fun k (w : ℝ) => w = (G.demand k : ℝ)) (fun c => (c : ℝ)) Nat.cast_zero

theorem half_iff (G : Instance) : (graph G).HalfIntegrallyFeasible ↔ G.HalfIntegrallyFeasible := by
  let q := fun k w => w = 2 * G.demand k
  let b := fun c : Nat => 2*c
  exact (nat_routable (graph G) q b).symm.trans
    ((routable_iff G q b rfl).trans (nat_routable G q b))

/-- Positive-edge normal form for the original double-triangle existence statement. -/
theorem exists_positive (G : Instance) : ∃ H : Instance, (∀ e, 0 < H.capacity e) ∧
    (H.JointEuler ↔ G.JointEuler) ∧ (H.FractionallyFeasible ↔ G.FractionallyFeasible) ∧
    (H.HalfIntegrallyFeasible ↔ G.HalfIntegrallyFeasible) :=
  ⟨graph G, positive G, euler_iff G, fractional_iff G, half_iff G⟩

theorem enlarged_euler_iff (G : Instance) : Enlarged.JointEuler (graph G) ↔ Enlarged.JointEuler G := by
  unfold Enlarged.JointEuler; simp only [supplyDegree]; rfl

theorem enlarged_fractional_iff (G : Instance) :
    Enlarged.FractionallyFeasible (graph G) ↔ Enlarged.FractionallyFeasible G :=
  routable_iff G (fun k (w : ℝ) => 2*w = (G.demand k : ℝ)) (fun c => (c : ℝ)) Nat.cast_zero

theorem enlarged_half_iff (G : Instance) :
    Enlarged.HalfIntegrallyFeasible (graph G) ↔ Enlarged.HalfIntegrallyFeasible G := by
  let q := fun k w => w = G.demand k
  let b := fun c : Nat => 2*c
  exact (nat_routable (graph G) q b).symm.trans
    ((routable_iff G q b rfl).trans (nat_routable G q b))

theorem exists_positive_enlarged (G : Instance) : ∃ H : Instance, (∀ e, 0 < H.capacity e) ∧
    (Enlarged.IntegralDegrees H ↔ Enlarged.IntegralDegrees G) ∧
    (Enlarged.JointEuler H ↔ Enlarged.JointEuler G) ∧
    (Enlarged.FractionallyFeasible H ↔ Enlarged.FractionallyFeasible G) ∧
    (Enlarged.HalfIntegrallyFeasible H ↔ Enlarged.HalfIntegrallyFeasible G) :=
  ⟨graph G, positive G, Iff.rfl, enlarged_euler_iff G, enlarged_fractional_iff G, enlarged_half_iff G⟩

end
end Multiflow.PositiveEdges

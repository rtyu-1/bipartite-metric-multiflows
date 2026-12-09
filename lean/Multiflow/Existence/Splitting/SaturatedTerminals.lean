import Multiflow.Model.Duality.GammaDuality
import Multiflow.Model.Networks.Enlarged

/-! # Saturated terminal degrees and direct true edges

`G.demand` stores doubled quotas. An equality between twice the incident
supply capacity and the incident demand numerator forces saturation of
every incident edge and prohibits positive transit through that terminal.
-/
namespace Multiflow.SaturatedTerminals

def hit {α : Type*} [DecidableEq α] (v a : α) : Nat := if a = v then 1 else 0

def incidences (G : Instance) (v : Fin G.nV) (e : Fin G.nE) : Nat :=
  hit v (G.edge e).1 + hit v (G.edge e).2

def endpoints (G : Instance) (v : Fin G.nV) (k : Commodity) : Nat :=
  hit v (G.source k) + hit v (G.target k)

/-- Count occurrences strictly between the initial and final vertices. -/
def interior {G : Instance} (v : Fin G.nV) : List (Fin G.nE × Fin G.nV) → Nat
  | [] | [_] => 0
  | (_,w) :: next :: rest => hit v w + interior v (next :: rest)

theorem walk_charge {G : Instance} (v : Fin G.nV) {a b : Fin G.nV}
    (steps : List (Fin G.nE × Fin G.nV)) (hw : G.WalksTo a steps b) (nonempty : steps ≠ []) :
    (steps.map (fun e => incidences G v e.1)).sum =
      hit v a + hit v b + 2 * interior v steps := by
  induction steps generalizing a with
  | nil => contradiction
  | cons pw rest ih =>
    rcases pw with ⟨e,w⟩
    obtain ⟨joins,tail⟩ := hw
    have he : incidences G v e = hit v a + hit v w := by
      rcases joins with eq | eq <;> simp [incidences,eq,Nat.add_comm]
    cases rest with
    | nil => change w = b at tail; simp [he,tail,interior]
    | cons t ts =>
      have hh := ih tail (List.cons_ne_nil _ _)
      simp only [List.map_cons, List.sum_cons, he, interior]
      simp only [List.map_cons, List.sum_cons] at hh
      omega

theorem route_charge {G : Instance} (v : Fin G.nV) (p : Route G) :
    (∑ e, if p.uses e then incidences G v e else 0) =
      endpoints G v p.commodity + 2 * interior v p.steps := by
  have ne : p.steps ≠ [] := by
    intro empty
    have h := p.walksTo
    rw [empty] at h
    have ends := (G.terminal_injective h).2
    have neq (q : Pair) : q.left ≠ q.right := by cases q <;> decide
    exact neq _ ends
  have support : Finset.univ.filter (fun e => p.uses e = true) = (p.steps.map Prod.fst).toFinset := by
    ext e; simp [Route.uses, List.contains_iff_mem]
  rw [← Finset.sum_filter, support, List.sum_toFinset _ (Gamma.edges_nodup _ p.walksTo p.simple)]
  simpa [endpoints,List.map_map,Function.comp_def] using walk_charge v _ p.walksTo ne

theorem supply_charge (G : Instance) (v : Fin G.nV) :
    ∑ e, G.capacity e * incidences G v e = G.supplyDegree v := by
  unfold Instance.supplyDegree
  rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
  apply Finset.sum_congr rfl
  intro e _
  simp [incidences,hit,Nat.mul_add,mul_ite]

theorem demand_charge (G : Instance) (v : Fin G.nV) :
    (Commodity.all.map (fun k => G.demand k * endpoints G v k)).sum = G.demandDegree v := by
  unfold Instance.demandDegree
  congr 1
  apply List.map_congr_left
  intro k _
  simp [endpoints,hit,Nat.mul_add,mul_ite]

theorem path_exchange {G : Instance} (v : Fin G.nV) (F : RealStock G) :
    ∑ e, F.load e * (incidences G v e : ℝ) =
    (F.map (fun x => x.2 * ((endpoints G v x.1.commodity + 2 * interior v x.1.steps : Nat) : ℝ))).sum := by
  induction F with
  | nil => simp [RealStock.load,Stock.load,Stock.weightWhere]
  | cons pw tail ih =>
    rcases pw with ⟨p,w⟩
    have head e : RealStock.load ((p,w)::tail) e = (if p.uses e then w else 0) + RealStock.load tail e := rfl
    simp only [head,add_mul,Finset.sum_add_distrib,ih,List.map_cons,List.sum_cons]
    congr 1
    rw [← route_charge, Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    split <;> simp

theorem endpoint_exchange {G : Instance} (v : Fin G.nV) (F : RealStock G) :
    (Commodity.all.map (fun k => F.amount k * (endpoints G v k : ℝ))).sum =
      (F.map (fun x => x.2 * (endpoints G v x.1.commodity : ℝ))).sum := by
  induction F with
  | nil => simp [Commodity.all,RealStock.amount,Stock.amount,Stock.weightWhere]
  | cons pw tail ih =>
    rcases pw with ⟨p,w⟩
    have head k : RealStock.amount ((p,w)::tail) k =
        (if p.commodity = k then w else 0) + RealStock.amount tail k := by
      simp [RealStock.amount,Stock.amount,Stock.weightWhere]
    simp only [head,add_mul,List.sum_map_add,ih,List.map_cons,List.sum_cons]
    congr 1
    rcases eq : p.commodity with ⟨b,k⟩
    cases b <;> cases k <;> simp [Commodity.all]

theorem cast_sum {α : Type*} (l : List α) (d : α → Nat) :
    ((l.map d).sum : ℝ) = (l.map (fun x => (d x : ℝ))).sum := by
  induction l <;> simp [*]

theorem sum_ge_entry {α : Type*} (l : List α) (g : α → ℝ)
    (nn : ∀ x ∈ l, 0 ≤ g x) :
    0 ≤ (l.map g).sum ∧ ∀ x ∈ l, g x ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons y tail ih =>
    have nt := ih (fun x hx => nn x (List.mem_cons_of_mem _ hx))
    have ny := nn y (by simp)
    constructor
    · exact add_nonneg ny nt.1
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | mem
      · exact le_add_of_nonneg_right nt.1
      · exact (nt.2 _ mem).trans (le_add_of_nonneg_left ny)

/-- Equality of incident supply and demand degrees, in either weight
scale, forces all edge slacks and all positive transit contributions
at that vertex to vanish separately. -/
theorem saturation {G : Instance} (v : Fin G.nV) (full : 2 * G.supplyDegree v = G.demandDegree v)
    (F : RealStock G) (scale : ℝ) (nn : ∀ x ∈ F, 0 ≤ x.2)
    (quota : ∀ k, F.amount k = scale * G.demand k)
    (capacity : ∀ e, F.load e ≤ (2*scale) * G.capacity e) :
    (∀ e, 0 < incidences G v e → F.load e = (2*scale) * G.capacity e) ∧
    (∀ x ∈ F, 0 < x.2 → interior v x.1.steps = 0) := by
  let slack (e : Fin G.nE) := ((2*scale) * G.capacity e - F.load e) * (incidences G v e : ℝ)
  let detour (x : Route G × ℝ) := x.2 * (2 * (interior v x.1.steps : ℝ))
  have ss : ∀ e, 0 ≤ slack e := fun e => mul_nonneg (sub_nonneg.mpr (capacity e)) (Nat.cast_nonneg _)
  have ds := sum_ge_entry F detour
    (fun x hx => mul_nonneg (nn x hx) (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
  have zero : (∑ e, slack e) + (F.map detour).sum = 0 := by
    have tot : ∑ e, ((2*scale) * G.capacity e) * (incidences G v e : ℝ) =
        2*scale * (G.supplyDegree v : ℝ) := by
      simp only [mul_assoc,← Nat.cast_mul,← Finset.mul_sum,← Nat.cast_sum,supply_charge]
    have dem := endpoint_exchange v F
    simp only [quota,mul_assoc,← Nat.cast_mul,List.sum_map_mul_left,← cast_sum,demand_charge] at dem
    have split : (F.map (fun x => x.2 * ((endpoints G v x.1.commodity + 2 * interior v x.1.steps : Nat) : ℝ))).sum =
        (F.map (fun x => x.2 * (endpoints G v x.1.commodity : ℝ))).sum + (F.map detour).sum := by
      simp [detour,Nat.cast_add,Nat.cast_mul,mul_add,List.sum_map_add]
    have total : (2:ℝ) * G.supplyDegree v = G.demandDegree v := by exact_mod_cast full
    simp only [slack,sub_mul,Finset.sum_sub_distrib,tot,path_exchange,split,← dem]
    rw [← total]
    ring
  constructor
  · intro e hi
    have se := Finset.single_le_sum (fun e _ => ss e) (Finset.mem_univ e)
    have eq : slack e = 0 := by linarith only [ss e, se, ds.1, zero]
    have iz : (incidences G v e : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hi)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right iz)).symm
  · intro x mem pos
    have nz := Finset.sum_nonneg (s := Finset.univ) (fun e _ => ss e)
    have eq : detour x = 0 := by
      have nx : 0 ≤ detour x := mul_nonneg (nn x mem) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      linarith only [nx,ds.2 x mem,nz,zero]
    have z := (mul_eq_zero.mp (show x.2 * (2 * (interior v x.1.steps : ℝ)) = 0 from eq)).resolve_left (ne_of_gt pos)
    exact_mod_cast ((mul_eq_zero.mp z).resolve_left (by norm_num : (2:ℝ) ≠ 0))

theorem saturation_real {G : Instance} (v : Fin G.nV) (full : 2 * G.supplyDegree v = G.demandDegree v)
    (F : RealStock G) (nn : ∀ x ∈ F, 0 ≤ x.2) (quota : ∀ k, 2 * F.amount k = (G.demand k : ℝ))
    (capacity : ∀ e, F.load e ≤ (G.capacity e : ℝ)) :
    (∀ e, 0 < incidences G v e → F.load e = (G.capacity e : ℝ)) ∧
    (∀ x ∈ F, 0 < x.2 → interior v x.1.steps = 0) := by
  simpa using saturation v full F (1/2) nn
    (fun k => by linarith only [quota k]) (fun e => by simpa using capacity e)

/-- The same statement for integer counts of half-units. -/
theorem saturation_half {G : Instance} (v : Fin G.nV) (full : 2 * G.supplyDegree v = G.demandDegree v)
    (F : NatStock G) (quota : ∀ k, F.amount k = G.demand k) (capacity : ∀ e, F.load e ≤ 2 * G.capacity e) :
    (∀ e, 0 < incidences G v e → F.load e = 2 * G.capacity e) ∧
    (∀ x ∈ F, 0 < x.2 → interior v x.1.steps = 0) := by
  let R : RealStock G := F.map (fun x => (x.1,(x.2 : ℝ)))
  have sums (keep : Route G → Bool) : Stock.weightWhere R keep = ((Stock.weightWhere F keep : Nat) : ℝ) :=
    Stock.weightWhere_map F id (fun n : Nat => (n : ℝ)) Nat.cast_zero
      (fun _ _ => Nat.cast_add _ _) keep
  have nn : ∀ x ∈ R, 0 ≤ x.2 := by
    intro x hx
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hx
    exact Nat.cast_nonneg _
  have hq (k) : R.amount k = 1 * (G.demand k : ℝ) := by
    rw [one_mul,← quota k]
    exact sums _
  have hc (e) : R.load e ≤ 2 * (1:ℝ) * G.capacity e := by
    rw [show R.load e = (F.load e : ℝ) from sums _,mul_one]
    exact_mod_cast capacity e
  obtain ⟨ed,paths⟩ := saturation v full R 1 nn hq hc
  constructor
  · intro e hi
    have hh := ed e hi
    rw [show R.load e = (F.load e : ℝ) from sums _,mul_one] at hh
    exact_mod_cast hh
  · intro x hx pos
    exact paths (x.1,(x.2 : ℝ)) (List.mem_map.mpr ⟨x,hx,rfl⟩) ((Nat.cast_pos.mpr pos) : 0 < (x.2 : ℝ))

theorem visited_endpoint {G : Instance} {a b v : Fin G.nV}
    (xs : List (Fin G.nE × Fin G.nV)) (hw : G.WalksTo a xs b)
    (visited : v ∈ a :: xs.map Prod.snd) (noTransit : interior v xs = 0) : v = a ∨ v = b := by
  induction xs generalizing a with
  | nil => exact Or.inl (by simpa using visited)
  | cons step rest ih =>
    rcases step with ⟨e,w⟩
    rcases List.mem_cons.mp visited with ha | hz
    · exact Or.inl ha
    cases rest with
    | nil => exact Or.inr ((show v = w by simpa using hz).trans hw.2)
    | cons j js =>
      simp only [interior,Nat.add_eq_zero_iff] at noTransit
      rcases ih hw.2 hz noTransit.2 with ha | hb
      · simp [hit,ha] at noTransit
      · exact Or.inr hb

theorem target_in_nonempty {G : Instance} {a b : Fin G.nV}
    (xs : List (Fin G.nE × Fin G.nV)) (hw : G.WalksTo a xs b) (ne : xs ≠ []) :
    b ∈ xs.map Prod.snd := by
  induction xs generalizing a with
  | nil => contradiction
  | cons t rest ih =>
    cases rest with
    | nil => have eq : t.2 = b := hw.2; simp [eq]
    | cons j js => exact List.mem_cons_of_mem _ (ih hw.2 (List.cons_ne_nil _ _))

private theorem direct_step {G : Instance} {a b : Fin G.nV} {e : Fin G.nE} (edge : G.Joins e a b)
    (steps : List (Fin G.nE × Fin G.nV)) (hw : G.WalksTo a steps b)
    (nd : (a :: steps.map Prod.snd).Nodup) (used : e ∈ steps.map Prod.fst) :
    steps = [(e,b)] := by
  cases steps with
  | nil => simp at used
  | cons t rest =>
    rcases t with ⟨j,w⟩
    obtain ⟨now,tail⟩ := hw
    obtain ⟨fresh,simpleRest⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp used with rfl | he
    · have eq : w = b := by
        rcases edge with ed | ed <;> rcases now with hs | hs <;> rw [ed] at hs <;>
          obtain ⟨h₁,h₂⟩ := Prod.mk.inj hs <;> simp_all
      subst w
      by_cases re : rest = []
      · simp [re]
      · exact False.elim ((List.nodup_cons.mp simpleRest).1 (target_in_nonempty rest tail re))
    · have ⟨hu,hv⟩ := Reductions.endpoints_visited rest tail he
      rcases edge with ed | ed
      · exact False.elim (fresh (by simpa [ed] using hu))
      · exact False.elim (fresh (by simpa [ed] using hv))

/-- A route that uses a direct edge between two nontransit vertices is exactly
that one physical edge, even when parallel edges are present. -/
theorem forced_direct {G : Instance} {u v : Fin G.nV} (uv : u ≠ v) {e : Fin G.nE}
    (edge : G.Joins e u v) (p : Route G) (used : p.uses e = true)
    (hu : interior u p.steps = 0) (hv : interior v p.steps = 0) :
    G.Joins e (G.source p.commodity) (G.target p.commodity) ∧
    p.steps = [(e,G.target p.commodity)] := by
  have mem := List.contains_iff_mem.mp used
  obtain ⟨x,y⟩ := Reductions.endpoints_visited p.steps p.walksTo mem
  have verts : u ∈ G.source p.commodity :: p.steps.map Prod.snd ∧
      v ∈ G.source p.commodity :: p.steps.map Prod.snd := by
    rcases edge with h | h
    · exact ⟨by simpa [h] using x,by simpa [h] using y⟩
    · exact ⟨by simpa [h] using y,by simpa [h] using x⟩
  have direct : G.Joins e (G.source p.commodity) (G.target p.commodity) := by
    rcases visited_endpoint p.steps p.walksTo verts.1 hu with x | x <;>
      rcases visited_endpoint p.steps p.walksTo verts.2 hv with y | y
    · exact False.elim (uv (x.trans y.symm))
    · simpa [x,y] using edge
    · simpa [x,y,Instance.Joins,or_comm] using edge
    · exact False.elim (uv (x.trans y.symm))
  exact ⟨direct, direct_step direct _ p.walksTo p.simple mem⟩

theorem positive_use {G : Instance} (F : RealStock G) (e : Fin G.nE) (h : 0 < F.load e) :
    ∃ x ∈ F, 0 < x.2 ∧ x.1.uses e = true := by
  induction F with
  | nil => simp [RealStock.load,Stock.load,Stock.weightWhere] at h
  | cons x tail ih =>
    change 0 < (if x.1.uses e then x.2 else 0) + RealStock.load tail e at h
    by_cases pos : 0 < RealStock.load tail e
    · obtain ⟨y,hy,more⟩ := ih pos
      exact ⟨y,List.mem_cons_of_mem _ hy,more⟩
    · by_cases used : x.1.uses e = true
      · simp only [used,if_true] at h
        exact ⟨x,by simp,by linarith,used⟩
      · simp [used,pos] at h

theorem meets_first {G : Instance} {u v : Fin G.nV} {e : Fin G.nE}
    (edge : G.Joins e u v) : 0 < incidences G u e := by
  rcases edge with h | h <;> simp [incidences,hit,h]

/-- A positive-capacity edge joining two distinct saturated true terminals
must itself realize one of the six prescribed same-color commodities. A
cross-color direct edge of positive capacity is therefore infeasible. -/
theorem direct_same_colour {G : Instance} {b c : Bool} {i j : Fin 3} {e : Fin G.nE}
    (different : G.terminal b i ≠ G.terminal c j) (edge : G.Joins e (G.terminal b i) (G.terminal c j))
    (hu : 2 * G.supplyDegree (G.terminal b i) = G.demandDegree (G.terminal b i))
    (hv : 2 * G.supplyDegree (G.terminal c j) = G.demandDegree (G.terminal c j))
    (cap : 0 < G.capacity e) (feasible : Enlarged.FractionallyFeasible G) : b = c := by
  obtain ⟨F, nn, quotas, loads⟩ := feasible
  obtain ⟨sat,nu⟩ := saturation_real _ hu F nn quotas loads
  have nv := (saturation_real _ hv F nn quotas loads).2
  have actual : F.load e = (G.capacity e : ℝ) := sat e (meets_first edge)
  obtain ⟨x,mem,pos,use⟩ := positive_use F e (actual ▸ (by exact_mod_cast cap))
  have direct := (forced_direct different edge x.1 use (nu _ mem pos) (nv _ mem pos)).1
  rcases edge with h | h <;> rcases direct with d | d <;> rw [h] at d <;>
    obtain ⟨hs,ht⟩ := Prod.mk.inj d <;>
    first | exact (G.terminal_injective hs).1.trans (G.terminal_injective ht).1.symm
          | exact (G.terminal_injective ht).1.trans (G.terminal_injective hs).1.symm

end Multiflow.SaturatedTerminals

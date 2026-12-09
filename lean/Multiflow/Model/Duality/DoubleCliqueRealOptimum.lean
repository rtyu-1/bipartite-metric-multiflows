import Multiflow.Existence.Reassembly.DoubleCliqueRealSewing
import Multiflow.Algorithm.FlowAssembly.DoubleCliqueMatchedOptimum
import Multiflow.Existence.Splitting.DoubleCliqueUnitPacket
import Multiflow.Results.Fractionality.DoubleCliqueScaling
import Multiflow.Algorithm.Recursion.DoubleCliqueTightErasure

/-! Turn a finite real sewing on the original network into a feasible optimal
stock of proper simple paths. Splitting at transit terminals preserves the
optimal value. Ordinary interiors also permit exact endpoint accounting. -/
namespace Multiflow.DoubleClique.RealSewing

open Sewing

variable {n m : ℕ} {G : Network n m}

structure Journey (G : Network n m) where
  src : Terminal n m
  dst : Terminal n m
  walk : Walk G (G.terminal src) (G.terminal dst)

def Journey.Proper (j : Journey G) : Prop :=
  j.src ≠ j.dst ∧ ∀ v ∈ (j.walk.steps.map Prod.snd).dropLast, ∀ t, v ≠ G.terminal t

structure Packet (j : Journey G) where
  routes : List (Route G)
  sub : (routes.flatMap Route.steps).Sublist j.walk.steps
  gain : dist j.src j.dst ≤ (routes.map fun r => dist r.src r.dst).sum
  endpoints : j.Proper → ∃ r, routes = [r] ∧ r.src = j.src ∧ r.dst = j.dst

private noncomputable def packet (j : Journey G) : Packet j := by
  classical
  apply Classical.choice
  by_cases hp : j.Proper
  · obtain ⟨r,hs,ht,sub⟩ := route_of_walk hp.1 j.walk.steps j.walk.validSteps hp.2
    exact ⟨⟨[r],by simpa using sub,by simp [hs,ht],fun _ => ⟨r,rfl,hs,ht⟩⟩⟩
  · obtain ⟨rs,sub,gain⟩ := routes_of_walk j.src j.dst j.walk.steps j.walk.validSteps
    exact ⟨⟨rs,sub,gain,fun h => (hp h).elim⟩⟩

noncomputable def routeStock : Dist (Journey G) → Stock G
  | [] => []
  | z :: D => scale z.1 (unitStock 1 (packet z.2).routes) ++ routeStock D

private theorem stock_nonneg (D : Dist (Journey G)) (nn : ∀ z ∈ D, 0 ≤ z.1) :
    ∀ b ∈ routeStock D, 0 ≤ b.2 := by
  induction D with
  | nil => simp [routeStock]
  | cons a D ih =>
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hb
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp hz
      simpa using nn a List.mem_cons_self
    · exact ih (fun z hz => nn z (.tail _ hz)) b hb

def visits (j : Journey G) (e : Fin G.nE) : ℕ :=
  (j.walk.steps.map Prod.fst).count e

private theorem stock_load (D : Dist (Journey G)) (nn : ∀ z ∈ D, 0 ≤ z.1) (e : Fin G.nE) :
    load (routeStock D) e ≤ eval D (fun j => (visits j e : ℝ)) := by
  induction D with
  | nil => simp [routeStock, load, eval]
  | cons z D ih =>
    have app (P Q : Stock G) : load (P++Q) e = load P e + load Q e := by simp [load]
    rw [routeStock, app, load_scale]
    have bound := unitStock_load 1 (packet z.2).routes e
    simp only [Nat.cast_one, div_one] at bound
    have included := ((packet z.2).sub.map Prod.fst).count_le e
    have visitBound : load (unitStock 1 (packet z.2).routes) e ≤ (visits z.2 e : ℝ) :=
      bound.trans (by exact_mod_cast included)
    exact add_le_add (mul_le_mul_of_nonneg_left visitBound (nn z List.mem_cons_self))
      (ih (fun q hq => nn q (.tail _ hq)))

private theorem stock_gain (D : Dist (Journey G)) (nn : ∀ z ∈ D, 0 ≤ z.1) :
    eval D (fun j => (dist j.src j.dst : ℝ)) ≤ value (routeStock D) := by
  induction D with
  | nil => simp [routeStock, value, eval]
  | cons z D ih =>
    have app (P Q : Stock G) : value (P++Q) = value P + value Q := by simp [value]
    rw [routeStock, app, value_scale, unitStock_value, Nat.cast_one, div_one]
    have score := (Nat.cast_le (α := ℝ)).mpr (packet z.2).gain
    exact add_le_add (mul_le_mul_of_nonneg_left score
      (nn z List.mem_cons_self)) (ih (fun q hq => nn q (.tail _ hq)))

/-- Every endpoint test on the normalized stock has precisely the original
mass when positive-weight journeys have distinct endpoints and ordinary
interiors. In particular the test may distinguish every ordered pair. -/
theorem routeStock_endpoints (D : Dist (Journey G)) (nn : ∀ z ∈ D, 0 ≤ z.1)
    (proper : ∀ z ∈ D, 0 < z.1 → z.2.Proper) (test : Terminal n m → Terminal n m → ℝ) :
    ((routeStock D).map fun z => z.2 * test z.1.src z.1.dst).sum =
     eval D (fun j => test j.src j.dst) := by
  induction D with
  | nil => rfl
  | cons z D ih =>
    rw [routeStock,List.map_append,List.sum_append,
      ih (fun q hq => nn q (.tail _ hq)) (fun q hq => proper q (.tail _ hq))]
    change _ = z.1 * test z.2.src z.2.dst + _
    apply congrArg (· + eval D (fun j => test j.src j.dst))
    rcases (nn z List.mem_cons_self).eq_or_lt with hz | hz
    · simp [scale, unitStock, ← hz, List.map_map, Function.comp_def]
    · obtain ⟨r,hr,hs,ht⟩ := (packet z.2).endpoints (proper z List.mem_cons_self hz)
      simp [scale,unitStock,hr,hs,ht]

private theorem eval_edge_sum (D : Dist (Journey G)) (l : Fin G.nE → ℝ) :
    eval D (fun j => ∑ e, (visits j e : ℝ) * l e) =
    ∑ e, eval D (fun j => (visits j e : ℝ)) * l e := by
  induction D with
  | nil => simp [eval]
  | cons z D ih =>
    change z.1 * (∑ e, (visits z.2 e : ℝ) * l e) +
      eval D (fun j => ∑ e, (visits j e : ℝ) * l e) = _
    rw [ih, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Fintype.sum_congr
    intro e
    change _ = (z.1 * (visits z.2 e : ℝ) + eval D (fun j => (visits j e : ℝ))) * l e
    ring

/-- A finite weighted family of tight walks can transit other terminals.
The resulting stock cuts at those terminals, meets capacities and attains
the normalized dual value. -/
theorem optimal_walk_family {N : ℕ} (hN : 0 < N) (c : Fin G.nE → ℕ)
    (l : Fin G.nE → ℕ) (adm : Admissible G (fun e => (l e : ℝ) / N))
    (D : Dist (Journey G)) (nn : ∀ z ∈ D, 0 ≤ z.1)
    (tight : ∀ z ∈ D, z.2.walk.price l = N * dist z.2.src z.2.dst)
    (cap : ∀ e, eval D (fun j => (visits j e : ℝ)) ≤ c e)
    (full : ∀ e, 0 < l e → eval D (fun j => (visits j e : ℝ)) = c e) :
    Optimal G c (routeStock D) ∧ value (routeStock D) = dualCost G c (fun e => (l e : ℝ) / N) := by
  let normalized := fun e => (l e : ℝ) / N
  have lower : eval D (fun j => (dist j.src j.dst : ℝ)) = dualCost G c normalized := by
    rw [eval_congr_mem _ _ (fun j => ∑ e, (visits j e : ℝ) * normalized e)]
    · rw [eval_edge_sum]
      apply Fintype.sum_congr
      intro e
      rcases Nat.eq_zero_or_pos (l e) with h | h
      · simp [normalized, h]
      · rw [full e h, mul_comm]
    · intro z hz
      have h : (∑ e, visits z.2 e * l e) = N * dist z.2.src z.2.dst :=
        (price_by_edges z.2.walk l).symm.trans (tight z hz)
      have cast : (∑ e, (visits z.2 e : ℝ) * l e) = (N : ℝ) * dist z.2.src z.2.dst := by
        exact_mod_cast h
      simp only [normalized, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul, cast]
      rw [mul_comm (N : ℝ), mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), mul_one]
  have feas : Feasible G c (routeStock D) := ⟨stock_nonneg D nn, fun e => (stock_load D nn e).trans (cap e)⟩
  have eq := (weakDuality adm feas).antisymm (lower ▸ stock_gain D nn)
  exact ⟨optimal_of_dual adm feas eq,eq⟩

private theorem price_steps {u v : Fin G.nV} (p : Walk G u v) (l : Fin G.nE → ℕ) :
    (p.steps.map fun z => l z.1).sum = p.price l := by
  induction p with
  | nil => rfl
  | cons e h w ih => simp [Walk.steps, Walk.price, ih]

private theorem route_count (r : Route G) (e : Fin G.nE) :
    (r.steps.map Prod.fst).count e = (if r.uses e then 1 else 0) := by
  by_cases h : r.uses e = true
  · rw [if_pos h]
    exact List.nodup_iff_count_eq_one.mp (edges_nodup _ r.walksTo r.simple) e
      (List.contains_iff_mem.mp h)
  · rw [if_neg h]
    exact List.count_eq_zero.mpr (fun m => h (List.contains_iff_mem.mpr m))

/-- Edge load classified by any test of the two ordered terminal labels.
The constant test one gives the usual physical load. -/
noncomputable def markedLoad (F : Stock G) (e : Fin G.nE)
    (test : Terminal n m → Terminal n m → ℝ) : ℝ :=
  (F.map fun z => if z.1.uses e then z.2 * test z.1.src z.1.dst else 0).sum

/-- With ordinary interiors even a color-specific load on a positively
priced sleeve survives loop erasure, for these same chosen stock routes. -/
theorem stock_marked_positive {N : ℕ} (hN : 0 < N) (l : Fin G.nE → ℕ)
    (adm : Admissible G (fun e => (l e : ℝ) / N))
    (D : Dist (Journey G)) (nn : ∀ z ∈ D, 0 ≤ z.1)
    (proper : ∀ z ∈ D, 0 < z.1 → z.2.Proper)
    (tight : ∀ z ∈ D, z.2.walk.price l = N * dist z.2.src z.2.dst)
    (e : Fin G.nE) (he : 0 < l e) (test : Terminal n m → Terminal n m → ℝ) :
    markedLoad (routeStock D) e test =
      eval D (fun j => (visits j e : ℝ) * test j.src j.dst) := by
  induction D with
  | nil => rfl
  | cons z D ih =>
    have app (F H : Stock G) : markedLoad (F++H) e test =
        markedLoad F e test + markedLoad H e test := by simp [markedLoad]
    rw [routeStock,app,ih (fun q h => nn q (.tail _ h)) (fun q h => proper q (.tail _ h))
      (fun q h => tight q (.tail _ h))]
    change _ = z.1 * ((visits z.2 e : ℝ) * test z.2.src z.2.dst) + _
    apply congrArg (· + eval D (fun j => (visits j e : ℝ) * test j.src j.dst))
    rcases (nn z List.mem_cons_self).eq_or_lt with hz | hz
    · simp [markedLoad,scale,unitStock,← hz,List.map_map,Function.comp_def]
    · obtain ⟨r,hr,hs,ht⟩ := (packet z.2).endpoints (proper z List.mem_cons_self hz)
      have sub : r.steps.Sublist z.2.walk.steps := by simpa [hr] using (packet z.2).sub
      have keep := counts_of_tight_route_sublist l hN adm z.2.walk.steps
        ((price_steps z.2.walk l).trans (tight z List.mem_cons_self)) r hs ht sub e he
      change _ = visits z.2 e at keep
      rw [← keep, route_count]
      by_cases used : r.uses e = true <;> simp [markedLoad,scale,unitStock,hr,hs,ht,used]

section Family

variable {I J : Type} {A : I → Type} [Fintype I] [DecidableEq I]
variable [Fintype J] [∀ i, Fintype (A i)] {S : System G I A} {N : ℕ}

/-- The matched local physical data at a common potential normalization. -/
structure Assembly (S : System G I A) (J : Type) [Fintype J] (N : ℕ) where
  left : J → I
  right : J → I
  centerWeight : J → ℝ
  nonneg : ∀ j, 0 ≤ centerWeight j
  mass : I → ℝ
  middle (j : J) : Walk G (S.gate (left j)) (S.gate (right j))
  tight (j : J) : S.distance (left j) + (middle j).price S.length + S.distance (right j) =
    N * dist (S.root (left j)) (S.root (right j))
  balance (i : I) : entrances left right centerWeight i + incoming S mass i = mass i

namespace Assembly

variable (P : Assembly S J N)

def reward (j : J) := dist (S.root (P.left j)) (S.root (P.right j))

private noncomputable def bank (j : J) :=
  sew S (P.left j) (P.right j) (P.middle j) (N * P.reward j) (P.tight j)

private def journey (j : J) (z : Joined S (P.left j) (P.right j) (N * P.reward j)) :
    Journey G := ⟨_,_,z.walk⟩

noncomputable def journeys : Dist (Journey G) :=
  Finset.univ.toList.flatMap fun j =>
    (P.bank j).map fun z => (P.centerWeight j * z.1, P.journey j z.2)

private theorem eval_journeys (f : Journey G → ℝ) : eval P.journeys f =
    ∑ j, P.centerWeight j * eval (P.bank j) (fun z => f (P.journey j z)) := by
  unfold journeys
  rw [eval_choices]
  apply Fintype.sum_congr
  intro j
  exact eval_map (P.bank j) _ _ _

theorem nonnegative : ∀ z ∈ P.journeys, 0 ≤ z.1 := by
  intro z hz
  obtain ⟨j,_,h⟩ := List.mem_flatMap.mp hz
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
  exact mul_nonneg (P.nonneg j) (sew_nonneg S _ _ _ _ _ y hy)

theorem priced : ∀ z ∈ P.journeys, z.2.walk.price S.length = N * dist z.2.src z.2.dst := by
  intro z hz
  obtain ⟨j,_,h⟩ := List.mem_flatMap.mp hz
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
  exact y.2.tight

/-- Total edge mass billed locally before any walks are sewn or simplified. -/
noncomputable def edgeMass (e : Fin G.nE) : ℝ :=
  let l := fun f : Fin G.nE => if f = e then 1 else 0
  (∑ j, P.centerWeight j * ((P.middle j).price l : ℝ)) +
    ∑ i, ∑ a, (P.mass i * S.prob i a) * (fragmentPrice S l ⟨i,a⟩ : ℝ)

theorem visits_exact (e : Fin G.nE) :
    eval P.journeys (fun j => (visits j e : ℝ)) = P.edgeMass e := by
  rw [eval_journeys]
  have h := sewn_family_price S P.left P.right P.centerWeight P.mass P.middle
    (fun j => N * P.reward j) P.tight P.balance (fun f => if f = e then 1 else 0)
  simpa only [bank, journey, visits, edgeMass, price_indicator] using h

/-- The output is a concrete stock on the original graph, even when the
walks in the assembly transit terminals. Local edge bounds and exhaustion
of the positively priced edges suffice for global optimality. -/
theorem optimal (hN : 0 < N) (c : Fin G.nE → ℕ)
    (adm : Admissible G (fun e => (S.length e : ℝ) / N))
    (cap : ∀ e, P.edgeMass e ≤ c e) (full : ∀ e, 0 < S.length e → P.edgeMass e = c e) :
    Optimal G c (routeStock P.journeys) ∧
      value (routeStock P.journeys) = dualCost G c (fun e => (S.length e : ℝ) / N) := by
  apply optimal_walk_family hN c S.length adm P.journeys P.nonnegative P.priced
  · intro e
    rw [visits_exact]
    exact cap e
  · intro e h
    rw [visits_exact]
    exact full e h

/-- Every test of the ordered terminal pair, including a color-pair test,
has exactly the original center mass if all positive journeys are proper. -/
theorem endpoints (proper : ∀ z ∈ P.journeys, 0 < z.1 → z.2.Proper)
    (test : Terminal n m → Terminal n m → ℝ) :
    ((routeStock P.journeys).map fun z => z.2 * test z.1.src z.1.dst).sum =
    ∑ j, P.centerWeight j * test (S.root (P.left j)) (S.root (P.right j)) := by
  rw [routeStock_endpoints _ P.nonnegative proper test, eval_journeys]
  apply Fintype.sum_congr
  intro j
  let q := test (S.root (P.left j)) (S.root (P.right j))
  have base : eval (P.bank j) (fun _ => q) = q := by
    have h := sew_mass S (P.left j) (P.right j) (P.middle j) _ (P.tight j)
    change eval (P.bank j) (fun _ => 1) = 1 at h
    have factor (D : Dist (Joined S (P.left j) (P.right j) (N * P.reward j))) :
        eval D (fun _ => q) = eval D (fun _ => 1) * q := by
      induction D with
      | nil => simp [eval]
      | cons z D ih =>
        change z.1 * q + eval D (fun _ => q) = (z.1 * 1 + eval D (fun _ => 1)) * q
        rw [ih]
        ring
    rw [factor,h,one_mul]
  exact congrArg (P.centerWeight j * ·) base

private theorem eval_mul {X : Type} (D : Dist X) (f : X → ℝ) (k : ℝ) :
    eval D (fun x => f x * k) = eval D f * k := by
  induction D with
  | nil => simp [eval]
  | cons z D ih =>
    change z.1 * (f z.2 * k) + eval D (fun x => f x * k) = (z.1 * f z.2 + eval D f) * k
    rw [ih]
    ring

/-- Before the central join, the expected edge usage is the sum of the two
bank charges and the physical center segment. -/
noncomputable def bankPrice (l : Fin G.nE → ℕ) (j : J) : ℝ :=
  (P.middle j).price l +
    (expected S (fun f => (fragmentPrice S l f : ℝ)) (P.left j) +
     expected S (fun f => (fragmentPrice S l f : ℝ)) (P.right j))

private theorem bank_price (l : Fin G.nE → ℕ) (j : J) :
    eval (P.bank j) (fun z => (z.walk.price l : ℝ)) = P.bankPrice l j := by
  let bill : Sigma A → ℝ := fun k => (fragmentPrice S l k : ℝ)
  have castSum (T : List (Sigma A)) : ((T.map (fragmentPrice S l)).sum : ℝ) =
      (T.map bill).sum := by
    induction T with
    | nil => simp
    | cons f T ih => simp [bill, ih]
  unfold bankPrice bank
  rw [eval_congr_mem _ _ (fun z => ((P.middle j).price l : ℝ) + (z.trace.map bill).sum)]
  · rw [eval_add_constant,sew_mass,mul_one,sew_expected]
  · intro z hz
    rw [sew_account S _ _ _ _ _ l z hz, Nat.cast_add, castSum]

/-- The positive physical sleeve mass for any ordered pair of endpoint
colors is computed entirely from local bank fragments and middle joins. -/
theorem positive_edge_by_endpoints (hN : 0 < N)
    (adm : Admissible G (fun e => (S.length e : ℝ) / N))
    (proper : ∀ z ∈ P.journeys, 0 < z.1 → z.2.Proper)
    (e : Fin G.nE) (pos : 0 < S.length e) (test : Terminal n m → Terminal n m → ℝ) :
    markedLoad (routeStock P.journeys) e test = ∑ j, P.centerWeight j *
      (P.bankPrice (fun f => if f = e then 1 else 0) j *
        test (S.root (P.left j)) (S.root (P.right j))) := by
  rw [stock_marked_positive hN S.length adm _ P.nonnegative proper P.priced e pos,
    eval_journeys]
  apply Fintype.sum_congr
  intro j
  let l := fun f : Fin G.nE => if f = e then 1 else 0
  have count (z : Joined S (P.left j) (P.right j) (N * P.reward j)) :
      visits (P.journey j z) e = z.walk.price l := (price_indicator z.walk e).symm
  simp_rw [count]
  change P.centerWeight j * eval (P.bank j)
    (fun z => (z.walk.price l : ℝ) * test (S.root (P.left j)) (S.root (P.right j))) = _
  rw [eval_mul,bank_price]

end Assembly
end Family

end Multiflow.DoubleClique.RealSewing

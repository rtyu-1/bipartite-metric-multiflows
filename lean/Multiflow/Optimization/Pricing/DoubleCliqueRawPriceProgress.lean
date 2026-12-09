import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueCapacityRayStock
import Multiflow.Optimization.Pricing.DoubleCliqueEdgePriceQuery
import Mathlib.LinearAlgebra.Span.Defs

/-! A bounded query in the search for the original supporting prices. A heavy
path or doubled slack column has zero integer excess at every original
optimal labeling, and its positive projection escapes the old tight span. -/
namespace Multiflow.DoubleClique.RawPriceProgress
open CapacityRays Island Island.EdgePriceQuery
variable {n m : ℕ} {G : Network n m}

def projection (u : Fin G.nE → ℚ) (r : Ray G) : ℚ :=
  ∑ e, u e * r.column e

def rayPrice (f : Pinned G) (r : Ray G) : ℕ :=
  ∑ e, edgeLength f e * r.column e

def reward (rows : Pool G) : ℚ :=
  (rows.map (fun z => z.2 * (2 * (z.1.reward : ℚ)))).sum

private theorem price_path (f : Pinned G) (p : Route G) :
    (rayPrice f (.path p) : ℝ) = 2 * pathLength (lengthOf (G:=G) f.val) p := by
  unfold rayPrice pathLength
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : p.uses e = true
  · simp [Ray.column,h,lengthOf,edgeLength]
    ring
  · simp [Ray.column,h]

private theorem price_lower (f : Pinned G) (r : Ray G) :
    2 * r.reward ≤ rayPrice f r := by
  cases r with
  | slack e => exact Nat.zero_le _
  | path p =>
    have h := (pinned_admissible f.val f.property).2 p
    have eq := price_path f p
    change 2 * dist p.src p.dst ≤ _
    exact_mod_cast (by linarith only [h,eq] :
      2 * (dist p.src p.dst : ℝ) ≤ (rayPrice f (.path p) : ℝ))

private theorem tight_of_price (f : Pinned G) (r : Ray G)
    (h : rayPrice f r = 2 * r.reward) : r.Tight (lengthOf (G:=G) f.val) := by
  cases r with
  | path p =>
    have hc : (rayPrice f (.path p) : ℝ) = 2 * (dist p.src p.dst : ℝ) := by exact_mod_cast h
    change pathLength _ p = _
    linarith only [hc, price_path f p]
  | slack e =>
    simp [rayPrice,Ray.column,Ray.reward,mul_ite] at h
    change (edgeLength f e : ℝ) / 2 = 0
    simp [h]

theorem tight_iff_price (f : Pinned G) (r : Ray G) :
    r.Tight (lengthOf (G:=G) f.val) ↔ rayPrice f r = 2*r.reward := by
  refine ⟨?_,tight_of_price f r⟩
  intro tight
  cases r with
  | path p =>
    change pathLength _ p = _ at tight
    have val := price_path f p
    rw [tight] at val
    exact_mod_cast val
  | slack e =>
    change (edgeLength f e : ℝ)/2 = 0 at tight
    have zero : (edgeLength f e : ℝ) = 0 := by linarith
    have h : edgeLength f e = 0 := by exact_mod_cast zero
    simp [rayPrice,Ray.column,Ray.reward,mul_ite,h]

private theorem projection_sum (u : Fin G.nE → ℚ) (rows : Pool G) :
    (rows.map (fun z => z.2 * projection u z.1)).sum =
    ∑ e, u e * represented rows e := by
  induction rows with
  | nil => simp [represented]
  | cons z tail ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    rw [projection,Finset.mul_sum,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [represented,List.map_cons,List.sum_cons]
    ring

private def excess (f : Pinned G) (r : Ray G) : ℕ := rayPrice f r - 2 * r.reward

private theorem gap_identity (b : Fin G.nE → ℕ) (f : Pinned G) (rows : Pool G)
    (rep : ∀ e, represented rows e = b e) :
    (rows.map (fun z => z.2 * (excess f z.1 : ℚ))).sum =
      (bill b f : ℚ) - reward rows := by
  have per (r : Ray G) : projection (fun e => (edgeLength f e : ℚ)) r =
      (excess f r : ℚ) + 2 * (r.reward : ℚ) := by
    unfold projection excess
    rw [Nat.cast_sub (price_lower _ _)]
    unfold rayPrice
    push_cast
    ring
  have h := projection_sum (fun e => (edgeLength f e : ℚ)) rows
  simp only [per,mul_add, List.sum_map_add,rep] at h
  unfold bill reward
  push_cast
  simpa only [mul_comm (edgeLength f _ : ℚ)] using (eq_sub_iff_add_eq.mpr h)

private theorem projection_le (u : Fin G.nE → ℚ) (unit : ∀ e, |u e| ≤ 1) (r : Ray G) :
    projection u r ≤ 2 * G.nE := by
  unfold projection
  calc
    _ ≤ ∑ _e : Fin G.nE, (2 : ℚ) := Finset.sum_le_sum fun e _ => by
      have h := (abs_le.mp (unit e)).2
      have col : r.column e ≤ 2 := by cases r <;> simp [Ray.column] <;> split <;> decide
      exact (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans
        (by simpa using (show (r.column e : ℚ) ≤ 2 by exact_mod_cast col))
    _ = _ := by simp [mul_comm]

/-- The objective component in the projected direction survives coordinatewise
rounding. Old tight columns have zero projection; their penalty cancels. -/
theorem rounded_projection (b : Fin G.nE → ℕ) (u h : Fin G.nE → ℚ) (M B : ℚ)
    (M0 : 0 ≤ M) (unit : ∀ e, |u e| ≤ 1) (norm : ∃ e, |u e| = 1)
    (orth : ∑ e, u e * h e = 0)
    (rounded : ∀ e, |(b e : ℚ) - M*u e - B*h e| ≤ 1) :
    M - G.nE ≤ ∑ e, u e * (b e : ℚ) := by
  obtain ⟨j,hj⟩ := norm
  have at_j : u j ^ 2 = 1 := by
    rcases abs_choice (u j) with hj'|hj' <;> rw [hj'] at hj <;> nlinarith
  have sq : (1 : ℚ) ≤ ∑ e, u e ^ 2 := at_j ▸
    (Finset.single_le_sum (s:=Finset.univ) (f:=fun e => u e ^ 2)
      (fun e _ => sq_nonneg _) (Finset.mem_univ j))
  have one (e) : M * u e ^ 2 + B * (u e * h e) - 1 ≤ u e * (b e : ℚ) := by
    have small := mul_le_mul (unit e) (rounded e) (abs_nonneg _) (by norm_num)
    rw [←abs_mul,one_mul] at small
    nlinarith only [(abs_le.mp small).1]
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun e _ => one e)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,orth] at total
  simp only [mul_zero,add_zero,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_id,mul_one] at total
  nlinarith only [total,mul_le_mul_of_nonneg_left sq M0]

private theorem sum_le_length {α : Type*} (rs : List α) (f : α → ℚ) (b : ℚ)
    (bounds : ∀ r ∈ rs, f r ≤ b) : (rs.map f).sum ≤ rs.length * b := by
  induction rs with
  | nil => simp
  | cons z rs ih =>
    have a := bounds z List.mem_cons_self
    have t := ih (fun r hr => bounds r (List.mem_cons_of_mem _ hr))
    simpa [List.length_cons,add_mul, add_comm b] using add_le_add a t

/-- Search the actual row list for a heavy positive-projection column. -/
def select (u : Fin G.nE → ℚ) (T : ℚ) (rows : Pool G) :=
  rows.find? (fun z => decide (T < z.2 ∧ 0 < projection u z.1))

theorem select_progress (b : Fin G.nE → ℕ) (u : Fin G.nE → ℚ) (T : ℚ)
    (rows : Pool G) (nn : ∀ z ∈ rows, 0 ≤ z.2) (rep : ∀ e, represented rows e = b e)
    (T0 : 0 ≤ T) (unit : ∀ e, |u e| ≤ 1)
    (large : (rows.length : ℚ) * (2*G.nE*T) < ∑ e, u e * (b e : ℚ)) :
    ∃ z, select u T rows = some z ∧ z ∈ rows ∧ T < z.2 ∧ 0 < projection u z.1 := by
  cases sel : select u T rows with
  | some z =>
    have pass := List.find?_some (show rows.find? _ = some z from sel)
    exact ⟨z,rfl,List.mem_of_find?_eq_some (show rows.find? _ = some z from sel),
      of_decide_eq_true pass⟩
  | none =>
    exfalso
    have no := List.find?_eq_none.mp (show rows.find? _ = none from sel)
    have bound (z) (hz : z ∈ rows) : z.2 * projection u z.1 ≤ 2*G.nE*T := by
      by_cases pos : 0 < projection u z.1
      · have fail := no _ hz
        have light : z.2 ≤ T := by simpa [pos,not_lt] using fail
        exact (mul_le_mul light (projection_le u unit _) pos.le T0).trans_eq (mul_comm ..)
      · have low := mul_nonpos_of_nonneg_of_nonpos (nn z hz) (le_of_not_gt pos)
        exact low.trans (by positivity)
    have h := sum_le_length rows _ _ bound
    rw [projection_sum] at h
    simp only [rep] at h
    linarith

/-- One mass above the entire gap budget forces a zero excess at once for
every original optimal labeling. All prices and rewards in this test are
integer doubled values. -/
theorem heavy_tight (b c : Fin G.nE → ℕ) (rows : Pool G) (T : ℚ)
    (nn : ∀ z ∈ rows, 0 ≤ z.2) (rep : ∀ e, represented rows e = b e)
    (gap : ∀ f ∈ minimizers G c, (bill b f : ℚ) - reward rows ≤ T)
    {z : Ray G × ℚ} (mem : z ∈ rows) (heavy : T < z.2) :
    ∀ f ∈ minimizers G c, z.1.Tight (lengthOf (G:=G) f.val) := by
  intro f old
  have sub := List.single_le_sum (l:=rows.map (fun z => z.2 * (excess f z.1 : ℚ)))
    (fun x hx => by
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
      exact mul_nonneg (nn r hr) (Nat.cast_nonneg _))
    _ (List.mem_map_of_mem mem)
  rw [gap_identity b f rows rep] at sub
  apply tight_of_price
  have cost := price_lower f z.1
  by_contra! fail
  have exp : (1 : ℚ) ≤ excess f z.1 := by
    exact_mod_cast (show 1 ≤ excess f z.1 by unfold excess; omega)
  have ge := mul_le_mul_of_nonneg_left exp (nn z mem)
  nlinarith only [sub,gap f old,heavy,ge]

/-- Rational cost difference between two finite labelings in a signed direction. -/
def change (u : Fin G.nE → ℚ) (f g : Pinned G) : ℚ :=
  ∑ e, u e * ((edgeLength f e : ℚ) - edgeLength g e)

private theorem change_nat (c : Fin G.nE → ℕ) (f g : Pinned G) :
    change (fun e => (c e : ℚ)) f g = (bill c f : ℚ) - bill c g := by
  unfold change bill
  simp only [mul_sub,Finset.sum_sub_distrib,Nat.cast_sum,Nat.cast_mul]

private theorem change_upper (u : Fin G.nE → ℚ) (f g : Pinned G) (bounded : ∀ e, |u e| ≤ 1) :
    change u f g ≤ 4 * G.nE := by
  unfold change
  calc
    _ ≤ ∑ _e : Fin G.nE, (4 : ℚ) := Finset.sum_le_sum fun e _ => by
      have hf : (edgeLength f e : ℚ) ≤ 4 := by exact_mod_cast edgeLength_le_four f e
      have hg : (edgeLength g e : ℚ) ≤ 4 := by exact_mod_cast edgeLength_le_four g e
      have le : |(edgeLength f e : ℚ) - edgeLength g e| ≤ 4 := by
        apply abs_le.mpr
        have := Nat.cast_nonneg (α:=ℚ) (edgeLength f e)
        have := Nat.cast_nonneg (α:=ℚ) (edgeLength g e)
        constructor <;> linarith
      apply (le_abs_self _).trans
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul (bounded e) le (abs_nonneg _) (by norm_num)
    _ = _ := by simp [mul_comm]

/-- Off the tight face the integer penalty rises by at least one. On the
face the original optimum minimizes the projected objective as well. -/
theorem rounded_gap (b h : Fin G.nE → ℕ) (u : Fin G.nE → ℚ) (M B : ℚ)
    (f g : Pinned G) (unit : ∀ e, |u e| ≤ 1) (M0 : 0 ≤ M)
    (penalty : 4 * G.nE * M ≤ B) (cheap : bill h f ≤ bill h g)
    (face : bill h f = bill h g → change u f g ≤ 0)
    (rounded : ∀ e, |(b e : ℚ) - M*u e - B*h e| ≤ 1) :
    (bill b f : ℚ) - bill b g ≤ 4 * G.nE := by
  let err e := (b e : ℚ) - M*u e - B*h e
  have eq : (bill b f : ℚ) - bill b g =
      M * change u f g + B * ((bill h f : ℚ) - bill h g) + change err f g := by
    rw [←change_nat,←change_nat]
    unfold change
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun e _ => by dsimp only [err]; ring)
  rw [eq]
  have er := change_upper err f g rounded
  rcases cheap.eq_or_lt with same|less
  · rw [same,sub_self,mul_zero,add_zero]
    linarith only [er, mul_nonpos_of_nonneg_of_nonpos M0 (face same)]
  · have one : (bill h f : ℚ) + 1 ≤ bill h g := by exact_mod_cast less
    have nB : 0 ≤ B := (by positivity : (0:ℚ) ≤ 4 * G.nE * M).trans penalty
    have saving := mul_le_mul_of_nonneg_left (show (bill h f : ℚ) - bill h g ≤ -1 by linarith) nB
    nlinarith only [er, penalty, saving, mul_le_mul_of_nonneg_left (change_upper u f g unit) M0]

/-- The old columns summed coordinatewise to form the nonnegative penalty vector. -/
def aggregate (rs : List (Ray G)) (e : Fin G.nE) : ℕ :=
  (rs.map (fun r => r.column e)).sum

private theorem bill_aggregate (rs : List (Ray G)) (f : Pinned G) :
    bill (aggregate rs) f = (rs.map (rayPrice f)).sum := by
  induction rs with
  | nil => simp [aggregate,bill]
  | cons r rs ih =>
    simp only [List.map_cons,List.sum_cons,←ih]
    unfold bill aggregate rayPrice
    simp only [List.map_cons,List.sum_cons,add_mul,Finset.sum_add_distrib,Nat.mul_comm]

private theorem aggregate_face (rs : List (Ray G)) (f g : Pinned G)
    (tight : ∀ r ∈ rs, rayPrice f r = 2*r.reward) :
    bill (aggregate rs) f ≤ bill (aggregate rs) g ∧
    (bill (aggregate rs) f = bill (aggregate rs) g →
      ∀ r ∈ rs, rayPrice f r = rayPrice g r) := by
  simp only [bill_aggregate]
  induction rs with
  | nil => simp
  | cons r rs ih =>
    have head : rayPrice f r ≤ rayPrice g r := (tight r List.mem_cons_self).trans_le (price_lower _ _)
    obtain ⟨tail,eqtail⟩ := ih (fun j hj => tight j (List.mem_cons_of_mem _ hj))
    simp only [List.map_cons,List.sum_cons]
    refine ⟨add_le_add head tail,?_⟩
    intro eq j hj
    rcases List.mem_cons.mp hj with rfl | rest
    · omega
    · exact eqtail (by omega) _ rest

private theorem change_column (r : Ray G) (f g : Pinned G) :
    change (fun e => (r.column e : ℚ)) f g = (rayPrice f r : ℚ) - rayPrice g r := by
  unfold change rayPrice
  simp [mul_sub,Finset.sum_sub_distrib,mul_comm]

private theorem change_combination (old : List (Ray G × ℚ)) (f g : Pinned G) :
    change (represented old) f g =
      (old.map fun z => z.2 * ((rayPrice f z.1 : ℚ) - rayPrice g z.1)).sum := by
  induction old with
  | nil => simp [change,represented]
  | cons z rs ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [←ih,←change_column]
    unfold change represented
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    simp only [List.map_cons,List.sum_cons]
    ring

/-- Original optimality implies optimality along the projected direction on
the old tight face. Coefficients of the signed old-column projection can
have either sign. -/
theorem original_face (c : Fin G.nE → ℕ) (old : List (Ray G × ℚ))
    (u : Fin G.nE → ℚ) (a : ℚ) (pos : 0 < a)
    (decomp : ∀ e, (c e : ℚ) = a*u e + represented old e)
    (f g : Pinned G) (opt : f ∈ minimizers G c)
    (tight : ∀ z ∈ old, rayPrice f z.1 = 2*z.1.reward) :
    bill (aggregate (old.map Prod.fst)) f ≤ bill (aggregate (old.map Prod.fst)) g ∧
    (bill (aggregate (old.map Prod.fst)) f = bill (aggregate (old.map Prod.fst)) g →
      change u f g ≤ 0) := by
  obtain ⟨le,same⟩ := aggregate_face (old.map Prod.fst) f g (by
    intro r hr
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr
    exact tight z hz)
  refine ⟨le,fun eq => ?_⟩
  have oldZero : change (represented old) f g = 0 := by
    rw [change_combination]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    rw [same eq z.1 (List.mem_map_of_mem hz),sub_self,mul_zero]
  have id : (bill c f : ℚ) - bill c g = a * change u f g + change (represented old) f g := by
    rw [←change_nat]
    unfold change
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun e _ => by dsimp only; rw [decomp]; ring)
  have least : (bill c f : ℚ) ≤ bill c g := by exact_mod_cast (minimum_iff _ _).mp opt g
  nlinarith only [id,oldZero,least,pos]

def column (r : Ray G) (e : Fin G.nE) : ℚ := r.column e

def oldSpan (old : List (Ray G × ℚ)) : Submodule ℚ (Fin G.nE → ℚ) :=
  Submodule.span ℚ {x | ∃ z ∈ old, x = column z.1}

private theorem escape (u : Fin G.nE → ℚ) (old : List (Ray G × ℚ))
    (orth : ∀ z ∈ old, projection u z.1 = 0) (r : Ray G) (pos : 0 < projection u r) :
    column r ∉ oldSpan old := by
  have vanishes (x : Fin G.nE → ℚ) (mem : x ∈ oldSpan old) : ∑ e, u e * x e = 0 := by
    induction mem using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨z,hz,rfl⟩ := hx
      exact orth z hz
    | zero => simp
    | add x y _ _ ih jh => simp [mul_add,Finset.sum_add_distrib,ih,jh]
    | smul a x _ ih =>
      simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm (u _),←Finset.mul_sum,ih,mul_zero]
  exact fun mem => pos.ne' (vanishes _ mem)

private theorem projection_aggregate (u : Fin G.nE → ℚ) (old : List (Ray G × ℚ))
    (orth : ∀ z ∈ old, projection u z.1 = 0) :
    ∑ e, u e * (aggregate (old.map Prod.fst) e : ℚ) = 0 := by
  induction old with
  | nil => simp [aggregate]
  | cons z rs ih =>
    have tail := ih fun y hy => orth y (List.mem_cons_of_mem _ hy)
    have head := orth z List.mem_cons_self
    simp only [List.map_cons,aggregate,List.sum_cons,Nat.cast_add,mul_add,Finset.sum_add_distrib]
    exact (congrArg₂ (· + ·) head tail).trans (zero_add 0)

/-- Numerical parameters for the original-capacity query. The factor two
in the radius covers the doubled one-edge slack columns even for one edge. -/
def threshold (m : ℕ) : ℕ := 8*m+1
def radius (m H : ℕ) : ℕ := 1+m+2*m*H*threshold m
def penalty (m H : ℕ) : ℕ := 1+8*m*(radius m H+1)

/-- A single near-optimal bounded query yields a specific new independent
column tight at every original minimum. The projected direction is normalized
in sup norm; the old component can be any signed combination of the old rays.
Only the cost of the stock and one labeling on the queried capacities are used. -/
theorem boundedQuery_progress (c b : Fin G.nE → ℕ) (old rows : Pool G) (H : ℕ)
    (u : Fin G.nE → ℚ) (a : ℚ) (pos : 0 < a)
    (decomp : ∀ e, (c e : ℚ) = a*u e + represented old e)
    (orth : ∀ z ∈ old, projection u z.1 = 0)
    (unit : ∀ e, |u e| ≤ 1) (norm : ∃ e, |u e| = 1)
    (invariant : ∀ f ∈ minimizers G c, ∀ z ∈ old, rayPrice f z.1 = 2*z.1.reward)
    (rounded : ∀ e, |(b e : ℚ) - radius G.nE H * u e -
      penalty G.nE H * aggregate (old.map Prod.fst) e| ≤ 1)
    (count : rows.length ≤ H) (nn : ∀ z ∈ rows, 0 ≤ z.2)
    (rep : ∀ e, represented rows e = b e)
    (near : ∃ g : Pinned G, (bill b g : ℚ) < reward rows + 1) :
    ∃ z, select u (threshold G.nE) rows = some z ∧ z ∈ rows ∧
      (threshold G.nE : ℚ) < z.2 ∧ column z.1 ∉ oldSpan old ∧
      ∀ f ∈ minimizers G c, z.1.Tight (lengthOf (G:=G) f.val) := by
  let m := G.nE
  let h := aggregate (old.map Prod.fst)
  have M0 := Nat.cast_nonneg (α:=ℚ) (radius m H)
  have lower := rounded_projection b u (fun e => (h e : ℚ)) (radius m H) (penalty m H)
    M0 unit norm (projection_aggregate u old orth) rounded
  have size : (rows.length : ℚ) * (2*m*threshold m) < ∑ e, u e * (b e : ℚ) := by
    have le := mul_le_mul_of_nonneg_right
      (show (rows.length:ℚ) ≤ H by exact_mod_cast count)
      (show 0 ≤ (2:ℚ)*m*threshold m by positivity)
    apply lt_of_lt_of_le _ lower
    change _ < (radius m H : ℚ) - m
    unfold radius
    push_cast
    nlinarith only [le]
  obtain ⟨z,answer,mem,heavy,indep⟩ := select_progress b u (threshold m) rows nn rep
    (Nat.cast_nonneg _) unit size
  refine ⟨z,answer,mem,heavy,escape u old orth _ indep,heavy_tight b c rows _ nn rep ?_ mem heavy⟩
  obtain ⟨g,cheap⟩ := near
  intro f best
  have face := original_face c old u a pos decomp f g best (invariant f best)
  have enough : (4 : ℚ)*m*radius m H ≤ penalty m H := by
    unfold penalty
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℚ) m, Nat.cast_nonneg (α:=ℚ) (radius m H),
      mul_nonneg (Nat.cast_nonneg (α:=ℚ) m) (Nat.cast_nonneg (α:=ℚ) (radius m H))]
  have gap := rounded_gap b h u (radius m H) (penalty m H) f g unit M0 enough face.1 face.2 rounded
  change _ ≤ (threshold m : ℚ)
  unfold threshold
  push_cast
  change _ ≤ 4*(m : ℚ) at gap
  linarith [Nat.cast_nonneg (α:=ℚ) m]

/-- Downward rounding by comparisons on a graph-bounded dyadic interval.
The second coordinate is the exact number of comparisons with the query value. -/
def floorBits : ℕ → ℚ → ℕ × ℕ
  | 0, _ => (0,0)
  | k+1, x =>
    let mid : ℕ := 2^k
    if (mid : ℚ) ≤ x then
      let next := floorBits k (x-mid)
      (mid+next.1,1+next.2)
    else
      let next := floorBits k x
      (next.1,1+next.2)

theorem floorBits_spec (k : ℕ) (x : ℚ) (lo : 0 ≤ x) (hi : x < 2^k) :
    ((floorBits k x).1 : ℚ) ≤ x ∧ x < (floorBits k x).1 + 1 ∧ (floorBits k x).2 = k := by
  induction k generalizing x with
  | zero => simpa [floorBits] using And.intro lo hi
  | succ k ih =>
    let m : ℕ := 2^k
    have mid : (m : ℚ) = 2^k := by simp [m]
    rw [pow_succ] at hi
    by_cases h : (m : ℚ) ≤ x
    · have tail := ih (x-m) (sub_nonneg.mpr h) (by linarith)
      simp only [floorBits,show (2^k : ℕ)=m from rfl,if_pos h,Nat.cast_add]
      exact ⟨by linarith only [tail.1],by linarith only [tail.2.1],by omega⟩
    · have tail := ih x lo (by linarith)
      simp only [floorBits,show (2^k : ℕ)=m from rfl,if_neg h]
      exact ⟨tail.1,tail.2.1, by omega⟩

private theorem represented_zero (old : Pool G) (e : Fin G.nE)
    (empty : aggregate (old.map Prod.fst) e = 0) : represented old e = 0 := by
  induction old with
  | nil => simp [represented]
  | cons z rs ih =>
    change z.1.column e + aggregate (rs.map Prod.fst) e = 0 at empty
    have head : z.1.column e = 0 := by omega
    have tail := ih (by omega)
    change z.2 * (z.1.column e : ℚ) + represented rs e = 0
    simp [head,tail]

/-- Each auxiliary column is entrywise bounded by two, including doubled slack. -/
private theorem aggregate_le (old : Pool G) (e : Fin G.nE) :
    aggregate (old.map Prod.fst) e ≤ 2*old.length := by
  induction old with
  | nil => simp [aggregate]
  | cons z rs ih =>
    have h : z.1.column e ≤ 2 := by cases z.1 <;> simp [Ray.column] <;> split <;> decide
    change z.1.column e + aggregate (rs.map Prod.fst) e ≤ 2*(rs.length+1)
    omega

/-- Each query capacity is the floor of its signed projected coordinate plus
the old-column penalty. Its search width depends only on physical column
counts and the graph-bounded parameter H. -/
def query (old : Pool G) (u : Fin G.nE → ℚ) (H : ℕ) (e : Fin G.nE) : ℕ × ℕ :=
  let M := radius G.nE H
  let B := penalty G.nE H
  let lim := M+B*(2*old.length)
  floorBits (lim.log2+1) (M*u e + B*aggregate (old.map Prod.fst) e)

theorem query_spec (c : Fin G.nE → ℕ) (old : Pool G) (u : Fin G.nE → ℚ) (H : ℕ)
    (a : ℚ) (pos : 0 < a) (decomp : ∀ e, (c e : ℚ) = a*u e + represented old e)
    (unit : ∀ e, |u e| ≤ 1) (e : Fin G.nE) :
    let M := radius G.nE H
    let B := penalty G.nE H
    let lim := M+B*(2*old.length)
    |((query old u H e).1 : ℚ) - M*u e - B*aggregate (old.map Prod.fst) e| ≤ 1 ∧
    (query old u H e).1 ≤ lim ∧ (query old u H e).2 = lim.log2+1 := by
  let M := radius G.nE H
  let B := penalty G.nE H
  let h := aggregate (old.map Prod.fst) e
  let lim := M+B*(2*old.length)
  let x : ℚ := M*u e + B*h
  have enough : M ≤ B := by
    have em : 0 < G.nE := Nat.zero_lt_of_lt e.isLt
    have em' : M ≤ G.nE*M := Nat.le_mul_of_pos_left _ em
    unfold B penalty
    change M ≤ 1+8*G.nE*(M+1)
    nlinarith only [em']
  have lo : 0 ≤ x := by
    by_cases eq : h = 0
    · have clear := represented_zero old e eq
      have dec := decomp e
      rw [clear,add_zero] at dec
      have nonneg : 0 ≤ a*u e := dec ▸ Nat.cast_nonneg _
      exact (by simpa [x,eq] using
        mul_nonneg (Nat.cast_nonneg (α:=ℚ) M) ((mul_nonneg_iff_of_pos_left pos).mp nonneg))
    · have one : (1 : ℚ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
      have up : (M : ℚ) ≤ B := by exact_mod_cast enough
      have bound := mul_le_mul_of_nonneg_left (abs_le.mp (unit e)).1 (Nat.cast_nonneg (α:=ℚ) M)
      have off := mul_le_mul_of_nonneg_left one (Nat.cast_nonneg (α:=ℚ) B)
      dsimp only [x]
      linarith
  have maxH : (h : ℚ) ≤ ((2*old.length : ℕ) : ℚ) := by exact_mod_cast aggregate_le old e
  have ub : x ≤ (lim : ℚ) := by
    have part := mul_le_mul_of_nonneg_left (abs_le.mp (unit e)).2 (Nat.cast_nonneg (α:=ℚ) M)
    have extra := mul_le_mul_of_nonneg_left maxH (Nat.cast_nonneg (α:=ℚ) B)
    change (M : ℚ)*u e + B*h ≤ ((M+B*(2*old.length) : ℕ) : ℚ)
    push_cast at *
    linarith only [part,extra]
  have strict : (lim : ℚ) < (2 : ℚ)^(lim.log2+1) := by exact_mod_cast (@Nat.lt_log2_self lim)
  have floor := floorBits_spec _ x lo (lt_of_le_of_lt ub strict)
  change |((floorBits (lim.log2+1) x).1 : ℚ)-M*u e-B*h| ≤ 1 ∧ _
  refine ⟨abs_le.mpr ⟨?_,?_⟩,?_,floor.2.2⟩
  · dsimp only [x] at floor
    linarith only [floor.2.1]
  · dsimp only [x] at floor
    linarith only [floor.1]
  · exact_mod_cast (floor.1.trans ub)

open GeneratorAssembly

private theorem reward_pool (b : Fin G.nE → ℕ) (den : ℕ) (ps : Counts G) :
    reward (pool b den ps) = 2*(RawPaths.rewardUnits ps : ℚ)/den := by
  have paths : reward (pathRows den ps) = 2*(RawPaths.rewardUnits ps : ℚ)/den := by
    induction ps with
    | nil => simp [reward,pathRows,RawPaths.rewardUnits]
    | cons z ps ih =>
      simp only [pathRows,List.map_cons,reward,List.sum_cons,RawPaths.rewardUnits,Nat.cast_add,
        Nat.cast_mul,Ray.reward] at ih ⊢
      rw [ih]
      ring
  change reward (pathRows den ps ++ _) = _
  rw [←paths]
  simp [reward,List.map_map,Function.comp_def,Ray.reward]

/-- Original-price search from a feasible bounded path list and a labeling
with doubled primal–dual gap below one. The query capacities, doubled slack
columns, selected physical ray and its tightness invariant are all computed
or derived from these inputs. -/
theorem physical_progress (c : Fin G.nE → ℕ) (old : Pool G) (H den : ℕ)
    (u : Fin G.nE → ℚ) (a : ℚ) (pos : 0 < a)
    (decomp : ∀ e, (c e : ℚ) = a*u e + represented old e)
    (orth : ∀ z ∈ old, projection u z.1 = 0)
    (unit : ∀ e, |u e| ≤ 1) (norm : ∃ e, |u e| = 1)
    (inv : ∀ f ∈ minimizers G c, ∀ z ∈ old, z.1.Tight (lengthOf (G:=G) f.val))
    (ps : Counts G) (count : ps.length + G.nE ≤ H)
    (valid : Feasible G (fun e => (query old u H e).1) (interpret den ps))
    (near : ∃ g : Pinned G, (bill (fun e => (query old u H e).1) g : ℚ) <
      2*(RawPaths.rewardUnits ps : ℚ)/den + 1) :
    let rows := pool (fun e => (query old u H e).1) den ps
    ∃ z ∈ rows, select u (threshold G.nE) rows = some z ∧
      column z.1 ∉ oldSpan old ∧ ∀ f ∈ minimizers G c, z.1.Tight (lengthOf (G:=G) f.val) := by
  let b e := (query old u H e).1
  have cert : ∃ g : Pinned G, (bill b g : ℚ) < reward (pool b den ps) + 1 := by
    rwa [reward_pool]
  obtain ⟨z,found,mem,_,fresh,tight⟩ := boundedQuery_progress c b old (pool b den ps) H
    u a pos decomp orth unit norm (fun f hf z hz => (tight_iff_price f z.1).mp (inv f hf z hz))
    (fun e => (query_spec c old u H a pos decomp unit e).1)
    (by simpa [pool,pathRows] using count) (pool_nonnegative b den ps valid)
    (represented_pool b den ps) cert
  exact ⟨z,mem,found,fresh,tight⟩

/-- Zero residual projection terminates the search. A minimum on the sum of
the old columns also minimizes the original capacities, even when their
signed expansion contains negative coefficients. -/
theorem zero_projection_minimizes (c : Fin G.nE → ℕ) (old : Pool G)
    (decomp : ∀ e, (c e : ℚ) = represented old e)
    (inv : ∀ f ∈ minimizers G c, ∀ z ∈ old, z.1.Tight (lengthOf (G:=G) f.val))
    (g : Pinned G) (best : g ∈ minimizers G (aggregate (old.map Prod.fst))) :
    g ∈ minimizers G c := by
  classical
  letI : Fintype (Pinned G) := Fintype.ofFinite _
  have ne : (Finset.univ : Finset (Pinned G)).Nonempty := ⟨g, Finset.mem_univ _⟩
  obtain ⟨f,_,least⟩ := Finset.exists_min_image Finset.univ (bill c) ne
  have hf : f ∈ minimizers G c := (minimum_iff _ _).mpr fun k => least k (Finset.mem_univ _)
  obtain ⟨le,same⟩ := aggregate_face (old.map Prod.fst) f g (by
    intro r hr
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr
    exact (tight_iff_price f z.1).mp (inv f hf z hz))
  have agree := same (le.antisymm ((minimum_iff _ _).mp best f))
  have oldZero : change (represented old) f g = 0 := by
    rw [change_combination]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    rw [agree z.1 (List.mem_map_of_mem hz),sub_self,mul_zero]
  rw [←show (fun e => (c e : ℚ)) = represented old from funext decomp,change_nat] at oldZero
  have eq : bill c f = bill c g := by exact_mod_cast sub_eq_zero.mp oldZero
  exact (minimum_iff _ _).mpr fun k => eq ▸ (minimum_iff _ _).mp hf k

end Multiflow.DoubleClique.RawPriceProgress

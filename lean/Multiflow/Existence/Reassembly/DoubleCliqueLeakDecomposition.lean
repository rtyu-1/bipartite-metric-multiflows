import Multiflow.Optimization.SupportReduction.DoubleCliqueReverseDecomposition
import Multiflow.Optimization.Pricing.DoubleCliqueSparseNewton
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! One private leaf at each physical vertex absorbs the signed imbalance
at ordinary vertices. All private leaves are terminals, so the bottleneck
decomposition has at most one row per augmented edge. -/
namespace Multiflow.DoubleClique.LeakDecomposition

open LineFlow GeneratorAssembly
open OptimizedPricing.SparseNewton (fixed)
variable {n m : ℕ}

def physicalVertex (G : Network n m) (v : Fin G.nV) : Fin (G.nV+G.nV) :=
  finSumFinEquiv (Sum.inl v)
def leafVertex (G : Network n m) (v : Fin G.nV) : Fin (G.nV+G.nV) :=
  finSumFinEquiv (Sum.inr v)
def physicalEdge (G : Network n m) (e : Fin G.nE) : Fin (G.nE+G.nV) :=
  finSumFinEquiv (Sum.inl e)
def leafEdge (G : Network n m) (v : Fin G.nV) : Fin (G.nE+G.nV) :=
  finSumFinEquiv (Sum.inr v)

def augment (G : Network n m) : Network (n+m) G.nV where
  nV := G.nV+G.nV
  nE := G.nE+G.nV
  edge e := match finSumFinEquiv.symm e with
    | Sum.inl h => (physicalVertex G (G.edge h).1, physicalVertex G (G.edge h).2)
    | Sum.inr v => (physicalVertex G v,leafVertex G v)
  terminal t := finSumFinEquiv (Sum.map (G.terminal ∘ finSumFinEquiv.symm) id t)
  terminal_injective := finSumFinEquiv.injective.comp
    (Sum.map_injective.mpr ⟨G.terminal_injective.comp finSumFinEquiv.symm.injective,Function.injective_id⟩)

@[simp] theorem physical_edge (G : Network n m) (e : Fin G.nE) :
    (augment G).edge (physicalEdge G e) =
    (physicalVertex G (G.edge e).1,physicalVertex G (G.edge e).2) := by
  simp [augment,physicalEdge]

@[simp] theorem leaf_edge (G : Network n m) (v : Fin G.nV) :
    (augment G).edge (leafEdge G v) = (physicalVertex G v,leafVertex G v) := by
  simp [augment,leafEdge]

@[simp] theorem true_terminal (G : Network n m) (t : Terminal n m) :
    (augment G).terminal (.inl (finSumFinEquiv t)) = physicalVertex G (G.terminal t) := by
  simp [augment,physicalVertex]

@[simp] theorem leaf_terminal (G : Network n m) (v : Fin G.nV) :
    (augment G).terminal (.inr v) = leafVertex G v := rfl

/-- Signed inflow minus outflow in the original edge orientation. -/
def imbalance {R : Type} [Ring R] (G : Network n m) (z : Fin G.nE → R) (v : Fin G.nV) : R :=
  ∑ e, ((if (G.edge e).2 = v then 1 else 0) - (if (G.edge e).1 = v then 1 else 0))*z e

def extend {R : Type} [Ring R] (G : Network n m) (z : Fin G.nE → R)
    (a : Fin (G.nE+G.nV)) : R := match finSumFinEquiv.symm a with
  | .inl e => z e
  | .inr v => if fixed G v then 0 else imbalance G z v

@[simp] theorem extend_physical {R : Type} [Ring R] (G : Network n m) (z : Fin G.nE → R) (e) :
    extend G z (physicalEdge G e) = z e := by simp [extend,physicalEdge]

@[simp] theorem extend_leaf {R : Type} [Ring R] (G : Network n m) (z : Fin G.nE → R) (v) :
    extend G z (leafEdge G v) = if fixed G v then 0 else imbalance G z v := by simp [extend,leafEdge]

private theorem cast_imbalance (G : Network n m) (z : Fin G.nE → ℤ) (v) :
    ((imbalance G z v : ℤ) : ℝ) = imbalance G (fun e => (z e : ℝ)) v := by
  simp only [imbalance,Int.cast_sum,Int.cast_mul,Int.cast_sub,apply_ite Int.cast,
    Int.cast_one,Int.cast_zero]

theorem conserved (G : Network n m) (z : Fin G.nE → ℤ) :
    Conserved (augment G) (fun e => ((extend G z e : ℤ) : ℝ)) := by
  intro v ordinary
  obtain ⟨t,rfl⟩ := finSumFinEquiv.surjective v
  rcases t with v|v
  · have noTerm (t : Terminal n m) : G.terminal t ≠ v := by
      intro eq; exact ordinary (.inl (finSumFinEquiv t)) (by rw [true_terminal,eq]; rfl)
    have zero : fixed G v = false := by simp [fixed,noTerm]
    change (∑ a : Fin (G.nE+G.nV),
      ((if ((augment G).edge a).2 = physicalVertex G v then (1:ℝ) else 0) -
       (if ((augment G).edge a).1 = physicalVertex G v then (1:ℝ) else 0)) *
        ((extend G z a : ℤ) : ℝ)) = 0
    rw [←finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    change (∑ e, ((if ((augment G).edge (physicalEdge G e)).2 = physicalVertex G v then (1:ℝ) else 0) -
      (if ((augment G).edge (physicalEdge G e)).1 = physicalVertex G v then 1 else 0)) *
      ((extend G z (physicalEdge G e) : ℤ) : ℝ)) +
      (∑ u, ((if ((augment G).edge (leafEdge G u)).2 = physicalVertex G v then (1:ℝ) else 0) -
      (if ((augment G).edge (leafEdge G u)).1 = physicalVertex G v then 1 else 0)) *
      ((extend G z (leafEdge G u) : ℤ) : ℝ)) = 0
    have same (a b : Fin G.nV) : physicalVertex G a = physicalVertex G b ↔ a = b :=
      ⟨fun h => Sum.inl.inj (finSumFinEquiv.injective h),congrArg (physicalVertex G)⟩
    have diff (a b : Fin G.nV) : leafVertex G a ≠ physicalVertex G b :=
      fun h => Sum.noConfusion (finSumFinEquiv.injective h)
    simp only [physical_edge,leaf_edge,extend_physical,extend_leaf,same,diff,if_false,
      zero_sub,neg_mul,ite_mul,one_mul,zero_mul,Finset.sum_neg_distrib,
      Finset.sum_ite_eq',Finset.mem_univ,if_true,zero,Bool.false_eq_true,cast_imbalance]
    exact add_neg_cancel _
  · exact False.elim (ordinary (.inr v) rfl)

/-- Exact common scaling is performed once for each input coordinate. -/
def denominator (G : Network n m) (z : Fin G.nE → ℚ) := ∏ e, (z e).den

def integerEdge (G : Network n m) (z : Fin G.nE → ℚ) (e : Fin G.nE) : ℤ :=
  ((denominator G z / (z e).den : ℕ) : ℤ) * (z e).num

theorem denominator_pos (G : Network n m) (z : Fin G.nE → ℚ) : 0 < denominator G z :=
  Finset.prod_pos fun e _ => (z e).den_pos

private theorem cleared (G : Network n m) (z : Fin G.nE → ℚ) (e : Fin G.nE) :
    (integerEdge G z e : ℚ) = (denominator G z : ℚ)*z e := by
  have dvd : (z e).den ∣ denominator G z := Finset.dvd_prod_of_mem _ (Finset.mem_univ e)
  have hg := Nat.div_mul_cancel dvd
  have hh : ((denominator G z / (z e).den : ℕ) : ℚ) * (z e).den = denominator G z := by exact_mod_cast hg
  have hq := (div_eq_iff (show ((z e).den : ℚ) ≠ 0 by exact_mod_cast (z e).den_nz)).mp (z e).num_div_den
  rw [← hh]
  simp only [integerEdge,Int.cast_mul,Int.cast_natCast]
  rw [hq]
  ring

private theorem scaled (G : Network n m) (z : Fin G.nE → ℚ) (e : Fin (G.nE+G.nV)) :
    ((extend G (integerEdge G z) e : ℤ) : ℚ) = (denominator G z : ℚ)*extend G z e := by
  obtain ⟨u,rfl⟩ := finSumFinEquiv.surjective e
  rcases u with e|v
  · change ((extend G (integerEdge G z) (physicalEdge G e) : ℤ) : ℚ) = _ * extend G z (physicalEdge G e)
    simpa only [extend_physical] using cleared G z e
  · change ((extend G (integerEdge G z) (leafEdge G v) : ℤ) : ℚ) = _ * extend G z (leafEdge G v)
    simp only [extend_leaf]
    split <;> rename_i eqn
    · simp
    · simp only [imbalance,Int.cast_sum,Int.cast_mul,Int.cast_sub,apply_ite Int.cast,
        Int.cast_one,Int.cast_zero,cleared,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

private def counts (G : Network n m) (z : Fin G.nE → ℚ) :=
  let D := denominator G z
  let amounts := Vector.ofFn (fun e => ((D / (z e).den : ℕ) : ℤ) * (z e).num)
  let read (e : Fin G.nE) := amounts[e.val]
  have same : read = integerEdge G z := by funext e; simp [read,amounts,D,integerEdge]
  let run := ReverseSupport.decompose (augment G) (extend G read) (conserved G _)
  let target := extend G (integerEdge G z)
  have eq : extend G read = target := congrArg (extend G) same
  (⟨run.val,eq ▸ run.property,run.searchOps,run.search_cost⟩ :
    SignedPeeling (augment G) target (16*(1+(augment G).nE+(augment G).nV)^2))

def routes (G : Network n m) (z : Fin G.nE → ℚ) : List (Route (augment G) × ℚ) :=
  let D := denominator G z
  (counts G z).val.map fun a => (a.1, (a.2:ℚ)/D)

/-- Same paths as the oracle consumes, with the cumulative finder counter. -/
def routesWithSearchCost (G : Network n m) (z : Fin G.nE → ℚ) :=
  let run := counts G z
  let D := denominator G z
  (run.val.map (fun a => (a.1,(a.2:ℚ)/D)), run.searchOps)

theorem routesWithSearchCost_spec (G : Network n m) (z : Fin G.nE → ℚ) :
    (routesWithSearchCost G z).1 = routes G z ∧ (routesWithSearchCost G z).2 ≤
      (G.nE+G.nV+1) * (16*(1+(G.nE+G.nV)+(G.nV+G.nV))^2) := by
  refine ⟨rfl,(counts G z).search_cost.trans ?_⟩
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (counts G z).property.2.2.1 1)

def searchOps (G : Network n m) (z : Fin G.nE → ℚ) := (counts G z).searchOps

theorem searchOps_le (G : Network n m) (z : Fin G.nE → ℚ) :
    searchOps G z ≤ 16*(G.nE+G.nV+1)*(1+G.nE+3*G.nV)^2 := by
  calc
    _ ≤ (G.nE+G.nV+1) * (16*(1+(G.nE+G.nV)+(G.nV+G.nV))^2) :=
      (routesWithSearchCost_spec G z).2
    _ = _ := by ring

theorem routes_count (G : Network n m) (z : Fin G.nE → ℚ) :
    (routes G z).length ≤ G.nE+G.nV := by
  rw [routes,List.length_map]
  exact (counts G z).property.2.2.1

theorem routes_positive (G : Network n m) (z : Fin G.nE → ℚ) :
    ∀ a ∈ routes G z, 0 < a.2 := by
  intro _ h
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
  have pos := (counts G z).property.2.2.2 b hb
  exact div_pos (by exact_mod_cast pos) (by exact_mod_cast denominator_pos G z)

private theorem load_cast {N M : ℕ} {H : Network N M} (xs : Counts H) (e : Fin H.nE) :
    (((xs.map fun a => if a.1.uses e then (a.2:ℚ) else 0).sum : ℚ) : ℝ) = load (interpret 1 xs) e := by
  induction xs with
  | nil => simp [load,interpret]
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons,Rat.cast_add,ih]
    simp [load,interpret,apply_ite Rat.cast]

theorem routes_load (G : Network n m) (z : Fin G.nE → ℚ) (e : Fin (G.nE+G.nV)) :
    ((routes G z).map fun a => if a.1.uses e then a.2 else 0).sum ≤ |extend G z e| := by
  let xs := (counts G z).val
  let j := extend G (integerEdge G z)
  have integral := (counts G z).property.1 e
  rw [← load_cast] at integral
  have bound : (xs.map fun a => if a.1.uses e then (a.2:ℚ) else 0).sum ≤ |(j e : ℚ)| := by
    exact_mod_cast integral
  have D : 0 < (denominator G z : ℚ) := by exact_mod_cast denominator_pos G z
  have scaled_abs : |(j e : ℚ)| = (denominator G z:ℚ)*|extend G z e| := by
    rw [scaled,abs_mul,abs_of_pos D]
  rw [scaled_abs] at bound
  have term (a : Route (augment G) × ℕ) :
      (if a.1.uses e then (a.2:ℚ)/denominator G z else 0) =
      (if a.1.uses e then (a.2:ℚ) else 0) * (denominator G z:ℚ)⁻¹ := by
    split <;> simp [div_eq_mul_inv]
  change ((xs.map _).map _).sum ≤ _
  simp only [List.map_map,Function.comp_def,term]
  rw [List.sum_map_mul_right xs (fun a => if a.1.uses e then (a.2:ℚ) else 0) _,←div_eq_mul_inv]
  apply (div_le_iff₀ D).mpr
  rwa [mul_comm _ (denominator G z : ℚ)]

private theorem pay_cast {N M : ℕ} {H : Network N M} (xs : Counts H) (p : Fin H.nV → ℚ) :
    (((xs.map fun a => (p (H.terminal a.1.dst)-p (H.terminal a.1.src))*(a.2:ℚ)).sum : ℚ) : ℝ) =
    ((interpret 1 xs).map fun a => ((p (H.terminal a.1.dst):ℝ)-(p (H.terminal a.1.src):ℝ))*a.2).sum := by
  induction xs with
  | nil => simp [interpret]
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons,Rat.cast_add,ih]
    simp [interpret]

/-- Every vertex test function has exactly the same signed endpoint payoff
on the rational rows as on the input edge flow with its pendant correction. -/
theorem routes_endpoints (G : Network n m) (z : Fin G.nE → ℚ) (p : Fin (G.nV+G.nV) → ℚ) :
    ((routes G z).map fun a =>
      (p ((augment G).terminal a.1.dst)-p ((augment G).terminal a.1.src))*a.2).sum =
    ∑ e : Fin (G.nE+G.nV), (p (((augment G).edge e).2)-p (((augment G).edge e).1))*extend G z e := by
  let xs := (counts G z).val
  let j := extend G (integerEdge G z)
  let f (e : Fin (G.nE+G.nV)) := p (((augment G).edge e).2)-p (((augment G).edge e).1)
  let q (a : Route (augment G) × ℕ) :=
    (p ((augment G).terminal a.1.dst)-p ((augment G).terminal a.1.src))*(a.2:ℚ)
  have eqn := (counts G z).property.2.1 (fun v => (p v : ℝ))
  change _ = ((interpret 1 xs).map fun a => ((p ((augment G).terminal a.1.dst):ℝ) -
    (p ((augment G).terminal a.1.src):ℝ))*a.2).sum at eqn
  rw [←pay_cast xs p] at eqn
  have raw : (xs.map q).sum = ∑ e, f e*(j e : ℚ) := by
    apply Rat.cast_injective (α:=ℝ)
    simpa only [q,f,Rat.cast_sum,Rat.cast_mul,Rat.cast_sub,Rat.cast_intCast,gradient] using eqn.symm
  have D : (denominator G z : ℚ) ≠ 0 := by exact_mod_cast (denominator_pos G z).ne'
  have term (a : Route (augment G) × ℕ) :
      (p ((augment G).terminal a.1.dst)-p ((augment G).terminal a.1.src))*((a.2:ℚ)/denominator G z) =
      q a * (denominator G z:ℚ)⁻¹ := by dsimp [q]; ring
  change ((xs.map _).map _).sum = ∑ e, f e * extend G z e
  simp only [List.map_map,Function.comp_def,term,List.sum_map_mul_right,raw,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  rw [show (j e : ℚ) = (denominator G z:ℚ)*extend G z e from scaled G z e]
  field_simp; ring

def liftVertex (G : Network n m) (P : Fin G.nV → ℚ) (v : Fin (G.nV+G.nV)) : ℚ :=
  Sum.elim P P (finSumFinEquiv.symm v)

@[simp] theorem lift_physical (G : Network n m) (P : Fin G.nV → ℚ) (v) :
    liftVertex G P (physicalVertex G v) = P v := by simp [liftVertex,physicalVertex]
@[simp] theorem lift_leaf (G : Network n m) (P : Fin G.nV → ℚ) (v) :
    liftVertex G P (leafVertex G v) = P v := by simp only [liftVertex,leafVertex,Equiv.symm_apply_apply,Sum.elim_inr]

/-- A physical vertex price extended to its leaf has zero pendant gradient. -/
theorem routes_terminal_payoff (G : Network n m) (z : Fin G.nE → ℚ) (P : Fin G.nV → ℚ) :
    ((routes G z).map fun a =>
      (liftVertex G P ((augment G).terminal a.1.dst) -
       liftVertex G P ((augment G).terminal a.1.src))*a.2).sum =
    ∑ e, (P (G.edge e).2 - P (G.edge e).1)*z e := by
  rw [routes_endpoints,←finSumFinEquiv.sum_comp,Fintype.sum_sum_type]
  change (∑ e, (liftVertex G P (((augment G).edge (physicalEdge G e)).2) -
    liftVertex G P (((augment G).edge (physicalEdge G e)).1))*extend G z (physicalEdge G e)) +
    (∑ v, (liftVertex G P (((augment G).edge (leafEdge G v)).2) -
      liftVertex G P (((augment G).edge (leafEdge G v)).1))*extend G z (leafEdge G v)) = _
  simp

/-- A zero-valued helper endpoint does not change the flow objective when
the vertex price vanishes at every ordinary vertex. -/
theorem routes_terminal_payoff_zero_leaf (G : Network n m) (z : Fin G.nE → ℚ)
    (P : Fin G.nV → ℚ) (p : Fin (G.nV+G.nV) → ℚ)
    (physical : ∀ v, p (physicalVertex G v) = P v)
    (leaf : ∀ v, p (leafVertex G v) = 0)
    (ordinary : ∀ v, fixed G v = false → P v = 0) :
    ((routes G z).map fun a => (p ((augment G).terminal a.1.dst) -
      p ((augment G).terminal a.1.src))*a.2).sum =
    ∑ e, (P (G.edge e).2 - P (G.edge e).1)*z e := by
  rw [routes_endpoints,←finSumFinEquiv.sum_comp,Fintype.sum_sum_type]
  change (∑ e, (p (((augment G).edge (physicalEdge G e)).2) -
    p (((augment G).edge (physicalEdge G e)).1))*extend G z (physicalEdge G e)) +
    (∑ v, (p (((augment G).edge (leafEdge G v)).2) -
      p (((augment G).edge (leafEdge G v)).1))*extend G z (leafEdge G v)) = _
  have vanish (v : Fin G.nV) : (0 - P v)*(if fixed G v then 0 else imbalance G z v) = 0 := by
    cases h : fixed G v <;> simp [h,ordinary v]
  simp only [physical_edge,leaf_edge,extend_physical,extend_leaf,physical,leaf,vanish,
    Finset.sum_const_zero,add_zero]

/-- The signed endpoint flux at a private leaf is exactly the signed ordinary
imbalance. Its total traversing mass is bounded by the absolute imbalance. -/
theorem routes_leaf_balance (G : Network n m) (z : Fin G.nE → ℚ) (v : Fin G.nV) :
    ((routes G z).map fun a =>
      ((if a.1.dst = .inr v then (1:ℚ) else 0) - (if a.1.src = .inr v then 1 else 0))*a.2).sum =
    (if fixed G v then 0 else imbalance G z v) := by
  let p (u : Fin (G.nV+G.nV)) : ℚ := if u = leafVertex G v then 1 else 0
  have h := routes_endpoints G z p
  have index (t : Terminal (n+m) G.nV) : p ((augment G).terminal t) =
      if t = .inr v then 1 else 0 := by
    dsimp only [p]
    rw [← leaf_terminal]
    simp only [(augment G).terminal_injective.eq_iff]
  have phys (u : Fin G.nV) : p (physicalVertex G u) = 0 := by
    exact if_neg (fun eq => Sum.noConfusion (finSumFinEquiv.injective eq))
  have leaf (u : Fin G.nV) : p (leafVertex G u) = if u = v then 1 else 0 := by
    simp only [p,leafVertex,finSumFinEquiv.injective.eq_iff,Sum.inr.injEq]
  simp only [index] at h
  rw [h,←finSumFinEquiv.sum_comp,Fintype.sum_sum_type]
  change (∑ e, (p (((augment G).edge (physicalEdge G e)).2) - p (((augment G).edge (physicalEdge G e)).1)) *
    extend G z (physicalEdge G e)) + (∑ u, (p (((augment G).edge (leafEdge G u)).2) -
    p (((augment G).edge (leafEdge G u)).1))*extend G z (leafEdge G u)) = _
  simp only [physical_edge,leaf_edge,phys,leaf,sub_self,zero_mul,Finset.sum_const_zero,
    zero_add,sub_zero,ite_mul,one_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true,extend_leaf]

/-- Total space occupied by the augmented path edge IDs before projection. -/
theorem emitted_steps (G : Network n m) (z : Fin G.nE → ℚ) :
    ((routes G z).map fun a => a.1.steps.length).sum ≤ (G.nE+G.nV)*(2*G.nV) := by
  have bound (xs : List (Route (augment G) × ℚ)) :
      (xs.map fun a => a.1.steps.length).sum ≤ xs.length * (2*G.nV) := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      have sz := a.1.simple.length_le_card
      simp only [List.length_cons,List.length_map,Fintype.card_fin] at sz
      change a.1.steps.length + 1 ≤ G.nV+G.nV at sz
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      exact (Nat.add_le_add (by omega : a.1.steps.length ≤ 2*G.nV) ih).trans_eq (by ring)
  exact (bound _).trans (Nat.mul_le_mul_right _ (routes_count G z))

end Multiflow.DoubleClique.LeakDecomposition

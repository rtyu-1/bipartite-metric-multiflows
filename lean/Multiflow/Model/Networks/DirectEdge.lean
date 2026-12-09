import Multiflow.Existence.Splitting.SaturatedTerminals

/-! # Deleting a direct supply edge between saturated true terminals

The residual uses the original vertex and edge identifiers. It assigns
capacity zero to the selected edge and subtracts twice that capacity
from its commodity numerator in the enlarged class.
-/
namespace Multiflow.SaturatedTerminals

private theorem ends_ne (G : Instance) (k : Commodity) : G.source k ≠ G.target k := by
  intro eq
  have hh := (G.terminal_injective eq).2
  have ne (p : Pair) : p.left ≠ p.right := by cases p <;> decide
  exact ne _ hh

private theorem commodity_unique {G : Instance} {j k : Commodity} {e : Fin G.nE}
    (old : G.Joins e (G.source k) (G.target k)) (new : G.Joins e (G.source j) (G.target j)) :
    j = k := by
  have idx (p q : Pair) :
      (p.left = q.left ∧ p.right = q.right ∨ p.left = q.right ∧ p.right = q.left) → p = q := by
    cases p <;> cases q <;> decide
  rcases j with ⟨b,p⟩
  rcases k with ⟨c,q⟩
  rcases old with h | h <;> rcases new with d | d <;> rw [h] at d <;>
    obtain ⟨hs,ht⟩ := Prod.mk.inj d <;>
    obtain ⟨xs,ys⟩ := G.terminal_injective hs <;> obtain ⟨xt,yt⟩ := G.terminal_injective ht <;>
    congr 1 <;> first | exact xs.symm | apply idx; tauto

def withoutDirect (G : Instance) (e : Fin G.nE) (k : Commodity) : Instance :=
  G.withData (fun f => if f = e then 0 else G.capacity f)
    (fun j => if j = k then G.demand k - 2 * G.capacity e else G.demand j)

private def retain {G : Instance} (e : Fin G.nE) (F : RealStock G) :=
  F.filter fun x => !(x.1.uses e)

private theorem retained_quota {G : Instance} (F : RealStock G) (e : Fin G.nE) (k : Commodity)
    (nn : ∀ x ∈ F, 0 ≤ x.2) (only : ∀ x ∈ F, 0 < x.2 → x.1.uses e = true → x.1.commodity = k)
    (j : Commodity) :
    F.amount j = RealStock.amount (retain e F) j + (if k = j then F.load e else 0) := by
  induction F with
  | nil => simp [retain,RealStock.amount,Stock.amount,RealStock.load,Stock.load,Stock.weightWhere]
  | cons x rest ih =>
    rcases x with ⟨p,w⟩
    have tail := ih (fun x hx => nn x (List.mem_cons_of_mem _ hx))
      (fun x hx => only x (List.mem_cons_of_mem _ hx))
    have wpos := nn (p,w) (by simp)
    change 0 ≤ w at wpos
    by_cases use : p.uses e = true
    · by_cases zero : w = 0
      · simpa [retain,RealStock.amount,Stock.amount,RealStock.load,Stock.load,Stock.weightWhere,use,zero] using tail
      · have pk : p.commodity = k := only (p,w) (by simp) (lt_of_le_of_ne wpos (Ne.symm zero)) use
        by_cases eq : k = j
        · simpa [retain,RealStock.amount,Stock.amount,RealStock.load,Stock.load,
            Stock.weightWhere,use,pk,eq,add_comm,add_left_comm,add_assoc] using
            congrArg (fun a : ℝ => w + a) tail
        · simpa [retain,RealStock.amount,Stock.amount,RealStock.load,Stock.load,
            Stock.weightWhere,use,pk,eq] using tail
    · by_cases eq : p.commodity = j
      · simpa [retain,RealStock.amount,Stock.amount,RealStock.load,Stock.load,Stock.weightWhere,
          use,eq,add_assoc] using congrArg (fun a : ℝ => w + a) tail
      · simpa [retain,RealStock.amount,Stock.amount,RealStock.load,Stock.load,Stock.weightWhere,use,eq] using tail

private theorem retained_edges {G : Instance} (F : RealStock G) (e f : Fin G.nE)
    (nn : ∀ x ∈ F, 0 ≤ x.2) :
    RealStock.load (retain e F) e = 0 ∧ RealStock.load (retain e F) f ≤ F.load f := by
  induction F with
  | nil => simp [retain,RealStock.load,Stock.load,Stock.weightWhere]
  | cons x tail ih =>
    rcases x with ⟨p,w⟩
    obtain ⟨clear,hcap⟩ := ih (fun x h => nn x (List.mem_cons_of_mem _ h))
    have hn : 0 ≤ w := nn (p,w) (by simp)
    simp only [retain,RealStock.load,Stock.load] at *
    by_cases hu : p.uses e = true <;> by_cases hv : p.uses f = true <;>
      simp [List.filter_cons,hu,hv,Stock.weightWhere,clear] <;> linarith only [hn,hcap]

/-- A feasible stock physically ships all capacity of this direct edge
on the one-edge route for exactly the commodity of its two ends.
Filtering those shipments yields a fractionally feasible residual. -/
theorem delete_direct_fractional {G : Instance} (e : Fin G.nE) (k : Commodity)
    (edge : G.Joins e (G.source k) (G.target k))
    (hu : 2 * G.supplyDegree (G.source k) = G.demandDegree (G.source k))
    (hv : 2 * G.supplyDegree (G.target k) = G.demandDegree (G.target k))
    (feasible : Enlarged.FractionallyFeasible G) :
    2 * G.capacity e ≤ G.demand k ∧ Enlarged.FractionallyFeasible (withoutDirect G e k) := by
  obtain ⟨F,nn,q,c⟩ := feasible
  obtain ⟨es,nu⟩ := saturation_real _ hu F nn q c
  have nv := (saturation_real _ hv F nn q c).2
  have full := es e (meets_first edge)
  have only (x) (hx : x ∈ F) (hp : 0 < x.2) (used : x.1.uses e = true) : x.1.commodity = k :=
    commodity_unique edge (forced_direct (ends_ne G k) edge x.1 used (nu _ hx hp) (nv _ hx hp)).1
  have keep_nn (x) (hx : x ∈ retain e F) := nn x (List.mem_of_mem_filter hx)
  have qr := retained_quota F e k nn only k
  simp only [if_true, full] at qr
  have nonneg (r : RealStock G) (nr : ∀ x ∈ r, 0 ≤ x.2) (keep : Route G → Bool) :
      0 ≤ Stock.weightWhere r keep := by
    induction r with
    | nil => simp [Stock.weightWhere]
    | cons x rest ih =>
      have hw := nr x (by simp)
      have ht := ih (fun y hy => nr y (List.mem_cons_of_mem _ hy))
      simp only [Stock.weightWhere]
      split <;> simp [add_nonneg hw ht,ht]
  have positive : 0 ≤ RealStock.amount (retain e F) k := nonneg _ keep_nn _
  have bound : 2 * G.capacity e ≤ G.demand k := by
    have rr : (2:ℝ) * G.capacity e ≤ G.demand k := by linarith only [qr,q k,positive]
    exact_mod_cast rr
  refine ⟨bound,?_⟩
  let c' := fun f => if f = e then 0 else G.capacity f
  let d' := fun j => if j = k then G.demand k - 2 * G.capacity e else G.demand j
  let R : RealStock (withoutDirect G e k) := (retain e F).map fun x => (x.1.withData c' d',x.2)
  have stock (keep : Route (withoutDirect G e k) → Bool) :
      Stock.weightWhere R keep = Stock.weightWhere (retain e F) (fun p => keep (p.withData c' d')) :=
    Stock.weightWhere_map (retain e F) (fun p => p.withData c' d') (id : ℝ → ℝ) rfl (fun _ _ => rfl) keep
  refine ⟨R,?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,m,rfl⟩ := List.mem_map.mp hx
    exact keep_nn y m
  · intro j
    change 2 * Stock.weightWhere R _ = (d' j : ℝ)
    rw [stock]
    change 2 * RealStock.amount (retain e F) j = (d' j : ℝ)
    by_cases eq : j = k
    · subst j
      simp only [d',if_true,Nat.cast_sub bound,Nat.cast_mul,Nat.cast_ofNat]
      linarith only [qr,q k]
    · have x := retained_quota F e k nn only j
      simp only [Ne.symm eq,if_false,add_zero] at x
      simpa only [d',eq,if_false,← x] using q j
  · intro f
    change Stock.weightWhere R _ ≤ (c' f : ℝ)
    rw [stock]
    change RealStock.load (retain e F) f ≤ (c' f : ℝ)
    have he := retained_edges F e f nn
    by_cases eq : f = e
    · subst f; simp [c',he.1]
    · simpa [c',eq] using he.2.trans (c f)

/-- Restore the deleted edge by a single physical one-edge shipment on the
original half grid. No capacity on any parallel edge is used. -/
theorem restore_direct_half {G : Instance} (e : Fin G.nE) (k : Commodity)
    (edge : G.Joins e (G.source k) (G.target k)) (bound : 2 * G.capacity e ≤ G.demand k)
    (solution : Enlarged.HalfIntegrallyFeasible (withoutDirect G e k)) :
    Enlarged.HalfIntegrallyFeasible G := by
  obtain ⟨T,qt,ct⟩ := solution
  let c' := fun f => if f = e then 0 else G.capacity f
  let d' := fun j => if j = k then G.demand k - 2 * G.capacity e else G.demand j
  let B : NatStock G := T.map fun x => (x.1.forgetData,x.2)
  have stock (keep : Route G → Bool) :
      Stock.weightWhere B keep = Stock.weightWhere T (fun p => keep p.forgetData) :=
    Stock.weightWhere_map T Route.forgetData (id : Nat → Nat) rfl (fun _ _ => rfl) keep
  have amounts (j : Commodity) : B.amount j = d' j := (stock _).trans (qt j)
  have loads (f : Fin G.nE) : B.load f ≤ 2 * c' f := (stock _).le.trans (ct f)
  let direct : Route G := ⟨k,[(e,G.target k)],⟨edge,rfl⟩,by simp [ends_ne G k]⟩
  refine ⟨(direct,2*G.capacity e)::B,?_,?_⟩
  · intro j
    change (if decide (k = j) then 2 * G.capacity e else 0) + B.amount j = _
    rw [amounts]
    by_cases eq : j = k
    · subst j; simp only [d',decide_true,if_true]; omega
    · simp [d',eq,Ne.symm eq]
  · intro f
    change (if direct.uses f then 2 * G.capacity e else 0) + B.load f ≤ 2 * G.capacity f
    have hc := loads f
    by_cases eq : f = e
    · subst f; simp [c'] at hc; simp [direct,Route.uses,hc]
    · simpa [direct,Route.uses,List.contains_iff_mem,c',eq,Ne.symm eq] using hc

theorem degree_deltas {G : Instance} (e : Fin G.nE) (k : Commodity)
    (edge : G.Joins e (G.source k) (G.target k)) (bound : 2 * G.capacity e ≤ G.demand k)
    (v : Fin G.nV) :
    let H := withoutDirect G e k
    H.supplyDegree v + G.capacity e * incidences G v e = G.supplyDegree v ∧
      H.demandDegree v + 2 * (G.capacity e * incidences G v e) = G.demandDegree v := by
  let H := withoutDirect G e k
  have incEq : incidences G v e = endpoints G v k := by
    rcases edge with h | h <;> simp [incidences,endpoints,h,add_comm]
  constructor
  · rw [← supply_charge,← supply_charge]
    change (∑ f, (if f = e then 0 else G.capacity f) * incidences G v f) + _ = _
    have extra : ∑ f, (if f = e then G.capacity e * incidences G v e else 0) =
        G.capacity e * incidences G v e := by simp
    rw [← extra,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro f _
    by_cases eq : f=e <;> simp [eq]
  · rw [← demand_charge, ← demand_charge, incEq]
    let extra := fun j => if j = k then 2*(G.capacity e * endpoints G v k) else 0
    have total : (Commodity.all.map extra).sum = 2*(G.capacity e * endpoints G v k) := by
      rcases k with ⟨b,q⟩; cases b <;> cases q <;> simp [extra,Commodity.all]
    rw [← total,← List.sum_map_add]
    congr 1
    apply List.map_congr_left
    intro j _
    change (if j=k then G.demand k - 2*G.capacity e else G.demand j) * endpoints G v j + extra j = _
    by_cases eq : j=k
    · subst j
      simp only [if_true,extra]
      rw [← Nat.mul_assoc,← Nat.add_mul,Nat.sub_add_cancel bound]
    · simp [extra,eq]

/-- The residual stays in the same induction class. For positive capacity,
the total physical capacity strictly decreases on the original edge IDs. -/
theorem direct_induction_data {G : Instance} (e : Fin G.nE) (k : Commodity)
    (edge : G.Joins e (G.source k) (G.target k)) (bound : 2 * G.capacity e ≤ G.demand k)
    (positive : 0 < G.capacity e) (deg : Enlarged.IntegralDegrees G) (eu : Enlarged.JointEuler G) :
    let H := withoutDirect G e k
    Enlarged.IntegralDegrees H ∧ Enlarged.JointEuler H ∧ (∑ f, H.capacity f) < ∑ f, G.capacity f := by
  let H := withoutDirect G e k
  refine ⟨?_,?_,?_⟩
  · intro v
    obtain ⟨_,dd⟩ := degree_deltas e k edge bound v
    have old := deg v
    omega
  · intro v
    obtain ⟨sd,dd⟩ := degree_deltas e k edge bound v
    have old := eu v
    omega
  · change (∑ f, if f = e then 0 else G.capacity f) < ∑ f, G.capacity f
    have total : (∑ f, if f = e then 0 else G.capacity f) + G.capacity e = ∑ f, G.capacity f := by
      have extra : ∑ f, (if f = e then G.capacity e else 0) = G.capacity e := by simp
      rw [← extra,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro f _
      by_cases eq : f=e <;> simp [eq]
    omega

/-- The full strict descent used in the enlarged-class induction. -/
theorem direct_descent {G : Instance} (e : Fin G.nE) (k : Commodity)
    (edge : G.Joins e (G.source k) (G.target k)) (positive : 0 < G.capacity e)
    (hu : 2 * G.supplyDegree (G.source k) = G.demandDegree (G.source k))
    (hv : 2 * G.supplyDegree (G.target k) = G.demandDegree (G.target k))
    (deg : Enlarged.IntegralDegrees G) (eu : Enlarged.JointEuler G)
    (feasible : Enlarged.FractionallyFeasible G) :
    let H := withoutDirect G e k
    Enlarged.IntegralDegrees H ∧ Enlarged.JointEuler H ∧ Enlarged.FractionallyFeasible H ∧
    (∑ f, H.capacity f) < ∑ f, G.capacity f ∧
    (Enlarged.HalfIntegrallyFeasible H → Enlarged.HalfIntegrallyFeasible G) := by
  obtain ⟨bound,real⟩ := delete_direct_fractional e k edge hu hv feasible
  obtain ⟨di,ei,smaller⟩ := direct_induction_data e k edge bound positive deg eu
  exact ⟨di,ei,real,smaller,restore_direct_half e k edge bound⟩

end Multiflow.SaturatedTerminals

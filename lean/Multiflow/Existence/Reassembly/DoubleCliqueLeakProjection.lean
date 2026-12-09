import Multiflow.Existence.Reassembly.DoubleCliqueLeakDecomposition
import Multiflow.Algorithm.PathRecovery.DoubleCliqueCoordinateStock
import Multiflow.Algorithm.PathRecovery.DoubleCliqueLastExit

/-! Returning proper terminal routes from the auxiliary leaf graph. Only
rows with two original terminals contribute to the output. Every discarded
mixed row pays for its signed coordinate reward on its unique leaf edge. -/
namespace Multiflow.DoubleClique.LeakProjection
open OptimizedPricing LeakDecomposition
open private sign from Multiflow.Optimization.Pricing.DoubleCliqueOptimizedPricing
open private dropLast_sublist from Multiflow.Existence.Reassembly.DoubleCliqueSewnRoutes
variable {n m : ℕ} {G : Network n m}

def baseVertex (G : Network n m) (u : Fin (G.nV+G.nV)) : Fin G.nV :=
  Sum.elim id id (finSumFinEquiv.symm u)

private theorem base_physical (v : Fin G.nV) : baseVertex G (physicalVertex G v) = v := by
  simp [baseVertex,physicalVertex]

private theorem base_leaf (v : Fin G.nV) : baseVertex G (leafVertex G v) = v := by
  unfold baseVertex leafVertex
  rw [Equiv.symm_apply_apply]
  rfl

private def steps (G : Network n m) :
    List (Fin (G.nE+G.nV) × Fin (G.nV+G.nV)) → List (Fin G.nE × Fin G.nV) :=
  List.filterMap fun (a,u) =>
    match finSumFinEquiv.symm a with
    | .inl e => some (e,baseVertex G u)
    | .inr _ => none

private theorem physical_join {e : Fin G.nE} {u w}
    (h : (augment G).Joins (physicalEdge G e) u w) : G.Joins e (baseVertex G u) (baseVertex G w) ∧
    (∃ x, w = physicalVertex G x) := by
  rcases h with h|h <;> rw [physical_edge] at h <;>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h <;> simp [base_physical,Network.Joins]

private theorem leaf_equal {v : Fin G.nV} {u w}
    (h : (augment G).Joins (leafEdge G v) u w) : baseVertex G u = baseVertex G w := by
  rcases h with h|h <;> rw [leaf_edge] at h <;>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h <;> simp [base_physical,base_leaf]

private abbrev AugSteps (G : Network n m) := List (Fin (G.nE+G.nV) × Fin (G.nV+G.nV))

private theorem down_walk {u v : Fin (G.nV+G.nV)} (xs : AugSteps G)
    (h : (augment G).WalksTo u xs v) : G.WalksTo (baseVertex G u) (steps G xs) (baseVertex G v) := by
  induction xs generalizing u with
  | nil => exact congrArg (baseVertex G) h
  | cons z xs ih =>
    rcases z with ⟨e,w⟩
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective e
    rcases j with e|a
    · have join := (physical_join (e := e) h.1).1
      simpa [steps] using And.intro join (ih h.2)
    · have eq := leaf_equal (v := a) h.1
      simpa [steps,eq] using ih h.2

/-- The lifted arrivals of the surviving steps form a sublist of the auxiliary walk. -/
private theorem vertex_sublist {u v : Fin (G.nV+G.nV)} (xs : AugSteps G)
    (h : (augment G).WalksTo u xs v) :
    ((steps G xs).map (fun z => physicalVertex G z.2)).Sublist (xs.map Prod.snd) := by
  induction xs generalizing u with
  | nil => exact .slnil
  | cons z xs ih =>
    rcases z with ⟨e,w⟩
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective e
    rcases j with e|a
    · obtain ⟨v,rfl⟩ := (physical_join (e := e) h.1).2
      simpa [steps,base_physical] using (ih h.2).cons₂ (physicalVertex G v)
    · simpa [steps] using (ih h.2).cons w

private theorem edge_sublist (xs : AugSteps G) :
    ((steps G xs).map (fun z => physicalEdge G z.1)).Sublist (xs.map Prod.fst) := by
  induction xs with
  | nil => exact .slnil
  | cons z xs ih =>
    obtain ⟨e,w⟩ := z
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective e
    rcases j with e|a
    · simpa [steps,physicalEdge] using ih.cons₂ (physicalEdge G e)
    · simpa [steps,leafEdge] using ih.cons (leafEdge G a)

private def trueRoute (q : Route (augment G)) (s t : Terminal n m)
    (a : q.src = .inl (finSumFinEquiv s)) (b : q.dst = .inl (finSumFinEquiv t)) :
    {r : Route G // r.src = s ∧ r.dst = t ∧
      (r.steps.map (fun z => physicalEdge G z.1)).Sublist (q.steps.map Prod.fst)} := by
  have walk : G.WalksTo (G.terminal s) (steps G q.steps) (G.terminal t) := by
    simpa only [a,b,true_terminal,base_physical] using down_walk _ q.walksTo
  have proper : ∀ v ∈ ((steps G q.steps).map Prod.snd).dropLast, ∀ z, v ≠ G.terminal z := by
    intro v hv z eq
    have h := dropLast_sublist (vertex_sublist _ q.walksTo)
    have lifted : physicalVertex G v ∈ ((steps G q.steps).map (fun z => physicalVertex G z.2)).dropLast := by
      simpa only [List.map_dropLast,List.map_map,Function.comp_def] using
        (List.mem_map_of_mem (f := physicalVertex G) hv)
    exact q.interior _ (h.subset lifted) (.inl (finSumFinEquiv z)) (by simp [eq])
  have ne : s ≠ t := fun eq => q.distinct (by simp [a,b,eq])
  let r := Sewing.lastExitRoute ne _ walk proper
  exact ⟨r.val,r.property.1,r.property.2.1,
    (r.property.2.2.map _).trans (edge_sublist q.steps)⟩

/-- Only original endpoints are eligible for a physical terminal path. -/
def read (q : Route (augment G)) : Option (Route G) :=
  match a : q.src,b : q.dst with
  | .inl s,.inl t =>
    some (trueRoute q (finSumFinEquiv.symm s) (finSumFinEquiv.symm t)
      (by simpa using a) (by simpa using b)).val
  | _,_ => none

private theorem read_true (q : Route (augment G)) (s t : Fin (n+m))
    (hs : q.src = .inl s) (ht : q.dst = .inl t) :
    ∃ r, read q = some r ∧ r.src = finSumFinEquiv.symm s ∧ r.dst = finSumFinEquiv.symm t := by
  let projected := trueRoute q (finSumFinEquiv.symm s) (finSumFinEquiv.symm t)
    (by simpa using hs) (by simpa using ht)
  refine ⟨projected.val,?_,projected.property.1,projected.property.2.1⟩
  unfold read
  split
  · next a b ha hb =>
      obtain rfl := Sum.inl.inj (hs.symm.trans ha)
      obtain rfl := Sum.inl.inj (ht.symm.trans hb)
      rfl
  · simp_all

theorem read_edges {q : Route (augment G)} {r : Route G} (ok : read q = some r) :
    (r.steps.map (fun z => physicalEdge G z.1)).Sublist (q.steps.map Prod.fst) := by
  unfold read at ok
  split at ok
  · cases ok
    exact (trueRoute ..).property.2.2
  · contradiction

theorem read_uses {q : Route (augment G)} {r : Route G} (ok : read q = some r)
    (e : Fin G.nE) (used : r.uses e = true) : q.uses (physicalEdge G e) = true := by
  apply List.contains_iff_mem.mpr
  apply (read_edges ok).subset
  simpa [List.map_map,Function.comp_def] using
    List.mem_map_of_mem (f := physicalEdge G) (List.contains_iff_mem.mp used)

private theorem leaf_incident {e v u} (j : (augment G).Joins e u (leafVertex G v)) : e = leafEdge G v := by
  obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective e
  rcases a with a|a
  · change (augment G).Joins (physicalEdge G a) u (leafVertex G v) at j
    rcases j with h|h <;> rw [physical_edge] at h
    · have k := congrArg Prod.snd h
      exact False.elim (Sum.inl_ne_inr (finSumFinEquiv.injective k))
    · have k := congrArg Prod.fst h
      exact False.elim (Sum.inl_ne_inr (finSumFinEquiv.injective k))
  · change (augment G).Joins (leafEdge G a) u (leafVertex G v) at j
    rcases j with h|h <;> rw [leaf_edge] at h
    · have k := congrArg Prod.snd h
      have eq : a = v := Sum.inr.inj (finSumFinEquiv.injective k)
      subst a; rfl
    · have k := congrArg Prod.fst h
      exact False.elim (Sum.inl_ne_inr (finSumFinEquiv.injective k))

private theorem incident_last {n' m' : ℕ} {H : Network n' m'} {s t} (xs : List (Fin H.nE × Fin H.nV))
    (walk : H.WalksTo s xs t) (ne : s ≠ t) :
    ∃ e x, e ∈ xs.map Prod.fst ∧ H.Joins e x t := by
  induction xs generalizing s with
  | nil => exact (ne walk).elim
  | cons z xs ih =>
    by_cases eq : z.2 = t
    · exact ⟨z.1,s,List.mem_cons_self,eq ▸ walk.1⟩
    · obtain ⟨e,x,he,join⟩ := ih walk.2 eq
      exact ⟨e,x,List.mem_cons_of_mem _ he,join⟩

private theorem leaf_src (q : Route (augment G)) {v} (hv : q.src = .inr v) :
    q.uses (leafEdge G v) = true := by
  have walk := q.walksTo
  cases e : q.steps with
  | nil =>
    rw [e] at walk
    exact (q.distinct ((augment G).terminal_injective walk)).elim
  | cons a xs =>
    rw [e,hv,leaf_terminal] at walk
    have name := leaf_incident (Or.symm walk.1)
    apply List.contains_iff_mem.mpr
    simp [e,name]

private theorem leaf_dst (q : Route (augment G)) {v} (hv : q.dst = .inr v) :
    q.uses (leafEdge G v) = true := by
  obtain ⟨e,x,he,join⟩ := incident_last q.steps q.walksTo (fun eq => q.distinct ((augment G).terminal_injective eq))
  rw [hv,leaf_terminal] at join
  exact List.contains_iff_mem.mpr (leaf_incident join ▸ he)

private def axisPrice (G : Network n m) (i : Coordinate n m) (u : Fin (G.nV+G.nV)) : ℚ :=
  match finSumFinEquiv.symm u with
  | .inl v => (startPotential G i v : ℚ)
  | .inr _ => 0

private def κ (i : Coordinate n m) (a : Fin (n+m)) : ℚ := terminalValue i (finSumFinEquiv.symm a)

private theorem κ_bounds (i : Coordinate n m) (a : Fin (n+m)) : -1 ≤ κ i a ∧ κ i a ≤ 1 := by
  unfold κ
  generalize finSumFinEquiv.symm a = t
  rcases i with _ | (b|b) <;> cases t <;> simp only [terminalValue,sign] <;>
    (try split_ifs) <;> norm_num

private theorem axis_true (i : Coordinate n m) (a : Fin (n+m)) :
    axisPrice G i ((augment G).terminal (.inl a)) = κ i a := by
  obtain ⟨t,rfl⟩ := finSumFinEquiv.surjective a
  rw [true_terminal]
  unfold axisPrice physicalVertex κ
  simp only [Equiv.symm_apply_apply,start_pin]

private theorem axis_leaf (i : Coordinate n m) (v : Fin G.nV) :
    axisPrice G i ((augment G).terminal (.inr v)) = 0 := by
  rw [leaf_terminal]
  unfold axisPrice leafVertex
  rw [Equiv.symm_apply_apply]

private def outputRow (a : Route (augment G) × ℚ) := (read a.1).map fun r => (r,a.2)

private def used (a : Route (augment G) × ℚ) (v : Fin G.nV) :=
  if a.1.uses (leafEdge G v) then a.2 else 0

private def pay (i : Coordinate n m) (a : Route (augment G) × ℚ) :=
  (axisPrice G i ((augment G).terminal a.1.dst) - axisPrice G i ((augment G).terminal a.1.src))*a.2

private theorem price_row (i : Coordinate n m) (q : Route (augment G)) (w : ℚ) (nn : 0 ≤ w) :
    pay i (q,w) ≤ ((outputRow (q,w)).map CoordinateStock.reward).getD 0 + ∑ v, used (q,w) v := by
  have nonneg (v) : 0 ≤ used (q,w) v := by unfold used; split <;> first | exact nn | rfl
  have all : 0 ≤ ∑ v, used (q,w) v := Finset.sum_nonneg (fun v _ => nonneg v)
  have leaf (v) : axisPrice G i (leafVertex G v) = 0 := axis_leaf i v
  cases hs : q.src with
  | inl s =>
    cases ht : q.dst with
    | inl t =>
      have lb := (le_abs_self (terminalValue i (finSumFinEquiv.symm t) -
        terminalValue i (finSumFinEquiv.symm s))).trans (by
          simpa [abs_sub_comm] using terminalValue_le i (finSumFinEquiv.symm s) (finSumFinEquiv.symm t))
      have rat : κ i t - κ i s ≤ (dist (finSumFinEquiv.symm s) (finSumFinEquiv.symm t) : ℚ) := by
        unfold κ; exact_mod_cast lb
      obtain ⟨r,hr,src,dst⟩ := read_true q s t hs ht
      simp only [pay,hs,ht,axis_true,outputRow,hr,Option.map_some,Option.getD_some,CoordinateStock.reward,src,dst]
      change _ ≤ (dist r.src r.dst : ℚ) * w + _
      rw [src,dst]
      exact le_trans (mul_le_mul_of_nonneg_right rat nn) (le_add_of_nonneg_right all)
    | inr v =>
      have hv := Finset.single_le_sum (fun v _ => nonneg v) (Finset.mem_univ v)
      rw [show used (q,w) v = w by simp [used,leaf_dst q ht]] at hv
      have score : -κ i s ≤ 1 := by linarith [(κ_bounds i s).1]
      have one : -κ i s*w ≤ w := by simpa using mul_le_mul_of_nonneg_right score nn
      simpa [pay,hs,ht,axis_true,leaf,axis_leaf,outputRow,read] using one.trans hv
  | inr u =>
    cases ht : q.dst with
    | inl t =>
      have hu := Finset.single_le_sum (fun v _ => nonneg v) (Finset.mem_univ u)
      rw [show used (q,w) u = w by simp [used,leaf_src q hs]] at hu
      have score : κ i t*w ≤ w := by simpa using mul_le_mul_of_nonneg_right (κ_bounds i t).2 nn
      simpa [pay,hs,ht,axis_true,leaf,axis_leaf,outputRow,read] using score.trans hu
    | inr v => simpa [pay,hs,ht,leaf,axis_leaf,outputRow,read] using all

private def outputRows (xs : List (Route (augment G) × ℚ)) := xs.filterMap outputRow

private theorem price_rows (i : Coordinate n m) (xs : List (Route (augment G) × ℚ))
    (nn : ∀ a ∈ xs, 0 ≤ a.2) :
    (xs.map (pay i)).sum ≤ ((outputRows xs).map CoordinateStock.reward).sum +
      ∑ v, (xs.map (fun a => used a v)).sum := by
  induction xs with
  | nil => simp [outputRows]
  | cons a xs ih =>
    have one := price_row i a.1 a.2 (nn a List.mem_cons_self)
    have rest := ih (fun z hz => nn z (List.mem_cons_of_mem _ hz))
    cases hr : outputRow a <;>
      simp only [Prod.eta,hr,Option.map_none,Option.getD_none,Option.map_some,Option.getD_some] at one <;>
      simp at one <;>
      simp [outputRows,List.filterMap_cons,hr,Finset.sum_add_distrib] at rest ⊢ <;> linarith

private theorem output_mass {a : Route (augment G) × ℚ} {r : Route G × ℚ}
    (h : outputRow a = some r) : read a.1 = some r.1 ∧ r.2 = a.2 := by
  obtain ⟨p,hp,eq⟩ := Option.map_eq_some_iff.mp h
  subst r
  exact ⟨hp,rfl⟩

private theorem output_load (xs : List (Route (augment G) × ℚ)) (e : Fin G.nE)
    (nn : ∀ a ∈ xs, 0 ≤ a.2) :
    ((outputRows xs).map (fun a => CoordinateStock.use a e)).sum ≤
      (xs.map (fun a => if a.1.uses (physicalEdge G e) then a.2 else 0)).sum := by
  induction xs with
  | nil => simp [outputRows]
  | cons a xs ih =>
    have rest := ih (fun x hx => nn x (List.mem_cons_of_mem _ hx))
    have pos := nn a List.mem_cons_self
    cases hr : outputRow a with
    | none =>
      have ge : 0 ≤ (if a.1.uses (physicalEdge G e) then a.2 else 0) := by split <;> first | exact pos | rfl
      simpa [outputRows,hr] using add_le_add ge rest
    | some r =>
      obtain ⟨ok,mass⟩ := output_mass hr
      have le : CoordinateStock.use r e ≤ (if a.1.uses (physicalEdge G e) then a.2 else 0) := by
        by_cases used : r.1.uses e = true
        · simp [CoordinateStock.use,used,read_uses ok e used,mass]
        · simp only [CoordinateStock.use,if_neg used]
          split <;> first | exact pos | rfl
      simpa [outputRows,hr] using add_le_add le rest

/-- Physical rational paths for one signed coordinate edge flow. -/
def axisRows (G : Network n m) (z : Fin G.nE → ℚ) := outputRows (routes G z)


/-- The projected physical rows and the support-search count from one
execution of the augmented-graph decomposition. -/
def axisReport (G : Network n m) (z : Fin G.nE → ℚ) :=
  let run := routesWithSearchCost G z
  (outputRows run.1, run.2)

theorem axisReport_rows (G : Network n m) (z : Fin G.nE → ℚ) :
    (axisReport G z).1 = axisRows G z := rfl

theorem axisReport_search (G : Network n m) (z : Fin G.nE → ℚ) :
    (axisReport G z).2 ≤ 16*(G.nE+G.nV+1)*(1+G.nE+3*G.nV)^2 :=
  searchOps_le G z

theorem axisRows_nonneg (G : Network n m) (z : Fin G.nE → ℚ) :
    ∀ r ∈ axisRows G z, 0 ≤ r.2 := by
  intro r hr
  obtain ⟨a,ha,ok⟩ := List.mem_filterMap.mp hr
  rw [(output_mass ok).2]
  exact (routes_positive G z a ha).le

theorem axisRows_count (G : Network n m) (z : Fin G.nE → ℚ) :
    (axisRows G z).length ≤ G.nE + G.nV :=
  (List.length_filterMap_le _ _).trans (routes_count G z)

theorem axisRows_load (G : Network n m) (z : Fin G.nE → ℚ) (e : Fin G.nE) :
    ((axisRows G z).map (fun a => CoordinateStock.use a e)).sum ≤ |z e| := by
  apply (output_load (routes G z) e (fun a h => (routes_positive _ _ _ h).le)).trans
  simpa only [extend_physical] using routes_load G z (physicalEdge G e)

private theorem leaf_work (G : Network n m) (z : Fin G.nE → ℚ) :
    (∑ v, ((routes G z).map (fun a => used a v)).sum) ≤
      ∑ v, (if SparseNewton.fixed G v then 0 else |imbalance G z v|) := by
  apply Finset.sum_le_sum
  intro v _
  have h := routes_load G z (leafEdge G v)
  rw [extend_leaf] at h
  simpa only [used,apply_ite abs,abs_zero] using h

private theorem payoff_eq (G : Network n m) (z : Fin G.nE → ℚ) (i : Coordinate n m) :
    ((routes G z).map (pay i)).sum = ∑ e,
      ((startPotential G i (G.edge e).2 : ℚ) - startPotential G i (G.edge e).1)*z e := by
  apply routes_terminal_payoff_zero_leaf G z (fun v => (startPotential G i v : ℚ)) (axisPrice G i)
  · intro v
    unfold axisPrice physicalVertex
    rw [Equiv.symm_apply_apply]
  · exact axis_leaf i
  · intro v h
    have no : ¬ ∃ t, G.terminal t = v := by simpa [SparseNewton.fixed] using h
    have low : startPotential G i v = 0 :=
      Finset.sum_eq_zero (fun t _ => if_neg (fun ht => no ⟨t,ht⟩))
    simp [low]

theorem axisRows_payoff (G : Network n m) (z : Fin G.nE → ℚ) (i : Coordinate n m) :
    (∑ e, ((startPotential G i (G.edge e).2 : ℚ) - startPotential G i (G.edge e).1) * z e) ≤
      ((axisRows G z).map CoordinateStock.reward).sum +
        ∑ v, (if SparseNewton.fixed G v then 0 else |imbalance G z v|) := by
  rw [← payoff_eq G z i]
  exact (price_rows i (routes G z) (fun a h => (routes_positive _ _ _ h).le)).trans
    (add_le_add_left (leaf_work G z) _)

/-- One signed physical edge vector produces at most one rational row per
original edge or auxiliary leaf. Its terminal reward deficit is bounded by
the whole absolute imbalance on the ordinary physical vertices. -/
theorem axisRows_spec (G : Network n m) (z : Fin G.nE → ℚ) (i : Coordinate n m) :
    let rs := axisRows G z
    (∀ a ∈ rs, 0 ≤ a.2) ∧ rs.length ≤ G.nE + G.nV ∧
      (∀ e, (rs.map (fun a => CoordinateStock.use a e)).sum ≤ |z e|) ∧
      (∑ e, ((startPotential G i (G.edge e).2 : ℚ) - startPotential G i (G.edge e).1)*z e) ≤
        (rs.map CoordinateStock.reward).sum +
          ∑ v, (if SparseNewton.fixed G v then 0 else |imbalance G z v|) :=
  ⟨axisRows_nonneg G z,axisRows_count G z,axisRows_load G z,axisRows_payoff G z i⟩

end Multiflow.DoubleClique.LeakProjection

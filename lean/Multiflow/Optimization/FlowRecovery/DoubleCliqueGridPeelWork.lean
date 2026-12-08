import Multiflow.Algorithm.PathRecovery.DoubleCliqueGridAuxRead
import Multiflow.Optimization.Pricing.DoubleCliqueSparseQueryBudget

/-! Bottleneck and residual arithmetic for integral coordinate peeling.
Every successful reverse search emits its proper route *before* auxiliary
leaf rows are filtered. On that route the number of comparisons made by
the minimum and residual scans depends only on its ordered edges. -/
namespace Multiflow.DoubleClique.GridPeelWork

open GeneratorAssembly RawPaths LineFlow LeakDecomposition OptimizedPricing SparseNewton
open private minimum from Multiflow.Algorithm.LineMetrics.DoubleCliqueLineDecomposeRead
open private remove from Multiflow.Optimization.SupportReduction.DoubleCliqueReverseDecomposition
open private raw keep from Multiflow.Algorithm.FlowAssembly.DoubleCliqueGridProjection


variable {n m : ℕ} {G : Network n m}

private def minFrom {α : Type*} (c : α → ℕ) (start : ℕ) : List α → ℕ × ℕ
  | [] => (start,0)
  | a::as => let rest := minFrom c (min start (c a)) as; (rest.1,rest.2+1)

private theorem minFrom_spec {α : Type*} (c : α → ℕ) (start : ℕ) (as : List α) :
    (minFrom c start as).1 = (as.map c).foldl min start ∧
    (minFrom c start as).2 = as.length := by
  induction as generalizing start with
  | nil => simp [minFrom]
  | cons a as ih => simp [minFrom,(ih _).1,(ih _).2]

def bottleneck (c : E G → ℕ) (es : List (E G)) : Option ℕ × ℕ :=
  match es with
  | [] => (none,0)
  | e::rest => let x := minFrom c (c e) rest; (some x.1,x.2)

theorem bottleneck_spec (c : E G → ℕ) (es : List (E G)) (nonempty : es ≠ []) :
    (bottleneck c es).1 = some (minimum c es nonempty).val ∧
    (bottleneck c es).2 = es.length-1 := by
  cases es with
  | nil => contradiction
  | cons e es =>
    have val : ((e::es).map c).min? = some (minimum c (e::es) nonempty).val := by
      apply (List.min?_eq_some_iff Nat.le_refl min_choice (fun _ _ _ => le_min_iff)).mpr
      obtain ⟨⟨a,ha,eq⟩,least⟩ := (minimum c (e::es) nonempty).property
      exact ⟨List.mem_map.mpr ⟨a,ha,eq⟩,fun a h => by
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
        exact least _ hj⟩
    change some ((es.map c).foldl min (c e)) = _ at val
    simpa only [bottleneck,(minFrom_spec c (c e) es).1,(minFrom_spec c (c e) es).2,List.length_cons,Nat.add_sub_cancel, and_true] using val

private def member {k : ℕ} (e : Fin k) : List (Fin k) → Bool × ℕ
  | [] => (false,0)
  | a::as => if a=e then (true,1) else
      let v := member e as
      (v.1,v.2+1)

private theorem member_spec {k : ℕ} (e : Fin k) (es : List (Fin k)) :
    ((member e es).1 = true ↔ e ∈ es) ∧ (member e es).2 ≤ es.length := by
  induction es with
  | nil => simp [member]
  | cons a es ih =>
    by_cases h : a=e
    · simp [member,h]
    · simp [member,h,Ne.symm h,ih.1]
      omega

private def edgeCharge {k : ℕ} (e : Fin k) (es : List (Fin k)) : ℕ :=
  let p := member e es
  p.2 + if p.1 then 1 else 0

/-- A complete cache of updated residual capacities. Successful tests pay
one natural subtraction. Failed tests retain the original quantity. -/
def residual (c : E G → ℕ) (es : List (E G)) (z : ℕ) : Vector (ℕ × ℕ) G.nE :=
  Vector.ofFn fun e =>
    let p := member e es
    if p.1 then (c e-z,p.2+1) else (c e,p.2)

theorem residual_spec (c : E G → ℕ) (es : List (E G)) (z : ℕ) (e : E G) :
    (residual c es z)[e].1 = remove c es z e ∧
    (residual c es z)[e].2 = edgeCharge e es := by
  have m := (member_spec e es).1
  simp only [residual,Fin.getElem_fin,Vector.getElem_ofFn,remove,edgeCharge]
  cases h : (member e es).1 <;> simp_all

/-- Exact charge for the minimum and complete residual cache on one route. -/
def pathOps (p : Route G) :=
  let es := p.steps.map Prod.fst
  (es.length-1) + ∑ e : E G, edgeCharge e es

theorem pathOps_eq (p : Route G) (c : E G → ℕ) (z : ℕ) :
    let es := p.steps.map Prod.fst
    pathOps p = (bottleneck c es).2 + ∑ e : E G, (residual c es z)[e].2 := by
  have ne : p.steps ≠ [] := by
    intro nil
    have walk := p.walksTo
    rw [nil] at walk
    exact p.distinct (G.terminal_injective walk)
  have ne' : p.steps.map Prod.fst ≠ [] := fun t => ne (List.map_eq_nil_iff.mp t)
  dsimp only [pathOps]
  rw [(bottleneck_spec c _ ne').2]
  apply congrArg (Nat.add ((p.steps.map Prod.fst).length-1))
  exact Finset.sum_congr rfl (fun e _ => (residual_spec c _ z e).2.symm)

private theorem pathOps_bound (p : Route G) : pathOps p ≤ G.nE+G.nE*(G.nE+1) := by
  have len : p.steps.length ≤ G.nE := by
    simpa using (edges_nodup _ p.walksTo p.simple).length_le_card
  have per (e : E G) : edgeCharge e (p.steps.map Prod.fst) ≤ G.nE+1 := by
    have h := (member_spec e (p.steps.map Prod.fst)).2
    rw [List.length_map] at h
    unfold edgeCharge
    dsimp only
    split <;> omega
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun e _ => per e)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at sum
  simpa only [pathOps,List.length_map] using Nat.add_le_add (show p.steps.length-1 ≤ G.nE by omega) sum

/-- Successful iterations emit one route each, with no filtering. The final
flat search performs no minimum or subtraction. -/
def traceOps (rows : Counts G) := (rows.map (fun a => pathOps a.1)).sum

theorem traceOps_cons (p : Route G) (z : ℕ) (rest : Counts G) (c : E G → ℕ) :
    let es := p.steps.map Prod.fst
    traceOps ((p,z)::rest) =
      (bottleneck c es).2 + (∑ e : E G, (residual c es z)[e].2) + traceOps rest := by
  dsimp only
  exact congrArg (·+traceOps rest) (pathOps_eq p c z)

private theorem traceOps_bound (rows : Counts G) :
    traceOps rows ≤ rows.length*(G.nE+G.nE*(G.nE+1)) := by
  induction rows with
  | nil => simp [traceOps]
  | cons x xs ih =>
    simp only [List.length_cons,Nat.succ_mul]
    exact (Nat.add_le_add (pathOps_bound x.1) ih).trans_eq (Nat.add_comm ..)

/-- Both the auxiliary route collection and the final physical rows are read
from one decomposition. The two counters respectively cover reverse search
and bottleneck/residual arithmetic. -/
def fullAxis (G : Network n m) (J : Fin G.nE → ℤ) : (Counts G × ℕ × ℕ) × ℕ :=
  let prepared := GridProjection.rawWithWork G J
  let d := prepared.1
  let projected := GridAuxRead.routeWork d.val
  ((projected.1,d.searchOps,traceOps d.val),prepared.2+projected.2)

def axisReport (G : Network n m) (J : Fin G.nE → ℤ) := (fullAxis G J).1

theorem fullAxis_aux_bound (G : Network n m) (J : Fin G.nE → ℤ) :
    (fullAxis G J).2 ≤ 64*(1+G.nV+G.nE)^2 := by
  let d := raw G J
  have lim := d.property.2.2.1
  have read := (GridAuxRead.routeWork_spec d.val).2.trans
    (Nat.mul_le_mul_right _ lim)
  have prep := GridAuxPrep.prepare_bound G J
  have dir := GridAuxPrep.directedSetup_bound G
  change (GridAuxPrep.prepare G J).ops+GridAuxPrep.directedSetup G+(GridAuxRead.routeWork d.val).2 ≤ _
  change (GridAuxRead.routeWork d.val).2 ≤ (G.nE+G.nV)*(5*G.nV+11*(G.nE+G.nV)+12) at read
  nlinarith only [prep,dir,read,Nat.zero_le (G.nV^2),Nat.zero_le (G.nE*G.nV),Nat.zero_le (G.nE^2)]

theorem axisReport_spec (G : Network n m) (J : Fin G.nE → ℤ) :
    (axisReport G J).1 = GridProjection.axisRows G J ∧
    (axisReport G J).2.1 = (GridProjection.axisReport G J).2 ∧
    (axisReport G J).2.2 ≤ (G.nE+G.nV)*((G.nE+G.nV)+(G.nE+G.nV)*(G.nE+G.nV+1)) :=
  ⟨(GridAuxRead.routeWork_spec _).1,rfl,(traceOps_bound (raw G J).val).trans
    (Nat.mul_le_mul_right _ (raw G J).property.2.2.1)⟩

def peelAllowance (G : Network n m) :=
  let a := G.nE+G.nV
  k n m * (a*(a+a*(a+1)))

theorem coordinates_bound (J : Coordinate n m → Fin G.nE → ℤ) :
    (∑ i : Fin (k n m), (axisReport G (J (number.symm i))).2.2) ≤ peelAllowance G := by
  simpa [peelAllowance] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    (axisReport_spec G (J (number.symm i))).2.2)

theorem peelAllowance_bound (G : Network n m) :
    let s := 1+G.nV+G.nE
    peelAllowance G ≤ 16*s^3*(1+Nat.clog 2 s) := by
  let s := 1+G.nV+G.nE
  let L := 1+Nat.clog 2 s
  have term := QueryBudget.terminal_count G
  have lg {u : ℕ} (h : u ≤ s) : u.log2 ≤ Nat.clog 2 s := by
    rw [Nat.log2_eq_log_two]; exact (Nat.log_mono_right h).trans (Nat.log_le_clog 2 s)
  have kl : 1+k n m ≤ 4*L := by
    have := lg (u:=n) (by dsimp [s]; omega); have := lg (u:=m) (by dsimp [s]; omega)
    dsimp [k,L]; omega
  have deg : G.nE+G.nV+1 ≤ s := by dsimp [s]; omega
  have e : G.nE+G.nV ≤ s := by omega
  have mono := Nat.mul_le_mul e (Nat.add_le_add e (Nat.mul_le_mul e deg))
  have box : s*(s+s*s) ≤ 4*s^3 := by
    obtain ⟨x,hx⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by dsimp [s]; omega)
    rw [hx,Nat.succ_eq_add_one]
    ring_nf
    omega
  have kfit : k n m ≤ 4*L := by exact (Nat.le_add_left ..).trans kl
  exact (Nat.mul_le_mul kfit (mono.trans box)).trans_eq (by ring)

end Multiflow.DoubleClique.GridPeelWork

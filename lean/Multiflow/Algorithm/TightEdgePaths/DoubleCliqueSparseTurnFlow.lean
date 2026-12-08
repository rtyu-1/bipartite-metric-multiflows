import Multiflow.Optimization.Pricing.DoubleCliqueSparseSwitchLift
import Multiflow.Algorithm.LineMetrics.DoubleCliqueLineNumerator

/-! Route weighted, class-labeled turn rows simultaneously. The flow on each
physical wire segment is charged to the marginal of that wire's port. -/
namespace Multiflow.DoubleClique.SparseTurns.SwitchGraph

open FourValent LineFlow
open private number base sum_add from Multiflow.Optimization.Pricing.DoubleCliqueOptimizedSize
open private signs signs_eq from Multiflow.Algorithm.LineMetrics.DoubleCliqueLineNumerator
open private signal abs_signal telescope dot from Multiflow.Algorithm.LineMetrics.DoubleCliqueLineFlow

variable {n m : ℕ} (G : Network n m) (rows : List (Row G))

/-- Numbered endpoint of a wire inside the sparse graph. At an ordinary port
this is also the endpoint of its physical external edge. -/
def wireBase (p : Port G) : Fin (network G rows).nV := number G rows (base G rows p)

/-- Total turn numerator arriving at or departing from the port. -/
def portMarginal (p : Port G) : ℕ :=
  received (fun a => decide (a = p)) rows + sent (fun a => decide (a = p)) rows

private theorem marginal_sum (p : Port G) :
    (∑ i : Fin rows.length,
      ((if (rows.get i).arrival = p then (rows.get i).units else 0) +
        (if (rows.get i).departure = p then (rows.get i).units else 0))) = portMarginal G rows p := by
  simp only [portMarginal,received,sent,decide_eq_true_eq,Finset.sum_add_distrib]
  congr 1 <;> rw [←List.ofFn_getElem_eq_map,Fin.sum_ofFn] <;> rfl

private theorem row_signal (i : Fin rows.length) :
    ∃ j : Fin (network G rows).nE → ℤ,
      (∀ q : Fin (network G rows).nV → ℝ, (∑ f, gradient _ q f * (j f : ℝ)) =
        q (wireBase G rows (rows.get i).departure) - q (wireBase G rows (rows.get i).arrival)) ∧
      (∀ f, |j f| ≤ if segmentOwner G rows f = some (rows.get i).arrival ∨
          segmentOwner G rows f = some (rows.get i).departure then 1 else 0) := by
  obtain ⟨xs,hw,mem⟩ := to_walk (turn_reach G rows i)
  obtain ⟨ys,hy,nd,sub⟩ := Sewing.erase_walk xs hw
  refine ⟨fun f => signs _ f ys, fun q => ?_, fun f => ?_⟩
  · simp_rw [signs_eq]
    exact telescope hy q
  · have h := abs_signal ys (DoubleClique.edges_nodup ys hy nd) f
    have eq : |signs (network G rows) f ys| = if f ∈ ys.map Prod.fst then 1 else 0 := by
      exact_mod_cast (show |(signs (network G rows) f ys : ℝ)| =
        if f ∈ ys.map Prod.fst then (1:ℝ) else 0 by rw [signs_eq]; exact h)
    rw [eq]
    by_cases used : f ∈ ys.map Prod.fst
    · have allowed := mem f ((sub.map Prod.fst).subset used)
      simp only [if_pos used,if_pos allowed,le_refl]
    · simp only [if_neg used]
      split <;> decide

/-- For each class the signed integer flow preserves the potential difference
of every reported turn. The joint absolute load of all classes on each
physical wire is bounded by its port's two marginals. External edges and
parity-closing edges receive zero local flow. -/
theorem simultaneous_turn_flow {k : ℕ} (label : Fin rows.length → Fin k) :
    ∃ J : Fin k → Fin (network G rows).nE → ℤ,
      (∀ c (q : Fin (network G rows).nV → ℝ), (∑ f, gradient _ q f * (J c f : ℝ)) =
        ∑ i : Fin rows.length, if label i = c then
          (q (wireBase G rows (rows.get i).departure) - q (wireBase G rows (rows.get i).arrival)) *
            (rows.get i).units else 0) ∧
      ∀ f, (∑ c, |J c f|) ≤ ((segmentOwner G rows f).elim 0 (portMarginal G rows) : ℕ) := by
  choose j price limits using row_signal G rows
  let part (i : Fin rows.length) (f : Fin (network G rows).nE) : ℤ :=
    j i f * (rows.get i).units
  let J (c : Fin k) (f : Fin (network G rows).nE) : ℤ :=
    ∑ i : Fin rows.length, if label i = c then part i f else 0
  refine ⟨J,?_,?_⟩
  · intro c q
    simp only [J,Int.cast_sum,Int.cast_ite,Int.cast_zero,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    by_cases same : label i = c
    · simp only [same,if_true,part,Int.cast_mul,Int.cast_natCast,← mul_assoc,← Finset.sum_mul]
      rw [price]
    · simp [same]
  · intro f
    have gross : (∑ c, |J c f|) ≤ ∑ i, |part i f| := by
      calc
        _ ≤ ∑ c : Fin k, ∑ i : Fin rows.length, |if label i = c then part i f else 0| :=
          Finset.sum_le_sum fun c _ => Finset.abs_sum_le_sum_abs _ _
        _ = _ := by rw [Finset.sum_comm]; simp [apply_ite abs]
    apply gross.trans
    cases ho : segmentOwner G rows f with
    | none =>
      have zero (i : Fin rows.length) : j i f = 0 := by
        have h := limits i f
        simp [ho] at h
        exact h
      simp [part,zero]
    | some p =>
      change (∑ i, |part i f|) ≤ (portMarginal G rows p : ℤ)
      rw [← marginal_sum, Nat.cast_sum]
      apply Finset.sum_le_sum
      intro i _
      have h := limits i f
      simp only [ho,Option.some.injEq] at h
      simp only [part,abs_mul,abs_of_nonneg (Int.natCast_nonneg _),Nat.cast_add]
      by_cases a : (rows.get i).arrival = p <;> by_cases b : (rows.get i).departure = p
      all_goals
        simp_all only [eq_comm (a := p),or_self,or_true,true_or,ite_true,ite_false,
          Nat.cast_ite,Nat.cast_zero,add_zero,zero_add,false_or,or_false]
      all_goals
        exact (mul_le_mul_of_nonneg_right h (Int.natCast_nonneg _)).trans (by omega)

private theorem group_potential {α σ : Type*} [DecidableEq α] [Fintype α]
    (xs : List σ) (point : σ → α) (units : σ → ℕ) (q : α → ℝ) :
    (xs.map (fun x => q (point x) * units x)).sum =
      ∑ p, q p * (((xs.map (fun x => if point x = p then units x else 0)).sum : ℕ) : ℝ) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,mul_add,Finset.sum_add_distrib,← ih]
    congr 1
    simp [Nat.cast_ite,mul_ite]

/-- The greedy matcher may change the pairing. Every port potential sees
exactly its input departure mass minus its input arrival mass. -/
theorem plan_potential {arr dep : List (Lot (Port G))} (P : Plan arr dep)
    (q : Port G → ℝ) :
    (P.turns.map fun r => (q r.departure - q r.arrival) * r.units).sum =
      (dep.map fun u => q u.port * u.units).sum - (arr.map fun u => q u.port * u.units).sum := by
  have sides (xs : List (Row G)) :
      (xs.map fun r => (q r.departure - q r.arrival) * r.units).sum =
      (xs.map fun r => q r.departure * r.units).sum -
        (xs.map fun r => q r.arrival * r.units).sum := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp only [List.map_cons,List.sum_cons,ih]; ring
  rw [sides]
  congr 1
  · rw [group_potential P.turns Turn.departure Turn.units q,group_potential dep Lot.port Lot.units q]
    apply Finset.sum_congr rfl
    intro p _
    have same := P.sends (fun a => decide (a=p))
    simp only [sent,mass,decide_eq_true_eq] at same
    rw [same]
  · rw [group_potential P.turns Turn.arrival Turn.units q,group_potential arr Lot.port Lot.units q]
    apply Finset.sum_congr rfl
    intro p _
    have same := P.receives (fun a => decide (a=p))
    simp only [received,mass,decide_eq_true_eq] at same
    rw [same]

/-- The total input lane mass at one port, across all directions and keys. -/
def laneMass {κ : Type*} (uses : List (LaneUse κ (Port G))) (p : Port G) : ℕ :=
  (uses.map fun x => (if x.toPort = p then x.units else 0) +
    (if x.fromPort = p then x.units else 0)).sum

private theorem key_mass_le {κ σ : Type*} [DecidableEq κ] (xs : List σ)
    (keys : List κ) (nd : keys.Nodup) (key : σ → κ) (w : σ → ℕ) :
    (keys.map fun k => ((xs.filter fun s => decide (key s = k)).map w).sum).sum ≤ (xs.map w).sum := by
  have count (ks : List κ) (hn : ks.Nodup) (v : κ) (a : ℕ) :
      (ks.map fun k => if v = k then a else 0).sum = if v ∈ ks then a else 0 := by
    induction ks with
    | nil => simp
    | cons k ks ih =>
      obtain ⟨fresh,nd'⟩ := List.nodup_cons.mp hn
      by_cases eq : v = k
      · subst v; simp [ih nd',fresh]
      · simp [ih nd',eq]
  induction xs with
  | nil => simp [List.map_const']
  | cons x xs ih =>
    have step (k : κ) :
        (((x::xs).filter fun s => decide (key s = k)).map w).sum =
          (if key x = k then w x else 0) + ((xs.filter fun s => decide (key s = k)).map w).sum := by
      by_cases h : key x = k <;> simp [h]
    simp only [step,List.map_cons,List.sum_cons]
    rw [sum_add, count keys nd]
    split <;> omega

/-- A wire's two turn marginals charge each incoming and outgoing use of the
original packed table at most once, even if terminal keys were omitted. -/
theorem reports_portMarginal_le {κ : Type*} [DecidableEq κ]
    (uses : List (LaneUse κ (Port G))) (keys : List κ) (nd : keys.Nodup)
    (balance : ∀ a ∈ keys,
      mass (fun _ => true) (arrivals uses a) = mass (fun _ => true) (departures uses a)) (p : Port G) :
    portMarginal G ((reports uses keys balance).flatMap fun r => r.2.1) p ≤ laneMass G uses p := by
  let inc (x : LaneUse κ (Port G)) := if x.toPort = p then x.units else 0
  let out (x : LaneUse κ (Port G)) := if x.fromPort = p then x.units else 0
  let t (x : Port G) := decide (x=p)
  have append (xs ys : List (Row G)) :
      portMarginal G (xs++ys) p = portMarginal G xs p + portMarginal G ys p := by
    simp [portMarginal,received,sent,List.map_append,List.sum_append]; omega
  have blocks (bs : List (κ × List (Row G) × ℕ)) :
      portMarginal G (bs.flatMap fun r => r.2.1) p = (bs.map fun r => portMarginal G r.2.1 p).sum := by
    induction bs with
    | nil => rfl
    | cons r rs ih => simp only [List.flatMap_cons,append,ih,List.map_cons,List.sum_cons]
  have at_key (a : {a // a ∈ keys}) :
      portMarginal G (atSite uses a.val (balance _ a.property)).turns p =
      ((uses.filter fun x => decide (x.toKey=a.val)).map inc).sum +
      ((uses.filter fun x => decide (x.fromKey=a.val)).map out).sum := by
    change received t _ + sent t _ = _
    rw [(atSite uses a.val (balance _ a.property)).receives,
      (atSite uses a.val (balance _ a.property)).sends]
    simp [mass,arrivals,departures,List.map_map,Function.comp_def,inc,out,t]
  rw [blocks]
  simp only [reports,List.map_map,Function.comp_def,at_key,List.attach_map_val]
  rw [sum_add]
  have hi := key_mass_le uses keys nd LaneUse.toKey inc
  have ho := key_mass_le uses keys nd LaneUse.fromKey out
  have same : laneMass G uses p = (uses.map inc).sum + (uses.map out).sum := by
    unfold laneMass
    exact sum_add uses inc out
  rw [same]
  rw [List.attach_map_val (l := keys) (f := fun k => ((uses.filter fun x => decide (x.toKey=k)).map inc).sum),
    List.attach_map_val (l := keys) (f := fun k => ((uses.filter fun x => decide (x.fromKey=k)).map out).sum)]
  exact Nat.add_le_add hi ho

private theorem flat_work {α β : Type*} (xs : List α) (part : α → List β) (pay : β → ℝ) :
    ((xs.flatMap part).map pay).sum = (xs.map fun x => ((part x).map pay).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]

/-- On the exact sparse graph allocated by the greedy reports, the signed
flow for a class realizes the input lane marginals against *every* potential
on the child. Thus re-pairing within a site/class does not change its work. -/
theorem reports_turn_flow {κ : Type*} [DecidableEq κ] {k : ℕ}
    (uses : List (LaneUse κ (Port G))) (keys : List κ) (nd : keys.Nodup) (classOf : κ → Fin k)
    (balance : ∀ a ∈ keys,
      mass (fun _ => true) (arrivals uses a) = mass (fun _ => true) (departures uses a)) :
    let table := (reports uses keys balance).flatMap fun r => r.2.1
    let H := network G table
    ∃ J : Fin k → Fin H.nE → ℤ,
      (∀ c (q : Fin H.nV → ℝ), (∑ f, gradient H q f * (J c f : ℝ)) =
        (keys.map fun a => if classOf a = c then
          ((departures uses a).map fun u => q (wireBase G table u.port) * u.units).sum -
          ((arrivals uses a).map fun u => q (wireBase G table u.port) * u.units).sum else 0).sum) ∧
      ∀ f, (∑ c, |J c f|) ≤ ((segmentOwner G table f).elim 0 (laneMass G uses) : ℕ) := by
  let rep := reports uses keys balance
  let pairs := rep.flatMap fun r => r.2.1.map fun t => (classOf r.1,t)
  let table := pairs.map Prod.snd
  have order : table = rep.flatMap fun r => r.2.1 := by
    simp [table,pairs,List.map_flatMap,List.map_map,Function.comp_def]
  dsimp only
  rw [←order]
  let idx : Fin table.length ≃ Fin pairs.length := finCongr (by simp [table])
  let label (i : Fin table.length) : Fin k := (pairs.get (idx i)).1
  obtain ⟨J,work,load⟩ := simultaneous_turn_flow G table label
  have cap (f : Fin (network G table).nE) :
      (∑ c, |J c f|) ≤ ((segmentOwner G table f).elim 0 (laneMass G uses) : ℕ) := by
    apply (load f).trans
    cases segmentOwner G table f with
    | none => exact le_rfl
    | some p =>
      change (portMarginal G table p : ℤ) ≤ laneMass G uses p
      rw [order]
      exact_mod_cast reports_portMarginal_le G uses keys nd balance p
  refine ⟨J,fun c q => ?_,cap⟩
  let price (r : Row G) := (q (wireBase G table r.departure) - q (wireBase G table r.arrival)) * r.units
  let pay (z : Fin k × Row G) := if z.1 = c then price z.2 else 0
  have ordered_work : (∑ i : Fin table.length,
      if label i = c then price (table.get i) else 0) = (pairs.map pay).sum := by
    calc
      _ = ∑ i : Fin table.length, pay (pairs.get (idx i)) := by
        apply Finset.sum_congr rfl
        intro i _
        simp [pay,label,table,idx]
      _ = ∑ i : Fin pairs.length, pay (pairs.get i) := idx.sum_comp (fun i => pay (pairs.get i))
      _ = _ := by rw [←List.ofFn_getElem_eq_map,Fin.sum_ofFn]; rfl
  rw [work,ordered_work]
  unfold pairs
  rw [flat_work]
  simp only [rep,reports,List.map_map,Function.comp_def]
  rw [←List.attach_map_val (l := keys)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  by_cases sel : classOf a.val = c
  · simpa [pay,sel,price,Function.comp_def] using
      plan_potential G (atSite uses a.val (balance _ a.property)) (fun b => q (wireBase G table b))
  · simp [pay,sel,Function.comp_def,List.map_const']

end Multiflow.DoubleClique.SparseTurns.SwitchGraph

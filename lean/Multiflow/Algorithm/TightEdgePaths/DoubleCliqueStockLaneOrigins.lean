import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueStockLanes
import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueLaneCount
import Multiflow.Algorithm.Certificates.DoubleCliqueReserveCore

/-! A true terminal is a source of a lane from a proper route exactly when it
is the first endpoint of the route. Grouping by the signed coordinate therefore
charges outgoing terminal lane mass to the original route records. -/
namespace Multiflow.DoubleClique.StockLaneOrigins
open StockLanes GeneratorAssembly RawPaths SparseTurns SparseTurns.SwitchGraph
open private emit step key_mem from Multiflow.Algorithm.TightEdgePaths.DoubleCliqueStockLanes
variable {n m : ℕ} (G : Network n m)

def outgoing (xs : List (Record G)) (x : Key G) : ℕ :=
  (xs.map fun a => if a.source = x then a.units else 0).sum

def incoming (xs : List (Record G)) (x : Key G) : ℕ :=
  (xs.map fun a => if a.target = x then a.units else 0).sum

def origin (p : Route G) : Key G := (LaneClass.choose p.src p.dst,G.terminal p.src)

private theorem no_emit (c : Class n m) (w : ℕ) (pos : 0<w) (x : Class n m) (t : Terminal n m)
    (u : Fin G.nV) (es : List (Fin G.nE × Fin G.nV)) (h : u ≠ G.terminal t)
    (interior : ∀ v ∈ (es.map Prod.snd).dropLast, v ≠ G.terminal t) :
    outgoing G (emit G c w pos u es) (x,G.terminal t) = 0 := by
  induction es generalizing u with
  | nil => rfl
  | cons z es ih =>
    obtain ⟨e,v⟩ := z
    have miss : (c,u) ≠ (x,G.terminal t) := fun eq => h (congrArg Prod.snd eq)
    change (if (c,u) = (x,G.terminal t) then w else 0) +
      outgoing G (emit G c w pos v es) (x,G.terminal t) = _
    rw [if_neg miss,zero_add]
    cases es with
    | nil => rfl
    | cons z zs =>
      exact ih v (interior v List.mem_cons_self) (fun a mem => interior a (List.mem_cons_of_mem _ mem))

private theorem one_origin (p : Route G) (w : ℕ) (x : Class n m) (t : Terminal n m) :
    outgoing G (one G p w) (x,G.terminal t) =
      if origin G p = (x,G.terminal t) then w else 0 := by
  by_cases pos : 0<w
  · rw [one,dif_pos pos]
    cases eq : p.steps with
    | nil =>
      have walk := p.walksTo
      rw [eq] at walk
      exact (p.distinct (G.terminal_injective walk)).elim
    | cons z es =>
      obtain ⟨e,v⟩ := z
      let c := LaneClass.choose p.src p.dst
      change (if origin G p = _ then w else 0) + outgoing G (emit G c w pos v es) _ = _
      have tail : outgoing G (emit G c w pos v es) (x,G.terminal t) = 0 := by
        cases es with
        | nil => rfl
        | cons z zs =>
          have prop := p.interior
          rw [eq] at prop
          exact no_emit G c w pos x t v _ (prop v List.mem_cons_self t)
            (fun a ha => prop a (List.mem_cons_of_mem _ ha) t)
      rw [tail,add_zero]
  · have zero : w=0 := by omega
    simp [one,pos,outgoing,zero]

theorem outgoing_terminal (ps : Counts G) (x : Class n m) (t : Terminal n m) :
    outgoing G (lanes G ps) (x,G.terminal t) =
      (ps.map fun a => if origin G a.1 = (x,G.terminal t) then a.2 else 0).sum := by
  induction ps with
  | nil => rfl
  | cons z ps ih =>
    simpa only [lanes,List.flatMap_cons,outgoing,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
      using congrArg₂ (· + ·) (one_origin G z.1 z.2 x t) ih

theorem ordinary_balance (ps : Counts G) (j : Key G) (h : ∀ t, j.2 ≠ G.terminal t) :
    outgoing G (lanes G ps) j = incoming G (lanes G ps) j := by
  have none := (OptimizedPricing.SparseNewton.Prepared.owner_none G j.2).mpr
    (fun ⟨t,eq⟩ => h t eq.symm)
  have loc := (key_mem G j).mpr none
  have eq := (StockLanes.balance G ps j loc).symm
  have same (xs : List (Record G)) :
      mass (fun _ => true) (departures (PhysicalLane.uses G xs) j) = outgoing G xs j ∧
      mass (fun _ => true) (arrivals (PhysicalLane.uses G xs) j) = incoming G xs j := by
    induction xs with
    | nil => simp [outgoing,incoming,mass,departures,arrivals]
    | cons a xs ih =>
      by_cases s : a.source=j <;> by_cases t : a.target=j <;>
        simp [outgoing,incoming,mass,departures,arrivals,PhysicalLane.record,s,t] at ih ⊢
      all_goals exact ih
  rw [(same _).1,(same _).2] at eq
  exact eq

private def owner (ps : Counts G) (i : Fin ps.length) := (origin G (ps.get i).1).swap

private def weight (ps : Counts G) (D : ℕ) (i : Fin ps.length) : ℚ := (ps.get i).2 / (D : ℚ)

private theorem origin_group (ps : Counts G) (D : ℕ) (x : Class n m) (t : Terminal n m) :
    ((outgoing G (lanes G ps) (x,G.terminal t) : ℕ) : ℚ)/D =
    LaneCount.groupBy (owner G ps) (weight G ps D) (G.terminal t,x) := by
  rw [outgoing_terminal]
  let f (a : Route G × ℕ) := if origin G a.1 = (x,G.terminal t) then a.2 else 0
  have sum_eq : (ps.map f).sum = ∑ i : Fin ps.length, f (ps.get i) := by
    conv_lhs => rw [← List.ofFn_get ps]
    simp only [List.map_ofFn, Fin.sum_ofFn, Function.comp_apply]
  rw [show (ps.map fun a => if origin G a.1 = (x,G.terminal t) then a.2 else 0).sum =
      ∑ i : Fin ps.length, f (ps.get i) from sum_eq, Nat.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  by_cases eq : origin G (ps.get i).1 = (x,G.terminal t)
  · simp only [owner,weight,f,eq,if_pos rfl,Prod.swap_prod_mk,if_true]
  · have ne : (origin G (ps.get i).1).swap ≠ (G.terminal t,x) := fun h =>
      eq (congrArg Prod.swap h)
    simp only [owner,weight,f,if_neg eq,if_neg ne,Nat.cast_zero,zero_div]

/-- Raw lanes enter the full-lane cancellation bound through their two
physical marginals. The number of fractional paths bounds all terminal
starts, including in the presence of zero numerators. -/
theorem total_starts (ps : Counts G) (D : ℕ) (pos : 0<D) (small : ∀ z ∈ ps, z.2 ≤ D)
    (term : Fin G.nV → Bool) (fixed : ∀ v, term v = true ↔ ∃ t, G.terminal t = v)
    (f : LaneCount.Cell G (LaneClass.count n m) → ℚ) (nn : ∀ a, 0≤f a)
    (src : ∀ a, LaneCount.groupBy (LaneCount.source G) f a =
      (outgoing G (lanes G ps) a.swap : ℚ)/D)
    (dst : ∀ a, LaneCount.groupBy (LaneCount.target G) f a =
      (incoming G (lanes G ps) a.swap : ℚ)/D) :
    (∑ a, LaneCount.starts term f a) ≤ 2 * LaneClass.count n m * G.nE + ps.length := by
  apply LaneCount.total_starts term f nn (owner G ps) (weight G ps D)
  · intro i
    change 0 ≤ ((ps.get i).2 : ℚ)/D ∧ ((ps.get i).2 : ℚ)/D ≤ 1
    refine ⟨by positivity,?_⟩
    rw [div_le_iff₀ (show (0:ℚ)<D by exact_mod_cast pos),one_mul]
    exact_mod_cast small (ps.get i) (List.get_mem ..)
  · intro a ht
    rw [src,dst,ordinary_balance]
    intro t eq
    have yes := (fixed a.1).mpr ⟨t,eq.symm⟩
    simp_all
  · rintro ⟨v,c⟩ ht
    obtain ⟨t,rfl⟩ := (fixed v).mp ht
    rw [src]; exact origin_group G ps D c t

theorem tails_small (D : ℕ) (pos : 0<D) (ps : Counts G) (a : Route G × ℕ)
    (mem : a ∈ ReserveCore.tails D ps) : a.2 ≤ D := by
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp mem
  exact (Nat.mod_lt _ pos).le

end Multiflow.DoubleClique.StockLaneOrigins

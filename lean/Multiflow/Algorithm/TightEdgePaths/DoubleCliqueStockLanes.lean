import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueLaneClass
import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueSparseLaneFlow

/-! Extract physical lane records from an integer stock. A route keeps the
same signed terminal coordinate from its first edge to its last edge. -/
namespace Multiflow.DoubleClique.StockLanes
open SparseTurns SparseTurns.SwitchGraph GeneratorAssembly RawPaths
open OptimizedPricing.SparseNewton.Prepared (owners owner_some owner_none)
open private owner_port from Multiflow.Optimization.Pricing.DoubleCliqueOptimizedSize
open private ports_injective from Multiflow.Algorithm.TightEdgePaths.DoubleCliqueSparseLaneFlow
variable {n m : ℕ} (G : Network n m)

abbrev Class (n m : ℕ) := Fin (LaneClass.count n m)
abbrev Key := Class n m × Fin G.nV
abbrev Record := PhysicalLane G (Key G)
def pin (a : Key G) : Option (Terminal n m) := (owners G)[a.2.val]
def keys : List (Key G) :=
  ((List.finRange (LaneClass.count n m * G.nV)).map finProdFinEquiv.symm).filter
    (fun a => (pin G a).isNone)

theorem keys_nodup : (keys G).Nodup :=
  ((List.nodup_finRange _).map finProdFinEquiv.symm.injective).filter _

private theorem key_mem (a : Key G) : a ∈ keys G ↔ pin G a = none := by
  simp only [keys,List.mem_filter,Option.isNone_iff_eq_none]
  exact and_iff_right (List.mem_map.mpr ⟨finProdFinEquiv a,List.mem_finRange _,Equiv.symm_apply_apply _ _⟩)

private def step (c : Class n m) (u : Fin G.nV) (e : Fin G.nE) (v : Fin G.nV)
    (w : ℕ) (pos : 0 < w) : Record G :=
  ⟨e,decide ((G.edge e).1 ≠ u),(c,u),(c,v),w,pos⟩

private def emit (c : Class n m) (w : ℕ) (pos : 0 < w) (u : Fin G.nV) :
    List (Fin G.nE × Fin G.nV) → List (Record G)
  | [] => []
  | (e,v)::es => step G c u e v w pos :: emit c w pos v es

def one (p : Route G) (w : ℕ) : List (Record G) :=
  if pos : 0 < w then emit G (LaneClass.choose p.src p.dst) w pos (G.terminal p.src) p.steps else []

def lanes (ps : Counts G) := ps.flatMap (fun a => one G a.1 a.2)

private def boundary (xs : List (Record G)) (q : Key G → ℝ) : ℝ :=
  (xs.map fun a => (q a.target - q a.source) * a.units).sum

private theorem boundary_emit (c : Class n m) (w : ℕ) (pos : 0 < w) (u t : Fin G.nV)
    (es : List (Fin G.nE × Fin G.nV)) (walk : G.WalksTo u es t) (q : Key G → ℝ) :
    boundary G (emit G c w pos u es) q = (q (c,t)-q (c,u))*w := by
  induction es generalizing u with
  | nil => change u=t at walk; subst t; simp [boundary,emit]
  | cons a as ih =>
    obtain ⟨e,v⟩ := a
    change (q (c,v)-q (c,u))*w + boundary G (emit G c w pos v as) q = _
    rw [ih _ walk.2]; ring

theorem boundary_lanes (ps : Counts G) (q : Key G → ℝ) :
    boundary G (lanes G ps) q =
      (ps.map fun a =>
        let c := LaneClass.choose a.1.src a.1.dst
        (q (c,G.terminal a.1.dst) - q (c,G.terminal a.1.src)) * a.2).sum := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    have part : boundary G (one G a.1 a.2) q =
        (q (LaneClass.choose a.1.src a.1.dst,G.terminal a.1.dst) -
          q (LaneClass.choose a.1.src a.1.dst,G.terminal a.1.src)) * a.2 := by
      by_cases h : 0 < a.2
      · simpa [one,h] using boundary_emit G _ _ h _ _ _ a.1.walksTo q
      · have zero : a.2=0 := by omega
        simp [one,h,boundary,zero]
    change boundary G (one G a.1 a.2 ++ lanes G ps) q = _ + _
    simpa only [boundary,List.map_append,List.sum_append] using congrArg₂ (· + ·) part ih

theorem classes (ps : Counts G) (a : Record G) (mem : a ∈ lanes G ps) :
    a.target.1 = a.source.1 := by
  obtain ⟨z,_,hz⟩ := List.mem_flatMap.mp mem
  unfold one at hz
  split at hz
  · rename_i pos
    generalize LaneClass.choose z.1.src z.1.dst = c at hz
    generalize G.terminal z.1.src = u at hz
    generalize z.1.steps = es at hz
    induction es generalizing u with
    | nil => simp [emit] at hz
    | cons b es ih =>
      rcases List.mem_cons.mp hz with rfl | ht
      · rfl
      · exact ih _ ht
  · simp_all

private theorem score_sum (xs : List (Record G)) (eq : ∀ a ∈ xs, a.target.1 = a.source.1) :
    (∑ c, laneReward G xs Prod.fst (pin G) c (fun t => (LaneClass.score c t : ℝ))) =
      boundary G xs (fun a => (pin G a).elim 0 (fun t => (LaneClass.score a.1 t : ℝ))) := by
  induction xs with
  | nil => simp [laneReward,boundary]
  | cons a xs ih =>
    have tail := ih (fun b hb => eq b (List.mem_cons_of_mem _ hb))
    simp only [laneReward, List.map_cons, List.sum_cons, Finset.sum_add_distrib] at tail ⊢
    change _ + _ = _ + _
    congr 1
    · simp [eq a List.mem_cons_self]

theorem reward (ps : Counts G) :
    (∑ c, laneReward G (lanes G ps) Prod.fst (pin G) c (fun t => (LaneClass.score c t : ℝ))) =
      (rewardUnits ps : ℝ) := by
  rw [score_sum G _ (classes G ps),boundary_lanes]
  simp only [rewardUnits,Nat.cast_list_sum]
  apply congrArg List.sum
  rw [List.map_map]
  apply List.map_congr_left
  intro a _
  have get (t : Terminal n m) (c) : pin G (c,G.terminal t) = some t :=
    (owner_some G _ t).mpr rfl
  simp only [get,Option.elim_some,Function.comp_apply,Nat.cast_mul]
  congr 1
  exact_mod_cast LaneClass.choose_score a.1.src a.1.dst

private theorem emit_sites (c : Class n m) (w : ℕ) (pos : 0 < w) (u t : Fin G.nV)
    (es : List (Fin G.nE × Fin G.nV)) (walk : G.WalksTo u es t) (a : Record G)
    (mem : a ∈ emit G c w pos u es) :
    owner G (a.record G).toPort = a.target.2 ∧ owner G (a.record G).fromPort = a.source.2 := by
  induction es generalizing u with
  | nil => simp [emit] at mem
  | cons z es ih =>
    obtain ⟨e,v⟩ := z
    rcases List.mem_cons.mp mem with rfl | tail
    · obtain h | h := walk.1
      · simp [step,PhysicalLane.record,owner_port,h]
      · by_cases eq : v = u
        · subst v; simp [step,PhysicalLane.record,owner_port,h]
        · simp [step,PhysicalLane.record,owner_port,h,eq]
    · exact ih _ walk.2 tail

theorem sites (ps : Counts G) (a : Record G) (mem : a ∈ lanes G ps) :
    owner G (a.record G).toPort = a.target.2 ∧ owner G (a.record G).fromPort = a.source.2 := by
  obtain ⟨z,_,hz⟩ := List.mem_flatMap.mp mem
  unfold one at hz
  split at hz
  · exact emit_sites G _ _ _ _ _ _ z.1.walksTo a hz
  · contradiction

theorem ordinary (j : Key G) (mem : j ∈ keys G) (t : Terminal n m) : j.2 ≠ G.terminal t := by
  have miss := (owner_none G j.2).mp ((key_mem G j).mp mem)
  exact fun eq => miss ⟨t,eq.symm⟩

theorem located (ps : Counts G) (a : Record G) (mem : a ∈ lanes G ps) :
    LocatedEnd G (keys G) (pin G) a.source (a.record G).fromPort ∧
    LocatedEnd G (keys G) (pin G) a.target (a.record G).toPort := by
  have part (j : Key G) (p : Port G) (atSite : owner G p = j.2) :
      LocatedEnd G (keys G) (pin G) j p := by
    cases h : pin G j with
    | none =>
      have mem := (key_mem G j).mpr h
      simpa [LocatedEnd,h,atSite] using And.intro mem (ordinary G j mem)
    | some t =>
      have eq := (owner_some G j.2 t).mp h
      simp [LocatedEnd,h,atSite,key_mem,eq]
  exact ⟨part _ _ (sites G ps a mem).2,part _ _ (sites G ps a mem).1⟩

private theorem masses (xs : List (Record G)) (x : Key G) :
    (mass (fun _ => true) (arrivals (PhysicalLane.uses G xs) x) : ℝ) -
      mass (fun _ => true) (departures (PhysicalLane.uses G xs) x) =
    boundary G xs (fun y => if y=x then 1 else 0) := by
  induction xs with
  | nil => simp [mass,arrivals,departures,boundary]
  | cons a xs ih =>
    by_cases source : a.source=x <;> by_cases target : a.target=x <;>
      simp [mass,arrivals,departures,boundary,PhysicalLane.record,source,target] at ih ⊢ <;> linarith

theorem balance (ps : Counts G) (x : Key G) (mem : x ∈ keys G) :
    mass (fun _ => true) (arrivals (PhysicalLane.uses G (lanes G ps)) x) =
      mass (fun _ => true) (departures (PhysicalLane.uses G (lanes G ps)) x) := by
  have h := masses G (lanes G ps) x
  rw [boundary_lanes] at h
  have falseAt (c : Class n m) (t : Terminal n m) : (c,G.terminal t) ≠ x := by
    intro eq; exact ordinary G x mem t (congrArg Prod.snd eq).symm
  simp only [falseAt,if_false,sub_self,zero_mul,List.map_const',List.sum_replicate,
    smul_zero,sub_eq_zero] at h
  exact_mod_cast h

private theorem emit_mass (c : Class n m) (w : ℕ) (pos : 0 < w) (u : Fin G.nV)
    (es : List (Fin G.nE × Fin G.nV)) (f : Fin G.nE) (b : Bool) :
    laneMass G (PhysicalLane.uses G (emit G c w pos u es)) (port G f b) =
      (es.map Prod.fst).count f * w := by
  induction es generalizing u with
  | nil => simp [emit,laneMass]
  | cons z es ih =>
    obtain ⟨e,v⟩ := z
    let a := step G c u e v w pos
    change ((if (a.record G).toPort = _ then w else 0) +
      (if (a.record G).fromPort = _ then w else 0)) +
      laneMass G (PhysicalLane.uses G (emit G c w pos v es)) (port G f b) = _
    rw [ih]
    by_cases eq : e = f <;> cases b <;> cases rev : a.reverse <;>
      simp [PhysicalLane.record,rev,show a.edge=e from rfl,ports_injective,eq,
        List.count_cons,beq_iff_eq,Nat.add_mul,Nat.add_comm]

theorem port_load (ps : Counts G) (e : Fin G.nE) (b : Bool) :
    laneMass G (PhysicalLane.uses G (lanes G ps)) (port G e b) = loadUnits ps e := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    have part : laneMass G (PhysicalLane.uses G (one G a.1 a.2)) (port G e b) =
        if a.1.uses e then a.2 else 0 := by
      by_cases pos : 0 < a.2
      · rw [one,dif_pos pos,emit_mass,List.count_eq_of_nodup (edges_nodup _ a.1.walksTo a.1.simple)]
        by_cases hit : e ∈ a.1.steps.map Prod.fst <;> simp [hit,Route.uses,List.contains_iff_mem]
      · have zero : a.2=0 := by omega
        simp [one,pos,zero,laneMass]
    simpa only [lanes,List.flatMap_cons,PhysicalLane.uses,List.map_append,laneMass,
      List.sum_append,loadUnits,List.map_cons,List.sum_cons] using congrArg₂ (· + ·) part ih

theorem fits (ps : Counts G) (D : ℕ) (load : ∀ e, loadUnits ps e ≤ D) (p : Port G) :
    laneMass G (PhysicalLane.uses G (lanes G ps)) p ≤ D := by
  let e : Fin G.nE := ⟨p.val/2,by have := p.isLt; change p.val < 2*G.nE at this; omega⟩
  let b := decide (p.val % 2 = 1)
  have eq : port G e b = p := by
    apply Fin.ext
    simp only [port,b,decide_eq_true_eq,e]
    split <;> omega
  rw [←eq,port_load]; exact load e

/-- The stock itself supplies all matching keys, classes, both marginals,
and the terminal benchmark for the forward unit-capacity reduction. -/
theorem padded_of_counts (ps : Counts G) (D : ℕ) (pos : 0 < D)
    (euler : InnerEuler G (fun _ => 1)) (opt : Optimal G (fun _ => 1) (interpret D ps)) :
    let H := network G (laneRows G (lanes G ps) (keys G) (balance G ps))
    Island.UnitFour (FourValent.Pad.graph H) (FourValent.Pad.cap H) ∧
      ∃ F : Stock (FourValent.Pad.graph H), Optimal _ (FourValent.Pad.cap H) F ∧
        OnGrid D F ∧ value F = value (interpret D ps) := by
  have lim (e : Fin G.nE) : loadUnits ps e ≤ D := by
    have h := opt.1.2 e
    rw [load_interpret,div_le_iff₀ (show 0 < (D : ℝ) by exact_mod_cast pos)] at h
    simpa using (show (loadUnits ps e : ℝ) ≤ D by simpa using h)
  apply padded_optimal_of_lanes G (lanes G ps) (keys G) (keys_nodup G) Prod.fst (pin G)
    (classes G ps) (located G ps) (balance G ps) D pos (fits G ps D lim)
    (fun c t => (LaneClass.score c t : ℝ)) (fun c s t => by
      change (LaneClass.score c t : ℝ) - (LaneClass.score c s : ℝ) ≤ (dist s t : ℝ)
      exact_mod_cast LaneClass.score_lipschitz c s t)
    Prod.snd (sites G ps) (ordinary G) euler (interpret D ps) opt
  rw [reward,value_interpret]

end Multiflow.DoubleClique.StockLanes

import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueSparseTurnFlow
import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueSparseLaneStock

/-! Adjoin the actual oriented external lanes to the class flows inside a sparse
switch. Only true terminal imbalances survive the ordinary-site matching. -/
namespace Multiflow.DoubleClique.SparseTurns.SwitchGraph

open LineFlow
open private number entrance terminal from Multiflow.Optimization.Pricing.DoubleCliqueOptimizedSize
open private dot place place_terminal from Multiflow.Algorithm.LineMetrics.DoubleCliqueLineFlow

variable {n m : ℕ} (G : Network n m) {κ : Type*} [DecidableEq κ]

/-- A positive directed use of one physical edge, with the key at each end. -/
structure PhysicalLane (G : Network n m) (κ : Type*) where
  edge : Fin G.nE
  reverse : Bool
  source : κ
  target : κ
  units : ℕ
  positive : 0 < units

def PhysicalLane.record (a : PhysicalLane G κ) : LaneUse κ (Port G) :=
  ⟨a.source,a.target,port G a.edge a.reverse,port G a.edge (!a.reverse),a.units,a.positive⟩

/-- The key of an ordinary port appears in the matching. A terminal port is
pinned to its true terminal and is omitted from the matching. -/
def LocatedEnd (keys : List κ) (pin : κ → Option (Terminal n m)) (a : κ) (p : Port G) : Prop :=
  match pin a with
  | none => a ∈ keys ∧ ∀ t, owner G p ≠ G.terminal t
  | some t => a ∉ keys ∧ owner G p = G.terminal t

variable (rows : List (Row G))
private def plug (p : Port G) : Fin (network G rows).nV := number G rows (entrance G rows p)

private theorem plug_work {keys : List κ} {pin : κ → Option (Terminal n m)} {a : κ} {p : Port G}
    (located : LocatedEnd G keys pin a p) (q : Fin (network G rows).nV → ℝ) :
    q (plug G rows p) - (if a ∈ keys then q (wireBase G rows p) else 0) =
      (pin a).elim 0 (fun t => q ((network G rows).terminal t)) := by
  cases h : pin a with
  | none =>
    obtain ⟨used,ord⟩ := (show a ∈ keys ∧ ∀ t, owner G p ≠ G.terminal t by
      simpa [LocatedEnd,h] using located)
    have ht : terminal G (owner G p) = false := by
      simp only [terminal,decide_eq_false_iff_not]
      exact fun ⟨t,ht⟩ => ord t ht.symm
    simp [plug,entrance,ht,used,wireBase]
  | some t =>
    obtain ⟨absent,atPin⟩ := (show a ∉ keys ∧ owner G p = G.terminal t by
      simpa [LocatedEnd,h] using located)
    have ht : terminal G (G.terminal t) = true := by simp [terminal]
    simp [plug,entrance,atPin,ht,absent,network]

private theorem ext_ends (e : Fin G.nE) :
    (network G rows).edge (external G rows e) =
      (plug G rows (port G e false),plug G rows (port G e true)) := by
  simp [network,external,e.isLt,plug]

private def signedUnits (a : PhysicalLane G κ) : ℤ := if a.reverse then -(a.units : ℤ) else a.units

private def externalSum {k : ℕ} (classOf : κ → Fin k)
    (xs : List (PhysicalLane G κ)) (c : Fin k) (f : Fin (network G rows).nE) : ℤ :=
  (xs.map fun a => if classOf a.source = c ∧ external G rows a.edge = f then signedUnits G a else 0).sum

omit [DecidableEq κ] in
private theorem external_work {k : ℕ} (classOf : κ → Fin k)
    (xs : List (PhysicalLane G κ)) (c : Fin k) (q : Fin (network G rows).nV → ℝ) :
    (∑ f, gradient _ q f * (externalSum G rows classOf xs c f : ℝ)) =
      (xs.map fun a => if classOf a.source = c then
        (q (plug G rows (a.record G).toPort) - q (plug G rows (a.record G).fromPort)) * a.units else 0).sum := by
  induction xs with
  | nil => simp [externalSum]
  | cons a xs ih =>
    have step (f : Fin (network G rows).nE) :
        externalSum G rows classOf (a::xs) c f =
        (if classOf a.source = c ∧ external G rows a.edge = f then signedUnits G a else 0)
          + externalSum G rows classOf xs c f := rfl
    simp only [step,Int.cast_add,mul_add,Finset.sum_add_distrib,ih,List.map_cons,List.sum_cons]
    congr 1
    by_cases same : classOf a.source = c
    · simp only [same,true_and,if_true,Int.cast_ite,Int.cast_zero,mul_ite,mul_zero,
        Finset.sum_ite_eq,Finset.mem_univ]
      cases h : a.reverse <;> simp [signedUnits,h,PhysicalLane.record,gradient,ext_ends]
      all_goals ring
    · simp [same]

omit [DecidableEq κ] in
private theorem external_zero {k : ℕ} (classOf : κ → Fin k) (xs : List (PhysicalLane G κ))
    (f : Fin (network G rows).nE) (large : G.nE ≤ f.val) (c : Fin k) :
    externalSum G rows classOf xs c f = 0 := by
  have neq (a : PhysicalLane G κ) : external G rows a.edge ≠ f := by
    intro h
    have small := a.edge.isLt
    have eq := congrArg Fin.val h
    change a.edge.val = f.val at eq
    omega
  simp [externalSum,neq,List.map_const']

private theorem ports_injective (e j : Fin G.nE) (b c : Bool) :
    port G e b = port G j c ↔ e = j ∧ b = c := by
  constructor
  · intro h
    have hv := congrArg Fin.val h
    cases b <;> cases c <;> simp [port] at hv ⊢ <;> first | exact Fin.ext (by omega) | omega
  · rintro ⟨rfl,rfl⟩; rfl

omit [DecidableEq κ] in
private theorem external_load {k : ℕ} (classOf : κ → Fin k) (xs : List (PhysicalLane G κ))
    (e : Fin G.nE) :
    (∑ c, |externalSum G rows classOf xs c (external G rows e)|) ≤
      (laneMass G (xs.map (PhysicalLane.record G)) (port G e false) : ℤ) := by
  have inj (j : Fin G.nE) : external G rows j = external G rows e ↔ j = e :=
    ⟨fun h => Fin.ext (congrArg (fun f : Fin (network G rows).nE => f.val) h),fun h => congrArg _ h⟩
  induction xs with
  | nil => simp [externalSum,laneMass]
  | cons a xs ih =>
    have step (c : Fin k) :
        externalSum G rows classOf (a::xs) c (external G rows e) =
        (if classOf a.source = c ∧ external G rows a.edge = external G rows e then signedUnits G a else 0)
          + externalSum G rows classOf xs c (external G rows e) := rfl
    simp only [step]
    apply (Finset.sum_le_sum (s:=Finset.univ) (fun c _ => abs_add_le _ _)).trans
    rw [Finset.sum_add_distrib]
    have mass_step : laneMass G ((a::xs).map (PhysicalLane.record G)) (port G e false) =
        ((if (a.record G).toPort = port G e false then a.units else 0) +
        (if (a.record G).fromPort = port G e false then a.units else 0)) +
        laneMass G (xs.map (PhysicalLane.record G)) (port G e false) := rfl
    rw [mass_step,Nat.cast_add]
    apply add_le_add _ ih
    by_cases eq : a.edge = e <;> cases hr : a.reverse <;>
      simp [PhysicalLane.record,signedUnits,hr,ports_injective,inj,eq,apply_ite abs]


private theorem map_add {α : Type*} (xs : List α) (f g : α → ℝ) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; ring

private theorem map_sub {α : Type*} (xs : List α) (f g : α → ℝ) :
    (xs.map fun x => f x - g x).sum = (xs.map f).sum - (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; ring

private theorem bucket_work {α : Type*} (xs : List α) (key : α → κ) (pay : α → ℝ)
    (keys : List κ) (nd : keys.Nodup) :
    (keys.map fun k => ((xs.filter fun x => decide (key x = k)).map pay).sum).sum =
      (xs.map fun x => if key x ∈ keys then pay x else 0).sum := by
  have one (ks : List κ) (nd' : ks.Nodup) (v : κ) (a : ℝ) :
      (ks.map fun k => if v=k then a else 0).sum = if v ∈ ks then a else 0 := by
    induction ks with
    | nil => simp
    | cons k ks ih =>
      obtain ⟨fresh,nd''⟩ := List.nodup_cons.mp nd'
      by_cases eq : v=k
      · subst v; simp [ih nd'',fresh]
      · simp [ih nd'',eq]
  induction xs with
  | nil => simp [List.map_const']
  | cons x xs ih =>
    have step (k : κ) :
        ((((x::xs).filter fun s => decide (key s = k)).map pay).sum) =
          (if key x = k then pay x else 0) + ((xs.filter fun s => decide (key s = k)).map pay).sum := by
      by_cases h : key x = k <;> simp [h]
    simp only [step,List.map_cons,List.sum_cons]
    rw [map_add,one keys nd,ih]

private theorem grouped_side {α : Type*} {k : ℕ} (xs : List α) (key : α → κ) (pay : α → ℝ)
    (keys : List κ) (nd : keys.Nodup) (classOf : κ → Fin k) (c : Fin k) :
    (keys.map fun j => if classOf j = c then
      ((xs.filter fun x => decide (key x = j)).map pay).sum else 0).sum =
    (xs.map fun x => if key x ∈ keys then (if classOf (key x) = c then pay x else 0) else 0).sum := by
  rw [← bucket_work xs key (fun x => if classOf (key x) = c then pay x else 0) keys nd]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  have point : ((xs.filter fun x => decide (key x = j)).map fun x =>
      if classOf (key x) = c then pay x else 0) =
      (xs.filter fun x => decide (key x = j)).map fun x => if classOf j = c then pay x else 0 := by
    apply List.map_congr_left
    intro x h
    rw [of_decide_eq_true (List.mem_filter.mp h).2]
  rw [point]
  by_cases sel : classOf j = c <;> simp [sel,List.map_const']

private theorem turn_work_as_lanes {k : ℕ} (xs : List (PhysicalLane G κ))
    (keys : List κ) (nd : keys.Nodup) (classOf : κ → Fin k) (c : Fin k)
    (q : Port G → ℝ) :
    let uses := xs.map (PhysicalLane.record G)
    (keys.map fun j => if classOf j = c then
      ((departures uses j).map fun u => q u.port * u.units).sum -
      ((arrivals uses j).map fun u => q u.port * u.units).sum else 0).sum =
    (xs.map fun a =>
      (if a.source ∈ keys then (if classOf a.source = c then q (a.record G).fromPort * a.units else 0) else 0) -
      (if a.target ∈ keys then (if classOf a.target = c then q (a.record G).toPort * a.units else 0) else 0)).sum := by
  let uses := xs.map (PhysicalLane.record G)
  let out (x : LaneUse κ (Port G)) := q x.fromPort * x.units
  let inc (x : LaneUse κ (Port G)) := q x.toPort * x.units
  have outgo := grouped_side uses LaneUse.fromKey out keys nd classOf c
  have income := grouped_side uses LaneUse.toKey inc keys nd classOf c
  have each (j : κ) : (if classOf j = c then
      ((departures uses j).map fun u => q u.port * u.units).sum -
      ((arrivals uses j).map fun u => q u.port * u.units).sum else 0) =
      (if classOf j = c then ((uses.filter fun x => decide (x.fromKey=j)).map out).sum else 0) -
      (if classOf j = c then ((uses.filter fun x => decide (x.toKey=j)).map inc).sum else 0) := by
    by_cases sel : classOf j = c <;> simp [sel,departures,arrivals,out,inc,List.map_map,Function.comp_def]
  change (keys.map fun j => if classOf j = c then
    ((departures uses j).map fun u => q u.port * u.units).sum -
    ((arrivals uses j).map fun u => q u.port * u.units).sum else 0).sum = _
  simp only [each]
  rw [map_sub,outgo,income,← map_sub]
  simp [uses,List.map_map,Function.comp_def,out,inc,PhysicalLane.record]

/-- Terminal payoff in one class in units of the common denominator. -/
def laneReward {k : ℕ} (xs : List (PhysicalLane G κ)) (classOf : κ → Fin k)
    (pin : κ → Option (Terminal n m)) (c : Fin k) (score : Terminal n m → ℝ) : ℝ :=
  (xs.map fun a => if classOf a.source = c then
    ((pin a.target).elim 0 score - (pin a.source).elim 0 score) * a.units else 0).sum


abbrev PhysicalLane.uses (xs : List (PhysicalLane G κ)) := xs.map (PhysicalLane.record G)

def laneRows (xs : List (PhysicalLane G κ)) (keys : List κ)
    (balance : ∀ a ∈ keys,
      mass (fun _ => true) (arrivals (PhysicalLane.uses G xs) a) =
        mass (fun _ => true) (departures (PhysicalLane.uses G xs) a)) :=
  (reports (PhysicalLane.uses G xs) keys balance).flatMap fun r => r.2.1

/-- The computed turn table and the original physical edge IDs support a
jointly feasible integer class flow. Its full boundary is determined by the
terminal endpoints of the lane records, independently of their turn pairing. -/
theorem physical_lane_flow {k : ℕ} (xs : List (PhysicalLane G κ)) (keys : List κ)
    (nd : keys.Nodup) (classOf : κ → Fin k) (pin : κ → Option (Terminal n m))
    (classes : ∀ a ∈ xs, classOf a.target = classOf a.source)
    (located : ∀ a ∈ xs, LocatedEnd G keys pin a.source (a.record G).fromPort ∧
      LocatedEnd G keys pin a.target (a.record G).toPort)
    (balance : ∀ j ∈ keys, mass (fun _ => true) (arrivals (PhysicalLane.uses G xs) j) =
      mass (fun _ => true) (departures (PhysicalLane.uses G xs) j))
    (D : ℕ) (fits : ∀ p, laneMass G (PhysicalLane.uses G xs) p ≤ D) :
    let H := network G (laneRows G xs keys balance)
    ∃ j : Fin k → Fin H.nE → ℤ,
      (∀ c, Conserved H (fun f => (j c f : ℝ))) ∧ (∀ f, (∑ c, |j c f|) ≤ (D : ℤ)) ∧
      ∀ c (q : Fin H.nV → ℝ), (∑ f, gradient H q f * (j c f : ℝ)) =
        laneReward G xs classOf pin c (fun t => q (H.terminal t)) := by
  let ts := laneRows G xs keys balance
  let H := network G ts
  obtain ⟨J,potential,load⟩ := reports_turn_flow G (PhysicalLane.uses G xs) keys nd classOf balance
  let K (c : Fin k) (f : Fin H.nE) := externalSum G ts classOf xs c f + J c f
  have price (c : Fin k) (q : Fin H.nV → ℝ) : (∑ f, gradient H q f * (K c f : ℝ)) =
      laneReward G xs classOf pin c (fun t => q (H.terminal t)) := by
    simp only [K,Int.cast_add,mul_add,Finset.sum_add_distrib]
    have iw : (∑ f, gradient H q f * (J c f : ℝ)) = _ :=
      (potential c q).trans (turn_work_as_lanes G xs keys nd classOf c (fun p => q (wireBase G ts p)))
    rw [external_work,iw,← map_add]
    unfold laneReward
    apply congrArg List.sum
    apply List.map_congr_left
    intro a ha
    obtain ⟨hs,ht⟩ := located a ha
    have source := plug_work G ts hs q
    have target := plug_work G ts ht q
    have eq := classes a ha
    change (if classOf a.source=c then _ else 0) + _ = if classOf a.source=c then _ else 0
    by_cases active : classOf a.source = c
    · simp only [eq,active,if_true]
      rw [←source,←target]
      by_cases s : a.source ∈ keys <;> by_cases t : a.target ∈ keys <;> simp [s,t] <;> ring
    · simp only [eq,if_neg active,ite_self,sub_self,add_zero]
  refine ⟨K,fun c v hv => ?_,fun f => ?_,price⟩
  · change (∑ f, gradient H (fun u => if u=v then 1 else 0) f * (K c f : ℝ)) = 0
    rw [price]
    have zero (o : Option (Terminal n m)) :
        o.elim 0 (fun t => if H.terminal t=v then (1:ℝ) else 0) = 0 := by
      cases o with
      | none => rfl
      | some t => exact if_neg (show H.terminal t ≠ v from (hv t).symm)
    simp [laneReward,zero,List.map_const']
  · change (∑ c, |externalSum G ts classOf xs c f + J c f|) ≤ _
    apply (Finset.sum_le_sum (s:=Finset.univ) (fun c _ => abs_add_le _ _)).trans
    rw [Finset.sum_add_distrib]
    have lim := load f
    change (∑ c, |J c f|) ≤ ((segmentOwner G ts f).elim 0 (laneMass G (PhysicalLane.uses G xs)) : ℕ) at lim
    by_cases old : f.val < G.nE
    · let e : Fin G.nE := ⟨f.val,old⟩
      have ext : external G ts e = f := Fin.ext rfl
      have use := external_load G ts classOf xs e
      rw [ext] at use
      have none : segmentOwner G ts f = none := by simp [segmentOwner,Nat.not_le.mpr old]
      rw [none] at lim
      have cap : (laneMass G (PhysicalLane.uses G xs) (port G e false) : ℤ) ≤ D := by
        exact_mod_cast fits _
      change (∑ c, |J c f|) ≤ (0 : ℤ) at lim
      exact (add_le_add (use.trans cap) lim).trans_eq (add_zero _)
    · simp only [external_zero G ts classOf xs f (Nat.le_of_not_gt old),abs_zero,Finset.sum_const_zero,zero_add]
      apply lim.trans
      cases segmentOwner G ts f with
      | none => exact Int.natCast_nonneg _
      | some p => exact_mod_cast fits p


section Recovery

variable {k : ℕ} (xs : List (PhysicalLane G κ)) (keys : List κ) (nd : keys.Nodup)
  (classOf : κ → Fin k) (pin : κ → Option (Terminal n m))
  (classes : ∀ a ∈ xs, classOf a.target = classOf a.source)
  (located : ∀ a ∈ xs, LocatedEnd G keys pin a.source (a.record G).fromPort ∧
    LocatedEnd G keys pin a.target (a.record G).toPort)
  (balance : ∀ j ∈ keys, mass (fun _ => true) (arrivals (PhysicalLane.uses G xs) j) =
    mass (fun _ => true) (departures (PhysicalLane.uses G xs) j))
  (D : ℕ) (pos : 0 < D) (fits : ∀ p, laneMass G (PhysicalLane.uses G xs) p ≤ D)
  (score : Fin k → Terminal n m → ℝ)
  (lip : ∀ c s t, score c t - score c s ≤ (dist s t : ℝ))

include nd classes located pos fits lip in
/-- Decomposing the matched physical classes yields a common-grid stock
whose double-clique value bounds the whole input terminal payoff. -/
theorem stock_of_lanes :
    let H := network G (laneRows G xs keys balance)
    ∃ F : Stock H, Feasible H (fun _ => 1) F ∧ OnGrid D F ∧
      (∑ c, laneReward G xs classOf pin c (score c)) / D ≤ value F := by
  let H := network G (laneRows G xs keys balance)
  obtain ⟨j,conserved,cap,work⟩ := physical_lane_flow G xs keys nd classOf pin classes located balance D fits
  let q (c : Fin k) := place H (score c)
  have pin_eq (c : Fin k) (t : Terminal n m) : q c (H.terminal t) = score c t :=
    place_terminal (score c) t
  have hlip (c : Fin k) (s t : Terminal n m) : q c (H.terminal t) - q c (H.terminal s) ≤ (dist s t : ℝ) := by
    rw [pin_eq,pin_eq]; exact lip c s t
  obtain ⟨feas,grid,lower⟩ := SparseLaneStock.unit_stock j D pos conserved cap q hlip
  refine ⟨_,feas,grid,?_⟩
  have price (c : Fin k) : (∑ e, gradient H (q c) e * (j c e : ℝ)) =
      laneReward G xs classOf pin c (score c) := by
    exact (work c (q c)).trans (congrArg _ (funext (pin_eq c)))
  change (∑ c, ∑ e, gradient H (q c) e * (j c e : ℝ)) / D ≤ _ at lower
  simpa only [price] using lower

include nd classes located pos fits lip in
/-- If the terminal lane benchmark attains one reduced parent optimum, the
exact physical padded child has the same optimum. Matching may freely change
route partners within each site/class. -/
theorem padded_optimal_of_lanes (site : κ → Fin G.nV)
    (sites : ∀ a ∈ xs, owner G (a.record G).toPort = site a.target ∧
      owner G (a.record G).fromPort = site a.source)
    (ordinary : ∀ a ∈ keys, ∀ t, site a ≠ G.terminal t) (euler : InnerEuler G (fun _ => 1))
    (F : Stock G) (opt : Optimal G (fun _ => 1) F)
    (benchmark : value F ≤ (∑ c, laneReward G xs classOf pin c (score c)) / D) :
    let H := network G (laneRows G xs keys balance)
    Island.UnitFour (FourValent.Pad.graph H) (FourValent.Pad.cap H) ∧
      ∃ P : Stock (FourValent.Pad.graph H), Optimal _ (FourValent.Pad.cap H) P ∧
        OnGrid D P ∧ value P = value F := by
  let ts := laneRows G xs keys balance
  let H := network G ts
  have homes : ∀ x ∈ PhysicalLane.uses G xs, owner G x.toPort = site x.toKey ∧
      owner G x.fromPort = site x.fromKey := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact sites a ha
  have localSites : Local G ts := reports_local G _ site homes keys balance
  have ord : OrdinaryTurns G ts := reports_ordinary G _ site homes keys ordinary balance
  refine ⟨padded_unitFour G ts euler ord,?_⟩
  obtain ⟨J,ok,grid,lo⟩ := stock_of_lanes G xs keys nd classOf pin classes located balance D pos fits score lip
  obtain ⟨P,feas,gain,onGrid⟩ := (FourValent.Pad.wiring H).lift_stock J ok
  have bound (R : Stock (FourValent.Pad.graph H)) (hr : Feasible _ (FourValent.Pad.cap H) R) :
      value R ≤ value F := by
    obtain ⟨S,hs,down,_⟩ := (FourValent.Pad.wiring H).project_stock R hr
    obtain ⟨old,read,_⟩ := project_stock G ts localSites S hs
    exact down.trans (read.trans (opt.2 _ old))
  have up : value F ≤ value P := benchmark.trans (lo.trans gain)
  exact ⟨P,⟨feas,fun R hr => (bound R hr).trans up⟩,onGrid D grid,le_antisymm (bound P feas) up⟩

end Recovery
end Multiflow.DoubleClique.SparseTurns.SwitchGraph

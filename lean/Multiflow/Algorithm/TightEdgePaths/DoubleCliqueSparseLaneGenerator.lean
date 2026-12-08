import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueSparseLaneFlow

/-! Interpret the port IDs in the existing lane packer and attach the value
certificate to the actual sparse generator's size and degree guarantees. -/
namespace Multiflow.DoubleClique.SparseTurns.SwitchGraph

open private edgeOfPort edgeOfPort_port from Multiflow.Optimization.Pricing.DoubleCliqueSparseSwitchLift

variable {n m : ℕ} (G : Network n m)

private def side (p : Port G) : Bool := decide (p.val % 2 = 1)

/-- The other incidence of the same numbered physical edge, including a loop. -/
def oppositePort (p : Port G) : Port G := port G (edgeOfPort G p) (!(side G p))

private theorem restore_port (p : Port G) : port G (edgeOfPort G p) (side G p) = p := by
  apply Fin.ext
  simp only [port,edgeOfPort,side,decide_eq_true_eq]
  split <;> omega

def readLane {κ : Type*} (u : LaneUse κ (Port G)) : PhysicalLane G κ :=
  ⟨edgeOfPort G u.fromPort,side G u.fromPort,u.fromKey,u.toKey,u.units,u.pos⟩

/-- The supplied endpoints use the two different incidence IDs of one edge.
Parallel physical edges remain distinct. -/
def PhysicalUses {κ : Type*} (us : List (LaneUse κ (Port G))) : Prop :=
  ∀ u ∈ us, u.toPort = oppositePort G u.fromPort

theorem read_lanes {κ : Type*} (us : List (LaneUse κ (Port G))) (physical : PhysicalUses G us) :
    PhysicalLane.uses G (us.map (readLane G)) = us := by
  rw [PhysicalLane.uses,List.map_map]
  nth_rw 2 [←List.map_id us]
  apply List.map_congr_left
  intro u hu
  obtain ⟨s,t,p,r,w,pos⟩ := u
  have target := physical _ hu
  simp only [Function.comp_apply,readLane,PhysicalLane.record,id_eq,restore_port]
  exact congrArg (fun z => (⟨s,t,p,z,w,pos⟩ : LaneUse κ (Port G))) target.symm

private theorem side_port (e : Fin G.nE) (b : Bool) : side G (port G e b) = b := by
  cases b <;> simp [side,port,Nat.mul_comm]

private theorem opposite_port (e : Fin G.nE) (b : Bool) :
    oppositePort G (port G e b) = port G e (!b) := by
  simp [oppositePort,edgeOfPort_port,side_port]

/-- A directed lane use charges either incidence of its physical edge at
most once, even when the two endpoint vertices coincide. -/
private theorem lane_charge (p : Port G) (e : Fin G.nE) (b : Bool) (w : ℕ) :
    (if port G e (!b) = p then w else 0) + (if port G e b = p then w else 0) ≤
      if edgeOfPort G p = e then w else 0 := by
  have diff : port G e (!b) ≠ port G e b := by
    intro h
    have t := congrArg (side G) h
    simp only [side_port] at t
    cases b <;> contradiction
  by_cases x : port G e b = p
  · subst p; simp [diff,edgeOfPort_port]
  by_cases y : port G e (!b) = p
  · subst p; simp [x,edgeOfPort_port]
  · simp [x,y]

/-- The packer's input capacitated lane slots pay for every retained class
numerator. Dropping its dummy class can only reduce the load. -/
theorem shared_uses_budgets {κ χ ι : Type*} [DecidableEq κ] (x : SharedEdge χ ι)
    (locations : χ → ι → (κ × Port G) × (κ × Port G)) (edge : ι → Fin G.nE)
    (layout : ∀ c i, ∃ b, (locations c i).1.2 = port G (edge i) b ∧
      (locations c i).2.2 = port G (edge i) (!b)) :
    PhysicalUses G (x.uses locations) ∧ ∀ p, laneMass G (x.uses locations) p ≤
      mass (fun i => decide (edgeOfPort G p = edge i)) x.lanes := by
  let record (r : Turn (Option χ) ι) : Option (LaneUse κ (Port G)) :=
    r.arrival.map fun c => ⟨(locations c r.departure).1.1,(locations c r.departure).2.1,
      (locations c r.departure).1.2,(locations c r.departure).2.2,r.units,r.pos⟩
  have project (ts : List (Turn (Option χ) ι)) : PhysicalUses G (ts.filterMap record) ∧
      ∀ p, laneMass G (ts.filterMap record) p ≤ sent (fun i => decide (edgeOfPort G p = edge i)) ts := by
    induction ts with
    | nil => exact ⟨fun _ h => by simp at h,fun _ => le_rfl⟩
    | cons r ts ih =>
      cases h : r.arrival with
      | none =>
        have drop : record r = none := by simp [record,h]
        simp only [List.filterMap_cons,drop] 
        refine ⟨ih.1,fun p => ?_⟩
        exact (ih.2 p).trans (Nat.le_add_left _ _)
      | some c =>
        let a : LaneUse κ (Port G) := ⟨(locations c r.departure).1.1,(locations c r.departure).2.1,
          (locations c r.departure).1.2,(locations c r.departure).2.2,r.units,r.pos⟩
        have take : record r = some a := by simp [record,h,a]
        obtain ⟨b,source,target⟩ := layout c r.departure
        simp only [List.filterMap_cons,take]
        refine ⟨?_,fun p => ?_⟩
        · intro u hu
          rcases List.mem_cons.mp hu with rfl|ht
          · change (locations c r.departure).2.2 = oppositePort G (locations c r.departure).1.2
            rw [source,target,opposite_port]
          · exact ih.1 u ht
        · have head := lane_charge G p (edge r.departure) b r.units
          change ((if (locations c r.departure).2.2 = p then r.units else 0) +
            (if (locations c r.departure).1.2 = p then r.units else 0)) +
            laneMass G (ts.filterMap record) p ≤
            (if decide (edgeOfPort G p = edge r.departure) then r.units else 0) + _
          rw [source,target]
          simpa only [sent,decide_eq_true_eq] using Nat.add_le_add head (ih.2 p)
  obtain ⟨physical,bill⟩ := project x.packing.turns
  refine ⟨physical,fun p => (bill p).trans_eq (x.packing.sends _)⟩

/-- The actual packed table has physical edge IDs. Its joint port load is
bounded by the allocated slots for that edge plus the explicit shortcuts. -/
theorem packed_uses_budgets {κ χ ι : Type*} [DecidableEq κ] (xs : List (SharedEdge χ ι))
    (locations : χ → ι → (κ × Port G) × (κ × Port G)) (edge : ι → Fin G.nE)
    (layout : ∀ c i, ∃ b, (locations c i).1.2 = port G (edge i) b ∧
      (locations c i).2.2 = port G (edge i) (!b)) (shortcuts : List (LaneUse κ (Port G)))
    (valid : PhysicalUses G shortcuts) :
    PhysicalUses G (packedUses xs locations shortcuts) ∧
      ∀ p, laneMass G (packedUses xs locations shortcuts) p ≤
        (xs.map fun x => mass (fun i => decide (edgeOfPort G p = edge i)) x.lanes).sum +
          laneMass G shortcuts p := by
  induction xs with
  | nil => exact ⟨valid,fun _ => by simp [packedUses]⟩
  | cons x xs ih =>
    obtain ⟨one,cap⟩ := shared_uses_budgets G x locations edge layout
    have expand : packedUses (x::xs) locations shortcuts =
        x.uses locations ++ packedUses xs locations shortcuts := by simp [packedUses,List.append_assoc]
    rw [expand]
    refine ⟨fun u hu => (List.mem_append.mp hu).elim (one u) (ih.1 u),fun p => ?_⟩
    have split (l r : List (LaneUse κ (Port G))) :
        laneMass G (l++r) p = laneMass G l p + laneMass G r p := by simp [laneMass]
    rw [split]
    simpa only [List.map_cons,List.sum_cons,Nat.add_assoc] using Nat.add_le_add (cap p) (ih.2 p)

/-- Terminal work of the records as emitted by the packer, in integer units. -/
def recordedReward {κ : Type*} {k : ℕ} (us : List (LaneUse κ (Port G))) (classOf : κ → Fin k)
    (pin : κ → Option (Terminal n m)) (c : Fin k) (score : Terminal n m → ℝ) : ℝ :=
  (us.map fun a => if classOf a.fromKey = c then
    ((pin a.toKey).elim 0 score - (pin a.fromKey).elim 0 score) * a.units else 0).sum

variable {κ : Type*} [DecidableEq κ]

/-- Input-side data needed to realize the priced classes. The lane records
already specify the keys, port IDs and positive integer numerators. -/
structure LanePricing (us : List (LaneUse κ (Port G))) (classes denominator : ℕ) where
  keys : List κ
  unique : keys.Nodup
  classOf : κ → Fin classes
  pin : κ → Option (Terminal n m)
  site : κ → Fin G.nV
  score : Fin classes → Terminal n m → ℝ
  positive : 0 < denominator
  physical : PhysicalUses G us
  sameClass : ∀ a ∈ us, classOf a.toKey = classOf a.fromKey
  located : ∀ a ∈ us, LocatedEnd G keys pin a.fromKey a.fromPort ∧ LocatedEnd G keys pin a.toKey a.toPort
  sites : ∀ a ∈ us, owner G a.toPort = site a.toKey ∧ owner G a.fromPort = site a.fromKey
  ordinary : ∀ a ∈ keys, ∀ t, site a ≠ G.terminal t
  balance : ∀ a ∈ keys, mass (fun _ => true) (arrivals us a) = mass (fun _ => true) (departures us a)
  capacity : ∀ p, laneMass G us p ≤ denominator
  lipschitz : ∀ c s t, score c t - score c s ≤ (dist s t : ℝ)

namespace LanePricing

variable {G} {us : List (LaneUse κ (Port G))} {k D : ℕ}

def graph (L : LanePricing G us k D) := network G ((reports us L.keys L.balance).flatMap fun r => r.2.1)

noncomputable def reward (L : LanePricing G us k D) : ℝ :=
  (∑ c, recordedReward G us L.classOf L.pin c (L.score c)) / D

/-- The input benchmark is attained by the padded graph obtained from
the packer's own records. It suffices for the class endpoint reward to
attain the supplied reduced optimum. -/
theorem padded_optimal (L : LanePricing G us k D) (euler : InnerEuler G (fun _ => 1))
    (F : Stock G) (opt : Optimal G (fun _ => 1) F) (benchmark : value F ≤ L.reward) :
    Island.UnitFour (FourValent.Pad.graph L.graph) (FourValent.Pad.cap L.graph) ∧
      ∃ P : Stock (FourValent.Pad.graph L.graph), Optimal _ (FourValent.Pad.cap L.graph) P ∧
        OnGrid D P ∧ value P = value F := by
  obtain ⟨xs,h⟩ : ∃ xs : List (PhysicalLane G κ), PhysicalLane.uses G xs = us :=
    ⟨us.map (readLane G),read_lanes G us L.physical⟩
  subst us
  have seen (a : PhysicalLane G κ) (ha : a ∈ xs) : a.record G ∈ PhysicalLane.uses G xs :=
    List.mem_map.mpr ⟨a,ha,rfl⟩
  apply padded_optimal_of_lanes G xs L.keys L.unique L.classOf L.pin
    (fun a ha => L.sameClass _ (seen a ha)) (fun a ha => L.located _ (seen a ha))
    L.balance D L.positive L.capacity L.score L.lipschitz L.site
    (fun a ha => L.sites _ (seen a ha)) L.ordinary euler F opt
  simpa only [reward,recordedReward,PhysicalLane.uses,List.map_map,Function.comp_def,
    PhysicalLane.record,laneReward] using benchmark

end LanePricing

/-- For the actual output of shared-edge packing and shortcut insertion,
the same padded child satisfies the explicit linear size bound and attains
the supplied reduced optimum. -/
theorem priced_padded_generator {χ ι : Type*} (edges : List (SharedEdge χ ι))
    (locations : χ → ι → (κ × Port G) × (κ × Port G)) (shortcuts : List (LaneUse κ (Port G)))
    (k h D : ℕ) (L : LanePricing G (packedUses edges locations shortcuts) k D)
    (few : ∀ e ∈ edges, e.fragments.length ≤ 2*k ∧ e.lanes.length ≤ 2*k+1)
    (chains : shortcuts.length ≤ 2*k*edges.length+h)
    (reduced : G.nE ≤ (4*k+1)*edges.length+h) (euler : InnerEuler G (fun _ => 1))
    (F : Stock G) (opt : Optimal G (fun _ => 1) F) (benchmark : value F ≤ L.reward) :
    let H := L.graph
    let child := FourValent.Pad.graph H
    let cap := FourValent.Pad.cap H
    Island.UnitFour child cap ∧ child.nV + child.nE ≤
      3*G.nV + (92*k+28)*edges.length + 18*h ∧
      ∃ P : Stock child, Optimal child cap P ∧ OnGrid D P ∧ value P = value F := by
  have size := (padded_generator G edges locations shortcuts k h few chains reduced euler L.keys L.unique
    L.site L.ordinary L.sites L.balance).2
  obtain ⟨degree,stock⟩ := L.padded_optimal euler F opt benchmark
  exact ⟨degree,size,stock⟩

end Multiflow.DoubleClique.SparseTurns.SwitchGraph

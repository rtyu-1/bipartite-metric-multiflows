import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkFamily

/-! Parse the whole physical trace table at once. Each emitted open chain
earns its true terminal distance exactly once, even when erasing cycles
changes its list of physical edges. -/
namespace Multiflow.DoubleClique.Island.Frozen.WalkTrace

open GeneratorAssembly
variable {n m a : ℕ} {G : Network n m}

def ends (a : ℕ) : List (End a) :=
  (List.finRange a).flatMap fun i => [(i,false),(i,true)]

namespace Input
variable (A : Input G a)

def selectedRoute (ok : A.valid = true) (p : End a) : Option (Route G) :=
  if free : A.mate p = none then
    let j := A.journey ok p free
    if number p < number j.finish then j.emit A else none
  else none

theorem selectedRoute_some {ok : A.valid = true} {p : End a} {r : Route G}
    (h : A.selectedRoute ok p = some r) :
    ∃ free : A.mate p = none, number p < number (A.journey ok p free).finish ∧
      (A.journey ok p free).emit A = some r := by
  unfold selectedRoute at h
  split at h <;> try contradiction
  next free =>
    dsimp only at h
    split at h <;> try contradiction
    exact ⟨free,by assumption,h⟩

theorem select_eq (ok : A.valid = true) (p : End a) :
    A.select ok p = (A.selectedRoute ok p).map (fun r => RawPaths.render (r,1)) := by
  unfold select selectedRoute
  split <;> try rfl
  dsimp only
  split <;> rfl

/-- Typed path counts in precisely the order in which the reader emits them. -/
def countedPaths (ok : A.valid = true) : Counts G :=
  ((ends a).filterMap (A.selectedRoute ok)).map fun r => (r,1)

theorem runAll_render (ok : A.valid = true) :
    A.runAll = some ((A.countedPaths ok).map RawPaths.render) := by
  unfold runAll
  rw [dif_pos ok]
  congr 1
  simp only [countedPaths,List.map_map,List.map_filterMap,ends,Function.comp_def]
  apply congrArg (fun f => List.filterMap f _)
  funext p
  rw [A.select_eq,Option.map_map]
  rfl

theorem runAll_parse (ok : A.valid = true) :
    A.runAll.bind (RawPaths.parse G) = some (A.countedPaths ok) := by
  rw [A.runAll_render ok]
  apply RawPaths.parse_of_render
  intro p hp
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hp
  exact Nat.zero_lt_one

/-- The natural weight of one selected index. A closed chain, or the larger
end of an open chain, contributes zero. -/
def endpointReward (ok : A.valid = true) (p : End a) : ℕ :=
  if free : A.mate p = none then
    let j := A.journey ok p free
    if number p < number j.finish then dist j.first j.last else 0
  else 0

private theorem dist_same (s : Terminal n m) : dist s s = 0 := by cases s <;> simp [dist]

/-- Ordinary interiors allow the raw walk to be simplified to a route.
Equal-label walks earn zero, also when they are discarded by the reader. -/
private theorem selected_reward (ok : A.valid = true) (p : End a)
    (proper : ∀ free : A.mate p = none,
      ∀ v ∈ ((A.journey ok p free).path.walk.steps.map Prod.snd).dropLast,
      ∀ s, v ≠ G.terminal s) :
    ((A.selectedRoute ok p).map (fun r => dist r.src r.dst)).getD 0 = A.endpointReward ok p := by
  unfold selectedRoute endpointReward
  split
  next free =>
    dsimp only
    split
    next selected =>
      let j := A.journey ok p free
      by_cases ne : j.first ≠ j.last
      · have someRoute : ∃ r, j.emit A = some r := by
          have inner : ∀ v ∈ (j.path.walk.steps.map Prod.snd).dropLast, ∀ s, v ≠ G.terminal s := proper free
          unfold Journey.emit
          rw [dif_pos ne,dif_pos inner]
          exact ⟨_,rfl⟩
        obtain ⟨r,read⟩ := someRoute
        have ends := j.emit_spec A r read
        change ((j.emit A).map _).getD 0 = dist j.first j.last
        rw [read]
        simp [ends.1,ends.2.1]
      · have eq := not_not.mp ne
        change ((j.emit A).map _).getD 0 = dist j.first j.last
        simp [Journey.emit,ne,eq,dist_same]
    next => rfl
  next => rfl

/-- Sum the true endpoint rewards of the ordered open chains. The proof
works for any table with ordinary interiors and uses no capacity assumptions. -/
theorem countedPaths_reward (ok : A.valid = true)
    (proper : ∀ p (free : A.mate p = none),
      ∀ v ∈ ((A.journey ok p free).path.walk.steps.map Prod.snd).dropLast,
      ∀ s, v ≠ G.terminal s) :
    RawPaths.rewardUnits (A.countedPaths ok) = ((ends a).map (A.endpointReward ok)).sum := by
  have sum (xs : List (End a)) :
      (((xs.filterMap (A.selectedRoute ok)).map fun r => dist r.src r.dst)).sum =
        (xs.map (A.endpointReward ok)).sum := by
    induction xs with
    | nil => rfl
    | cons p xs ih =>
      have hp := A.selected_reward ok p (proper p)
      cases h : A.selectedRoute ok p with
      | none => simp [h,ih,← hp] 
      | some r => simp [h,ih,← hp]
  simpa only [RawPaths.rewardUnits, countedPaths,List.map_map,Function.comp_def,Nat.mul_one] using sum (ends a)

private theorem ends_sum (w : End a → ℕ) :
    ((ends a).map w).sum = ∑ p, w p := by
  have flatten (xs : List (Fin a)) :
      ((xs.flatMap (fun i => [(i,false),(i,true)])).map w).sum =
        (xs.map (fun i => w (i,false) + w (i,true))).sum := by
    induction xs with
    | nil => rfl
    | cons i xs ih => simp [ih,Nat.add_assoc]
  rw [ends,flatten,← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool,Nat.add_comm]

private theorem dist_swap (s t : Terminal n m) : dist s t = dist t s := by
  cases s <;> cases t <;> simp [dist,eq_comm]

/-- In particular, the reward has an orientation-free description. Counting
it in grid units, every open end contributes its distance to its partner;
the resulting sum is twice the reward of the emitted path list. -/
theorem countedPaths_twice_reward (ok : A.valid = true)
    (proper : ∀ p (free : A.mate p = none),
      ∀ v ∈ ((A.journey ok p free).path.walk.steps.map Prod.snd).dropLast,
      ∀ s, v ≠ G.terminal s) :
    2 * RawPaths.rewardUnits (A.countedPaths ok) =
      ∑ p : {p : End a // A.mate p = none},
        dist (A.journey ok p.val p.property).first (A.journey ok p.val p.property).last := by
  classical
  let O := {p : End a // A.mate p = none}
  let P : O ≃ O := ⟨partner (A.diagram ok),partner (A.diagram ok),
      partner_reverse (A.diagram ok),partner_reverse (A.diagram ok)⟩
  let j (p : O) := A.journey ok p.val p.property
  let w (p : O) := dist (j p).first (j p).last
  have back (p : O) : P (P p) = p := partner_reverse (A.diagram ok) p
  have finish (p : O) : (j p).finish = (P p).val := rfl
  have lab (p : O) : (j p).last = (j (P p)).first := by
    apply G.terminal_injective
    calc
      _ = A.gate (j p).finish := (j p).last_at.symm
      _ = A.gate (P p).val := congrArg A.gate (finish p)
      _ = _ := (j (P p)).first_at
  have rev (p : O) : w (P p) = w p := by
    change dist (j (P p)).first (j (P p)).last = dist (j p).first (j p).last
    rw [lab (P p),back,← lab p,dist_swap]
  let selected (p : O) := A.endpointReward ok p.val
  have oriented (p : O) : selected p =
      if number p.val < number (P p).val then w p else 0 := by
    simp only [selected,endpointReward,dif_pos p.property]
    rfl
  have pair (p : O) : selected p + selected (P p) = w p := by
    have h := one_orientation (A.diagram ok) p
    change (number p.val < number (P p).val) ↔ ¬ number (P p).val < number (P (P p)).val at h
    rw [oriented,oriented]
    by_cases chosen : number p.val < number (P p).val
    · rw [if_pos chosen,if_neg (h.mp chosen),Nat.add_zero]
    · have other : number (P p).val < number (P (P p)).val := by tauto
      rw [if_neg chosen,if_pos other,Nat.zero_add,rev]
  have total : RawPaths.rewardUnits (A.countedPaths ok) = ∑ p : O, selected p := by
    rw [A.countedPaths_reward ok proper,ends_sum]
    have all := Fintype.sum_subtype_add_sum_subtype (fun p : End a => A.mate p = none) (A.endpointReward ok)
    have zero : (∑ p : {p : End a // ¬ A.mate p = none}, A.endpointReward ok p.val) = 0 := by
      apply Finset.sum_eq_zero
      intro p _
      simp [endpointReward,p.property]
    rw [zero,Nat.add_zero] at all
    exact all.symm
  rw [total,two_mul]
  calc
    _ = (∑ p, selected p) + ∑ p, selected (P p) := congrArg _ (P.sum_comp selected).symm
    _ = ∑ p, (selected p + selected (P p)) := Finset.sum_add_distrib.symm
    _ = ∑ p, w p := Finset.sum_congr rfl (fun p _ => pair p)

end Input
end Multiflow.DoubleClique.Island.Frozen.WalkTrace

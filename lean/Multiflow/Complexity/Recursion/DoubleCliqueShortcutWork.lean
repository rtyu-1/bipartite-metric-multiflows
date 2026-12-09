import Multiflow.Complexity.Recursion.DoubleCliqueShortcutCapacity

/-! Full-channel work after endpoint matching. The partial matching cancels
every joined arrival and departure, including those on closed cycles. The
remaining ends are in bijection with the actual enumerated open chains. -/
namespace Multiflow.DoubleClique.GeneratorChannels
open FullLaneChains GeneratorAssembly
open private first forward backward startsAt pinned siteIndex fuel fuel_card started ends
  seeds fromVertex toVertex from Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueGeneratorShortcuts
open private first_step from Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFullLaneChains
variable {n m : ℕ} (G : Network n m) (D : ℕ) (ps : Counts G)

private theorem boundary {α : Type*} [Fintype α] [DecidableEq α]
    (f g : α → Option α) (inv : ∀ a b, f a=some b ↔ g b=some a) (out inc : α → ℝ)
    (joint : ∀ a b, f a=some b → inc a=out b) :
    (∑ a : α, (inc a - out a)) = (∑ a, if f a=none then inc a else 0) -
      (∑ a, if g a=none then out a else 0) := by
  have left (a) : (if f a=none then 0 else inc a) =
      ∑ b, if f a=some b then out b else 0 := by
    cases h : f a with
    | none => simp
    | some b => simp [h,joint a b h]
  have right (b) : (∑ a, if f a=some b then out b else 0) =
      if g b=none then 0 else out b := by
    simp_rw [inv]
    cases h : g b <;> simp
  have matched : (∑ a, if f a=none then 0 else inc a) =
      ∑ a, if g a=none then 0 else out a := by
    simp_rw [left]; rw [Finset.sum_comm]; simp only [right]
  have all (s : α → Option α) (p : α → ℝ) :
      (∑ a, p a) = (∑ a, if s a=none then p a else 0) +
        (∑ a, if s a=none then 0 else p a) := by
    rw [←Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun a _ => by split <;> simp)
  rw [Finset.sum_sub_distrib,all f inc,all g out,matched]
  ring

private theorem sum_indexed {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (F : β → α) (inj : Function.Injective F) (P : α → Prop) [DecidablePred P]
    (range : ∀ a, P a ↔ ∃ b, F b=a) (q : α → ℝ) :
    (∑ a, if P a then q a else 0) = ∑ b, q (F b) := by
  classical
  have one (a) : (if P a then q a else 0) = ∑ b, if F b=a then q a else 0 := by
    by_cases yes : P a
    · obtain ⟨b,rfl⟩ := (range a).mp yes
      simp [yes,inj.eq_iff]
    · have no (b) : F b ≠ a := fun eq => yes ((range a).mpr ⟨b,eq⟩)
      simp [yes,no]
  simp_rw [one]
  rw [Finset.sum_comm]
  simp

private theorem terminal_last {α : Type*} (f : α → Option α) (a b : α) (j k : ℕ)
    (lt : j<k) (arrived : advance f j a=some b) (stop : f b=none) : last f k a=b := by
  induction j generalizing a k with
  | zero =>
    have eq : a=b := Option.some.inj arrived
    subst a; cases k <;> first | omega | simp [last,stop]
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [first_step,Option.bind_eq_some_iff] at arrived
      obtain ⟨c,h,left⟩ := arrived
      simpa [last,h] using ih c k (by omega) left

private def finalCopy (s : Seed G D ps) := last (forward G D ps) (fuel G D ps) (first G D ps s)

private theorem prev_none (s : Seed G D ps) : backward G D ps (first G D ps s)=none :=
  FullLanePairing.startAt_no_predecessor ..

private theorem all_starts (a : Copy G D ps) :
    backward G D ps a=none ↔ ∃ s : Seed G D ps, first G D ps s = a := by
  refine ⟨fun absent => ?_,?_⟩
  · obtain ⟨i,hi⟩ := (siteIndex G).symm.surjective (outgoing G a.1)
    have ex : ∃ j : Fin (startsAt G D ps ((siteIndex G).symm i)),
        FullLanePairing.startAt (fullWidth G D ps) (incoming G) (outgoing G) (pinned G)
          ((siteIndex G).symm i) j=a := by
      rw [hi]
      exact FullLanePairing.startAt_surjective _ _ _ _ a absent
    obtain ⟨j,h⟩ := ex
    exact ⟨⟨i,j⟩,h⟩
  · rintro ⟨s,rfl⟩; exact prev_none G D ps s

private theorem all_ends (a : Copy G D ps) :
    forward G D ps a=none ↔ ∃ s : Seed G D ps, finalCopy G D ps s=a := by
  refine ⟨fun stop => ?_,?_⟩
  · let f := forward G D ps
    let g := backward G D ps
    have inv (x y) : f x=some y ↔ g y=some x := FullLanePairing.inverse ..
    obtain ⟨b,start,j,lt,reach⟩ := ending_from_start f g inv a stop
    have empty : g b=none := by
      cases h : g b with
      | none => rfl
      | some x => exact False.elim (start x ((inv x b).mpr h))
    obtain ⟨s,eq⟩ := (all_starts G D ps b).mp empty
    refine ⟨s,?_⟩
    change last f (fuel G D ps) (first G D ps s) = a
    rw [eq]
    exact terminal_last f b a j _ (lt.trans_eq (fuel_card G D ps)) reach stop
  · rintro ⟨s,rfl⟩; exact (last_spec _ _ _ (ends G D ps s)).1

private theorem last_color (a : Copy G D ps) (k : ℕ) :
    (incoming G (last (forward G D ps) k a).1).2 = (outgoing G a.1).2 := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    cases h : forward G D ps a with
    | none => simp [last,h,incoming,outgoing,LaneCount.source,LaneCount.target]
    | some b =>
      rw [last,h,Option.elim_some,ih]
      exact (congrArg Prod.snd ((FullLanePairing.next_iff ..).mp h).1).symm

def shortcutClass (s : Shortcut G D ps) : StockLanes.Class n m := (outgoing G (first G D ps s.start).1).2

private theorem filtered_pay (q : StockLanes.Class n m → Fin G.nV → ℝ) (ys : List (Shortcut G D ps)) :
    ((ys.filter fun r => decide (r.src≠r.dst)).map
      (fun r => q (shortcutClass G D ps r) r.dst - q (shortcutClass G D ps r) r.src)).sum =
    (ys.map fun r => q (shortcutClass G D ps r) r.dst - q (shortcutClass G D ps r) r.src).sum := by
  induction ys with
  | nil => rfl
  | cons r ys ih =>
    by_cases h : r.src=r.dst <;> simpa [h] using ih

private theorem final_injective : Function.Injective (finalCopy G D ps) := by
  intro s t eq
  obtain ⟨_,i,_,left⟩ := last_spec _ _ _ (ends G D ps s)
  obtain ⟨_,j,_,right⟩ := last_spec _ _ _ (ends G D ps t)
  change advance (forward G D ps) i (first G D ps s) = some (finalCopy G D ps s) at left
  change advance (forward G D ps) j (first G D ps t) = some (finalCopy G D ps t) at right
  rw [eq] at left
  exact seed_first_injective G D ps ((meeting _ (fun h k => FullLanePairing.injective_next _ _ _ _ h k)
    (started G D ps s) (started G D ps t) left right).1)

/-- Work in all full bundles is exactly the work on the retained shortcut
edges. The potentials can be chosen independently for every signed class. -/
theorem shortcut_work (q : StockLanes.Class n m → Fin G.nV → ℝ) :
    (∑ i : Bundle G, (q (incoming G i).2 (incoming G i).1 - q (outgoing G i).2 (outgoing G i).1) *
      (fullWidth G D ps i : ℝ)) =
    ((shortcuts G D ps).map fun r =>
      q (shortcutClass G D ps r) r.dst - q (shortcutClass G D ps r) r.src).sum := by
  let out := fun t : Copy G D ps => q (outgoing G t.1).2 (outgoing G t.1).1
  let inc := fun t : Copy G D ps => q (incoming G t.1).2 (incoming G t.1).1
  have raw : (∑ i : Bundle G, (q (incoming G i).2 (incoming G i).1 - q (outgoing G i).2 (outgoing G i).1) *
      (fullWidth G D ps i : ℝ)) = ∑ t : Copy G D ps, (inc t - out t) := by
    rw [Fintype.sum_sigma]
    simp [inc,out,mul_comm,mul_sub,sub_mul,Finset.sum_sub_distrib]
  have telescopes := boundary (forward G D ps) (backward G D ps) (fun _ _ => FullLanePairing.inverse ..)
    out inc (fun a b h => congrArg (fun p : Site G => q p.2 p.1) ((FullLanePairing.next_iff ..).mp h).1)
  rw [raw,telescopes,sum_indexed (finalCopy G D ps) (final_injective G D ps) _ (all_ends G D ps),
    sum_indexed (first G D ps) (seed_first_injective G D ps) _ (all_starts G D ps),←Finset.sum_sub_distrib]
  unfold shortcuts
  rw [filtered_pay]
  let F (s : Seed G D ps) := q (shortcutClass G D ps (shortcut G D ps s)) (shortcut G D ps s).dst -
    q (shortcutClass G D ps (shortcut G D ps s)) (shortcut G D ps s).src
  have list_eq : ((seeds G D ps).map F).sum = ∑ s : Seed G D ps, F s := by
    simp only [seeds,List.map_ofFn,Fin.sum_ofFn,Function.comp_apply]
    exact (@finSigmaFinEquiv (G.nV * LaneClass.count n m)
      (fun v => startsAt G D ps ((siteIndex G).symm v))).symm.sum_comp F
  rw [List.map_map]
  change _ = ((seeds G D ps).map F).sum
  rw [list_eq]
  apply Finset.sum_congr rfl
  intro s _
  change q (incoming G (last (forward G D ps) (fuel G D ps) (first G D ps s)).1).2 _ - _ = _
  rw [last_color]; rfl

/-- Specialization to one class of directed flow on the compressed graph. -/
theorem shortcut_work_class (c : StockLanes.Class n m) (q : Fin G.nV → ℝ) :
    (∑ i : Bundle G, if (outgoing G i).2=c then
      (q (incoming G i).1 - q (outgoing G i).1)*(fullWidth G D ps i : ℝ) else 0) =
    ((shortcuts G D ps).map fun r => if shortcutClass G D ps r=c then q r.dst-q r.src else 0).sum := by
  have w := shortcut_work G D ps (fun i v => if i=c then q v else 0)
  have same (i : Bundle G) : (incoming G i).2 = (outgoing G i).2 := rfl
  have sub (i : StockLanes.Class n m) (u v : Fin G.nV) :
      (if i=c then q v else 0) - (if i=c then q u else 0) = if i=c then q v-q u else 0 := by
    by_cases h : i=c <;> simp [h]
  simpa only [same,sub,ite_mul,zero_mul] using w

end Multiflow.DoubleClique.GeneratorChannels

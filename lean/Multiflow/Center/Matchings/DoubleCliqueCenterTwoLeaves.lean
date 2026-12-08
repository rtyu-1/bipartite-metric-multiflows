import Multiflow.Center.Matchings.DoubleCliqueCenterArmCycles
import Multiflow.Existence.Reassembly.DoubleCliqueSewnRoutes

/-! Combine half-unit terminal turns at multi-arm vertices with transit routes
on the ordinary graph. A single ordinary walk suffices to connect two
remaining arms of distinct roots on the same side. -/
namespace Multiflow.DoubleClique.Island.ArmCycles
noncomputable section
open scoped Classical
open CutParity
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ}
variable {A : Type} [Fintype A] (edge : A ↪ Fin G.nE) (base : A → Fin G.nV)
  (root : A → Terminal n m) (ord : ∀ a, Ordinary G (base a))
  (joins : ∀ a, G.Joins (edge a) (base a) (G.terminal (root a)))
  (σ : Equiv.Perm A) (same : ∀ a, base (σ a) = base a)
  (reward : ∀ a, dist (root a) (root (σ a)) = 2) (moves : ∀ a, σ a ≠ a)

include base root ord joins σ same reward moves in
theorem routes_with_transit (one : ∀ e, c e = 1) (T : Stock G) (valid : Feasible G c T)
    (grid : OnGrid 2 T) (away : ∀ a, load T (edge a) = 0)
    (size : terminalCeiling G c = (Fintype.card A : ℝ) + value T) : GridOpt G c 2 := by
  classical
  obtain ⟨F,weights,valF,fee⟩ := stock edge base root ord joins σ same reward moves
  have top : value (F ++ T) = terminalCeiling G c := by simp [value] at valF size ⊢; linarith
  refine ⟨F ++ T,⟨⟨?_,?_⟩,fun H h => (value_le_ceiling h).trans_eq top.symm⟩,?_⟩
  · intro z hz
    rcases List.mem_append.mp hz with h|h
    · rw [weights z h]; norm_num
    · exact valid.1 z h
  · intro e
    have sum : load (F ++ T) e = load F e + load T e := by simp [load]
    rw [sum,fee]
    by_cases mem : e ∈ Set.range edge
    · obtain ⟨a,rfl⟩ := mem
      simp [away,one]
    · simpa [mem] using valid.2 e
  · intro z hz
    rcases List.mem_append.mp hz with h|h
    · exact ⟨1,by rw [weights z h]; norm_num⟩
    · exact grid z h

include base root ord joins σ same reward moves in
/-- Simultaneous integral paths may share ordinary vertices. Only physical
edge-disjointness and disjointness from the locally rotated arms are needed. -/
theorem routes_with_disjoint_pairs {I : Type} [Fintype I] (one : ∀ e, c e = 1)
    (p : I → Route G) (far : ∀ i, dist (p i).src (p i).dst = 2)
    (disjoint : ∀ e i j, (p i).uses e → (p j).uses e → i = j)
    (outside : ∀ i a, (p i).uses (edge a) = false)
    (size : terminalCeiling G c = (Fintype.card A : ℝ) + 2 * Fintype.card I) : GridOpt G c 2 := by
  classical
  let T : Stock G := Finset.univ.toList.map (fun i => (p i,(1 : ℝ)))
  have weight {z} (hz : z ∈ T) : z.2 = 1 := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    rfl
  have loadT (e : Fin G.nE) : load T e = ∑ i, if (p i).uses e then (1 : ℝ) else 0 := by
    simp [T,load,Function.comp_def,Finset.sum_map_toList]
  apply routes_with_transit edge base root ord joins σ same reward moves one T
  · refine ⟨fun z hz => by rw [weight hz]; norm_num,fun e => ?_⟩
    rw [loadT,one,Nat.cast_one]
    by_cases h : ∃ i, (p i).uses e = true
    · obtain ⟨j,hj⟩ := h
      rw [Finset.sum_eq_single j]
      · simp [hj]
      · intro i _ ne
        exact if_neg (fun hi => ne (disjoint e i j hi hj))
      · simp
    · push_neg at h
      simp [h]
  · exact fun z hz => ⟨2,by rw [weight hz]; norm_num⟩
  · intro a
    simp [loadT,outside]
  · simpa [T,value,Function.comp_def,Finset.sum_map_toList,far,mul_comm] using size

private theorem extend_walk {u v w : Fin G.nV} {xs ys : List (Fin G.nE × Fin G.nV)}
    (h : G.WalksTo u xs v) (j : G.WalksTo v ys w) : G.WalksTo u (xs ++ ys) w := by
  induction xs generalizing u with
  | nil => exact h ▸ j
  | cons z xs ih => exact ⟨h.1,ih h.2⟩

private theorem ordinary_steps {u v : Fin G.nV} (xs : List (Fin G.nE × Fin G.nV))
    (walk : G.WalksTo u xs v) (start : Ordinary G u)
    (inside : ∀ w ∈ xs.map Prod.snd, Ordinary G w) :
    ∀ e ∈ xs.map Prod.fst, IsOrdinaryEdge G e := by
  induction xs generalizing u with
  | nil => simp
  | cons z xs ih =>
    obtain ⟨f,w⟩ := z
    have ow := inside w List.mem_cons_self
    intro e he
    rcases List.mem_cons.mp he with rfl|he
    · rcases walk.1 with h|h
      · exact ⟨h ▸ start,h ▸ ow⟩
      · exact ⟨h ▸ ow,h ▸ start⟩
    · exact ih walk.2 ow (fun y hy => inside y (List.mem_cons_of_mem _ hy)) e he

theorem bridgeRoute {u v : Fin G.nV} {s t : Terminal n m} {l r : Fin G.nE}
    (rewardPair : dist s t = 2) (left : G.Joins l u (G.terminal s)) (right : G.Joins r v (G.terminal t))
    (ou : Ordinary G u) (xs : List (Fin G.nE × Fin G.nV)) (walk : G.WalksTo u xs v)
    (inside : ∀ w ∈ xs.map Prod.snd, Ordinary G w) :
    ∃ p : Route G, p.src = s ∧ p.dst = t ∧ ∀ e, p.uses e → e = l ∨ e = r ∨ IsOrdinaryEdge G e := by
  have ne : s ≠ t := by rintro rfl; cases s <;> simp [dist] at rewardPair
  let steps := ((l,u) :: xs) ++ [(r,G.terminal t)]
  have whole : G.WalksTo (G.terminal s) steps (G.terminal t) :=
    extend_walk (show G.WalksTo (G.terminal s) ((l,u)::xs) v from ⟨left.symm,walk⟩)
      (show G.WalksTo v [(r,G.terminal t)] (G.terminal t) from ⟨right,rfl⟩)
  have proper : ∀ w ∈ (steps.map Prod.snd).dropLast, Ordinary G w := by
    simp only [steps,List.map_append,List.map_cons,List.map_nil]
    rw [List.dropLast_append_cons]
    simpa only [List.dropLast_single,List.append_nil] using (show ∀ w ∈ u :: xs.map Prod.snd, Ordinary G w from
      fun w hw => (List.mem_cons.mp hw).elim (fun h => h ▸ ou) (inside w))
  obtain ⟨p,hs,ht,sub⟩ := Sewing.route_of_walk ne steps whole proper
  refine ⟨p,hs,ht,fun e he => ?_⟩
  have mem := (sub.map Prod.fst).subset (show e ∈ p.steps.map Prod.fst by simpa [Route.uses] using he)
  simp [steps] at mem
  rcases mem with h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inr (ordinary_steps xs walk ou inside e (by simpa using h)))
  · exact Or.inr (Or.inl h)

include base root ord joins σ same reward moves in
theorem routes_with_two_leaves (one : ∀ e, c e = 1) {u v : Fin G.nV} {s t : Terminal n m}
    {l r : Fin G.nE} (rewardPair : dist s t = 2)
    (left : G.Joins l u (G.terminal s)) (right : G.Joins r v (G.terminal t))
    (ou : Ordinary G u) (xs : List (Fin G.nE × Fin G.nV)) (walk : G.WalksTo u xs v)
    (inside : ∀ w ∈ xs.map Prod.snd, Ordinary G w) (separate : ∀ a, edge a ≠ l ∧ edge a ≠ r)
    (size : terminalCeiling G c = (Fintype.card A : ℝ) + 2) : GridOpt G c 2 := by
  obtain ⟨p,hs,ht,support⟩ := bridgeRoute rewardPair left right ou xs walk inside
  let T : Stock G := [(p,1)]
  have fee (e) : load T e = if p.uses e then 1 else 0 := by simp [T,load]
  apply routes_with_transit edge base root ord joins σ same reward moves one T
  · refine ⟨?_,?_⟩
    · intro z hz
      obtain rfl := List.mem_singleton.mp hz
      norm_num
    · intro e
      rw [fee,one]; split <;> norm_num
  · intro z hz
    obtain rfl := List.mem_singleton.mp hz
    exact ⟨2,by norm_num⟩
  · intro a
    rw [fee,if_neg]
    intro used
    rcases support _ used with h|h|o
    · exact (separate a).1 h
    · exact (separate a).2 h
    · rcases joins a with h|h
      · exact o.2 (root a) (congrArg Prod.snd h)
      · exact o.1 (root a) (congrArg Prod.fst h)
  · simpa [T,value,hs,ht,rewardPair] using size

end
end Multiflow.DoubleClique.Island.ArmCycles

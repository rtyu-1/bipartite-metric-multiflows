import Multiflow.Existence.Bridges.DoubleCliqueBranchParityDonor
import Multiflow.Center.TerminalArms.DoubleCliqueOrdinaryTwoFan

/-! Route the two equal singleton roots to the two arms of a donor site
along two disjoint physical paths. Every other arm rotates at its base. -/
namespace Multiflow.DoubleClique.Island
noncomputable section
open scoped Classical
open CutParity TerminalArmEdge
open private vertices_ordinary from Multiflow.Existence.Bridges.DoubleCliqueBranchParityTwo
open private extend_walk from Multiflow.Center.Matchings.DoubleCliqueCenterTwoLeaves
variable {n m : ℕ} {G : Network n m}

private theorem arm_not_ord (a : Index G) : ¬ IsOrdinaryEdge G a.val := by
  intro h
  rcases joins a with eq | eq
  · exact h.2 _ (congrArg Prod.snd eq)
  · exact h.1 _ (congrArg Prod.fst eq)

private theorem arm_route (a d : Index G) (far : dist (root a) (root d) = 2)
    (xs : List (Fin G.nE × Fin G.nV)) (walk : G.WalksTo (base a) xs (base d))
    (ord : ∀ e ∈ xs.map Prod.fst, IsOrdinaryEdge G e) :
    ∃ p : Route G, dist p.src p.dst = 2 ∧
      ∀ e, p.uses e → e = a.val ∨ e = d.val ∨ e ∈ xs.map Prod.fst := by
  have ne : root a ≠ root d := by
    intro eq
    rw [eq] at far
    cases h : root d <;> simp [h,dist] at far
  let steps := ((a.val,base a) :: xs) ++ [(d.val,G.terminal (root d))]
  have whole : G.WalksTo (G.terminal (root a)) steps (G.terminal (root d)) :=
    extend_walk (show G.WalksTo _ ((a.val,base a)::xs) (base d) from ⟨(joins a).symm,walk⟩)
      (show G.WalksTo _ [(d.val,G.terminal (root d))] _ from ⟨joins d,rfl⟩)
  have proper : ∀ w ∈ (steps.map Prod.snd).dropLast, Ordinary G w := by
    simp only [steps,List.map_append,List.map_cons,List.map_nil]
    rw [List.dropLast_append_cons]
    simpa only [List.dropLast_single,List.append_nil] using (show ∀ w ∈ base a :: xs.map Prod.snd, Ordinary G w from
      fun w hw => (List.mem_cons.mp hw).elim (fun eq => eq ▸ ordinary a) (vertices_ordinary xs walk ord w))
  obtain ⟨p,hs,ht,sub⟩ := Sewing.route_of_walk ne steps whole proper
  refine ⟨p,by rwa [hs,ht],fun e he => ?_⟩
  have mem := (sub.map Prod.fst).subset (show e ∈ p.steps.map Prod.fst by simpa [Route.uses] using he)
  simp only [steps,List.map_append,List.map_cons,List.map_nil,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem
  tauto

private theorem fan_at (B : UniqueCenterFailure n m) (dual : ∀ H : Network n m, PinnedDuality H)
    (red : EulerBound 2 m 1) (blue : EulerBound 2 n 1) (a b d : Index B.G)
    (diff : base a ≠ base b) (only : branching B.G = {base a,base b}) :
    ∃ xs ys, B.G.WalksTo (base a) xs (base d) ∧ B.G.WalksTo (base b) ys (base d) ∧
      (∀ e ∈ xs.map Prod.fst, IsOrdinaryEdge B.G e) ∧
      (∀ e ∈ ys.map Prod.fst, IsOrdinaryEdge B.G e) ∧ (∀ e ∈ xs.map Prod.fst, e ∉ ys.map Prod.fst) := by
  classical
  obtain ⟨xs,hx,inside⟩ := B.conn _ _ (ordinary a) (ordinary d)
  have deg (z) : (ordinaryEdgesAt B.G z).card % 2 =
      ((if z = base a then 1 else 0) + (if z = base b then 1 else 0)) % 2 := by
    have branch (z) : (ordinaryEdgesAt B.G z).card = 3 ↔ z = base a ∨ z = base b := by
      calc
        _ ↔ z ∈ branching B.G := by simp [branching]
        _ ↔ _ := by rw [only]; simp
    by_cases ea : z = base a
    · simp [ea,diff,(branch _).mpr (.inl rfl)]
    by_cases eb : z = base b
    · simp [eb,diff.symm,(branch _).mpr (.inr rfl)]
    have n3 := mt (branch z).mp (not_or.mpr ⟨ea,eb⟩)
    simp only [ea,eb,if_false,zero_add,Nat.zero_mod]
    by_cases oz : Ordinary B.G z
    · have bounds := B.ordinary_degree_bounds dual red blue (root a) z oz
      omega
    · have empty : ordinaryEdgesAt B.G z = ∅ := Finset.eq_empty_iff_forall_not_mem.mpr (fun e mem => oz (ordinary_incident mem))
      simp [empty]
  obtain ⟨X,Y,wX,wY,oX,oY,dis,_,_⟩ := TwoFan.of_two_odd B.G (IsOrdinaryEdge B.G) _ _ _
    ⟨xs,hx,fun e he => (inside e he).2⟩ (fun e oe eq =>
      (B.subcubic_at dual (root a) _ oe.1).2.2.2 e (Prod.ext rfl eq.symm)) deg
  exact ⟨X,Y,wX,wY,oX,oY,dis⟩

/-- If there are exactly two branching sites then their single arms have
different roots. This includes repeated roots on either color. -/
theorem UniqueCenterFailure.two_branch_distinct_roots (B : UniqueCenterFailure n m)
    (dual : ∀ H : Network n m, PinnedDuality H) (red : EulerBound 2 m 1) (blue : EulerBound 2 n 1)
    (a b : Index B.G) (diff : base a ≠ base b) (only : branching B.G = {base a,base b}) :
    root a ≠ root b := by
  classical
  intro common
  obtain ⟨d,f,df,loc,dFar,fFar⟩ := B.two_branch_donor dual a b only common.symm
  have ua := B.branch_fiber dual a (by rw [only]; simp)
  have vb := B.branch_fiber dual b (by rw [only]; simp)
  have other (j : Index B.G) (far : dist (root a) (root j) = 2) : root j ≠ root a := by
    intro eq
    rw [eq] at far
    cases h : root a <;> simp [h,dist] at far
  have ab : a ≠ b := fun h => diff (congrArg base h)
  have ad : a ≠ d := fun h => other d dFar (congrArg root h.symm)
  have af : a ≠ f := fun h => other f fFar (congrArg root h.symm)
  have bd : b ≠ d := fun h => other d dFar ((congrArg root h.symm).trans common.symm)
  have bf : b ≠ f := fun h => other f fFar ((congrArg root h.symm).trans common.symm)
  have dw : base d ≠ base a := by
    intro eq
    have h := mem_armFiber.mpr eq
    rw [ua,Finset.mem_singleton] at h
    exact ad h.symm
  have dv : base d ≠ base b := by
    intro eq
    have h := mem_armFiber.mpr eq
    rw [vb,Finset.mem_singleton] at h
    exact bd h.symm
  have subset : {d,f} ⊆ armFiber B.G (base d) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact mem_armFiber.mpr rfl
    · obtain rfl := Finset.mem_singleton.mp h
      exact mem_armFiber.mpr loc.symm
  have donor : armFiber B.G (base d) = {d,f} := by
    symm
    apply Finset.eq_of_subset_of_card_le subset
    have size := B.fiber_size dual (root a) (ordinary d)
    have atLeast := (B.ordinary_degree_bounds dual red blue (root a) _ (ordinary d)).1
    simp [df]
    omega
  let K : Finset (Index B.G) := {a,b,d,f}
  let A := {x : Index B.G // x ∉ K}
  let edge : A ↪ Fin B.G.nE := ⟨fun z => z.val.val,fun _ _ h => Subtype.ext (Subtype.ext h)⟩
  let site (z : A) := base z.val
  let label (z : A) := root z.val
  have affected (x : Index B.G) : x ∈ K ↔ base x = base a ∨ base x = base b ∨ base x = base d := by
    constructor
    · intro h
      simp only [K,Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl <;> simp [loc]
    · rintro (h | h | h)
      all_goals have mem := mem_armFiber.mpr h
      · rw [ua,Finset.mem_singleton] at mem
        simp [K,mem]
      · rw [vb,Finset.mem_singleton] at mem
        simp [K,mem]
      · rw [donor,Finset.mem_insert,Finset.mem_singleton] at mem
        rcases mem with rfl | rfl <;> simp [K]
  have noSingle (w : Fin B.G.nV) : ¬ ∃! z : A, site z = w := by
    rintro ⟨z,hw,unique⟩
    have away := mt (affected z.val).mpr z.property
    have equal (x : Index B.G) (atW : base x = w) : x = z.val := by
      have eq : base z.val = base x := hw.trans atW.symm
      let g : A := ⟨x,fun blocked => away (eq ▸ (affected x).mp blocked)⟩
      exact congrArg Subtype.val (unique g atW)
    have one : armFiber B.G w = {z.val} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨mem_armFiber.mpr hw,fun x hx => equal x (mem_armFiber.mp hx)⟩
    have size := B.fiber_size dual (root a) (show Ordinary B.G w from hw ▸ ordinary z.val)
    rw [one,Finset.card_singleton] at size
    have bran : w ∈ branching B.G := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
    rw [only,Finset.mem_insert,Finset.mem_singleton] at bran
    exact away (bran.elim (fun h => .inl (hw.trans h)) (fun h => .inr (.inl (hw.trans h))))
  obtain ⟨σ,same,moves⟩ := ArmCycles.rotate_fibers site noSingle
  have gain (z : A) : dist (label z) (label (σ z)) = 2 := B.distinct_same_color_arms dual
    (ordinary z.val) _ _ (edge.injective.ne (moves z).symm) _ _ (joins z.val)
    (by change B.G.Joins (edge (σ z)) (site z) _; rw [← same z]; exact joins (σ z).val)
  obtain ⟨xs,ys,xw,yw,ox,oy,dis⟩ := fan_at B dual red blue a b d diff only
  obtain ⟨p,pFar,px⟩ := arm_route a d dFar xs xw ox
  obtain ⟨q,qFar,qy⟩ := arm_route b f (common ▸ fFar) ys (loc ▸ yw) oy
  have separate (e : Fin B.G.nE) (hp : p.uses e) (hq : q.uses e) : False := by
    rcases px e hp with rfl | rfl | ex
    · rcases qy _ hq with h | h | h
      · exact ab (Subtype.ext h)
      · exact af (Subtype.ext h)
      · exact arm_not_ord a (oy _ h)
    · rcases qy _ hq with h | h | h
      · exact bd (Subtype.ext h.symm)
      · exact df (Subtype.ext h)
      · exact arm_not_ord d (oy _ h)
    · rcases qy _ hq with rfl | rfl | h
      · exact arm_not_ord b (ox _ ex)
      · exact arm_not_ord f (ox _ ex)
      · exact dis _ ex h
  let path (i : Bool) := if i then q else p
  have nonuse (i : Bool) (z : A) : (path i).uses (edge z) = false := by
    apply Bool.eq_false_iff.mpr
    intro use
    have avoid (j : Index B.G) (hj : j ∈ K) : edge z ≠ j.val := fun eq => z.property (Subtype.ext eq ▸ hj)
    cases i
    · rcases px _ use with h | h | h
      · exact avoid a (by simp [K]) h
      · exact avoid d (by simp [K]) h
      · exact arm_not_ord z.val (ox _ h)
    · rcases qy _ use with h | h | h
      · exact avoid b (by simp [K]) h
      · exact avoid f (by simp [K]) h
      · exact arm_not_ord z.val (oy _ h)
  have count : Fintype.card (Index B.G) = Fintype.card A + 4 := by
    have total := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ K)
    have complement : Finset.univ.filter (fun z : Index B.G => z ∉ K) = Finset.univ \ K := by ext; simp
    have cardK : K.card = 4 := by simp [K,ab,ad,af,bd,bf,df]
    simpa only [A,Fintype.card_subtype,complement,cardK,Finset.card_univ] using total.symm
  apply B.bad
  apply ArmCycles.routes_with_disjoint_pairs edge site label (fun z => ordinary z.val) (fun z => joins z.val)
    σ same gain moves B.one path (fun i => by cases i <;> assumption) ?_ nonuse ?_
  · intro e i j hi hj
    cases i <;> cases j
    · rfl
    · exact (separate e hi hj).elim
    · exact (separate e hj hi).elim
    · rfl
  · rw [B.terminal_count,Fintype.card_bool]
    exact_mod_cast (by omega : Fintype.card (Index B.G) = Fintype.card A + 2 * 2)

/-- With only two branching sites, their singleton roots have opposite
colors. -/
theorem UniqueCenterFailure.two_branch_opposite (B : UniqueCenterFailure n m)
    (dual : ∀ H : Network n m, PinnedDuality H) (red : EulerBound 2 m 1) (blue : EulerBound 2 n 1)
    (a b : Index B.G) (diff : base a ≠ base b) (only : branching B.G = {base a,base b}) :
    dist (root a) (root b) = 1 := by
  have neq := B.two_branch_distinct_roots dual red blue a b diff only
  have weak := B.two_branch_roots dual a b diff only
  generalize root a = u at *
  generalize root b = v at *
  cases u <;> cases v <;> simp_all [dist]

end
end Multiflow.DoubleClique.Island

import Multiflow.Algorithm.UnitReduction.DoubleCliqueSmallPartDriver

/-! Original-edge accounting along the executable small-part driver. Costs are
computed on the trail histories before cycle erasure, so parallel edges that
share both endpoints still have separate resource budgets. -/
namespace Multiflow.DoubleClique.Island.TwoSide.SmallPartDriver

open GeneratorAssembly
variable {r : Nat} {G : Network 2 r}

def Trail.occurs (e : Fin G.nE) {u v} : Trail G u v → Nat
  | .edge j _ => if j=e then 1 else 0
  | .join a b _ => a.occurs e + b.occurs e

@[simp] theorem Trail.occurs_reverse (e : Fin G.nE) {u v} (t : Trail G u v) :
    t.reverse.occurs e = t.occurs e := by
  induction t with
  | edge => rfl
  | join _ _ _ a b => simp only [reverse,occurs,a,b,Nat.add_comm]

theorem Trail.segment_occurs (e : Fin G.nE) {u v} (t : Trail G u v) :
    ((t.segment.middle.map Prod.fst) ++ [t.segment.last]).count e = t.occurs e := by
  induction t with
  | edge j h => simp [segment,occurs,List.count_cons,beq_iff_eq]
  | join a b ord ia ib =>
    simp only [segment,Segment.join,List.map_append,List.map_cons,Prod.fst,
      List.count_append,List.count_cons,List.count_nil,Nat.zero_add,occurs] at *
    omega

def spent (e : Fin G.nE) (roads : List (Road G)) : Nat :=
  (roads.map fun p => p.path.occurs e).sum

private def atCost (e : Fin G.nE) {v : Fin G.nV} (a : Σ u, Trail G v u) := a.2.occurs e

private theorem localCost (e : Fin G.nE) (v : Fin G.nV) (x : Road G) :
    ((x.atLeft v).map (atCost e)).getD 0 =
      if x.left = v ∨ x.right = v then x.path.occurs e else 0 := by
  rcases x with ⟨l,w,p⟩
  dsimp only
  by_cases h : l=v
  · subst l; simp [Road.atLeft,atCost]
  by_cases h' : w=v
  · subst w; simp [Road.atLeft,atCost,h]
  simp [Road.atLeft,h,h']

private theorem partition_cost (e : Fin G.nE) (v : Fin G.nV) (xs : List (Road G)) :
    spent e (xs.filter (fun p => p.left != v && p.right != v)) +
      ((xs.filterMap (fun p => p.atLeft v)).map (atCost e)).sum = spent e xs := by
  induction xs with
  | nil => simp [spent]
  | cons x xs ih =>
    have fee := localCost e v x
    by_cases h : x.left = v ∨ x.right = v
    · have no : (x.left != v && x.right != v) = false := by rcases h with l|r <;> simp [*]
      cases hopt : x.atLeft v with
      | none => simp [hopt,h] at fee; simp [no,spent,hopt,fee.symm] at *; omega
      | some a => simp [hopt,h] at fee; simp [no,spent,hopt] at *; omega
    · have yes : (x.left != v && x.right != v) = true := by simp_all
      have hopt : x.atLeft v = none := by simp [Road.atLeft,not_or.mp h |>.1,not_or.mp h |>.2]
      simp [hopt,yes,spent] at *
      omega

private theorem connect_cost (e : Fin G.nE) {v : Fin G.nV} (ord : Ordinary G v)
    (a b : Σ u, Trail G v u) : spent e (connect ord a b) ≤ atCost e a + atCost e b := by
  unfold connect
  split <;> simp [spent,atCost,Trail.occurs]

private theorem spent_append (e : Fin G.nE) (a b : List (Road G)) :
    spent e (a++b) = spent e a + spent e b := by simp [spent]

theorem option_spent (e : Fin G.nE) (rs : List (Road G)) (v : Fin G.nV) (ord : Ordinary G v)
    {ps} (selected : ps ∈ options rs v ord) : spent e ps ≤ spent e rs := by
  have totals := partition_cost e v rs
  unfold options at selected
  split at selected <;> rename_i h
  · simpa [h,show ps = _ from List.mem_singleton.mp selected] using totals.le
  · rename_i a b
    have p := connect_cost e ord a b
    simp only [h,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at totals
    obtain rfl := List.mem_singleton.mp selected
    rw [spent_append]
    omega
  · rename_i a b c d
    have ab := connect_cost e ord a b
    have ac := connect_cost e ord a c
    have ad := connect_cost e ord a d
    have bc := connect_cost e ord b c
    have bd := connect_cost e ord b d
    have cd := connect_cost e ord c d
    simp only [h,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at totals
    simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
    rcases selected with rfl|rfl|rfl <;> simp only [spent_append] <;> omega
  · contradiction

private theorem init_atMost (e : Fin G.nE) (c : Fin G.nE → Nat) :
    spent e (initial G c) ≤ c e := by
  let emit (j : Fin G.nE) : Option (Road G) :=
    if c j=0 ∨ (G.edge j).1=(G.edge j).2 then none else some ⟨_,_,.edge j (.inl rfl)⟩
  have count (xs : List (Fin G.nE)) :
      spent e (xs.filterMap emit) = if c e=0 ∨ (G.edge e).1=(G.edge e).2 then 0 else xs.count e := by
    induction xs with
    | nil => simp [spent]
    | cons x xs ih =>
      by_cases h : c x=0 ∨ (G.edge x).1=(G.edge x).2 <;> by_cases eq : x=e
      · subst x; simpa [emit,h] using ih
      · simp [emit,h,eq,List.count_cons,beq_iff_eq] at *; omega
      · subst x; simp [emit,h,List.count_cons,spent,Trail.occurs] at *; omega
      · simp [emit,h,eq,List.count_cons,beq_iff_eq,spent,Trail.occurs] at *; omega
  change spent e ((List.finRange G.nE).filterMap emit) ≤ _
  rw [count]
  have once := List.nodup_iff_count_le_one.mp (List.nodup_finRange G.nE) e
  split <;> omega

open private terminalAt from Multiflow.Optimization.SupportReduction.DoubleCliqueRawPaths

private theorem returned_route_spent (e : Fin G.nE) (p : Road G) {z : Route G × Nat}
    (found : route p = some z) : (if z.1.uses e then z.2 else 0) ≤ p.path.occurs e := by
  unfold route at found
  cases ha : terminalAt G p.left.val with
  | none => simp [ha] at found
  | some a =>
    cases hb : terminalAt G p.right.val with
    | none => simp [ha,hb] at found
    | some b =>
      simp only [ha,hb,bind,Option.bind] at found
      split at found <;> rename_i ne
      · have same := Option.some.inj found
        subst z
        split <;> rename_i used
        · have h₁ : G.terminal a.val = p.left := Fin.ext a.property
          have h₂ : G.terminal b.val = p.right := Fin.ext b.property
          let sg := p.path.segment
          let q := Sewing.eraseRoute (G := G) ne (sg.middle ++ [(sg.last,p.right)])
            (by rw [h₁,h₂]; exact sg.walks) (by
              intro v hv
              simp only [List.map_append,List.map_cons,List.map_nil,List.dropLast_concat] at hv
              obtain ⟨x,h,eq⟩ := List.mem_map.mp hv
              exact eq ▸ sg.ordinary x h)
          have sub := q.property.2.2
          have h := (sub.map Prod.fst).count_le e
          have pos := List.count_pos_iff.mpr (List.contains_iff_mem.mp used)
          simp only [List.map_append,List.map_cons,List.map_nil] at h
          exact (show 1 ≤ _ from pos).trans (h.trans_eq (p.path.segment_occurs e))
        · exact Nat.zero_le _
      · contradiction

private theorem final_spent (e : Fin G.nE) (rs : List (Road G)) {out : Counts G}
    (found : rs.mapM route = some out) : RawPaths.loadUnits out e ≤ spent e rs := by
  induction rs generalizing out with
  | nil =>
    have h : [] = out := by simpa using found
    subst out
    rfl
  | cons a rs ih =>
    cases ha : route a with
    | none => simp [List.mapM_cons,ha] at found
    | some q =>
      cases hs : rs.mapM route with
      | none => simp [List.mapM_cons,ha,hs] at found
      | some ps =>
        have eq : q::ps = out := by simpa [List.mapM_cons,ha,hs] using found
        subst out
        exact Nat.add_le_add (returned_route_spent e a ha) (ih hs)

theorem reduce_spent (query : (H : Network 2 r) → (Fin H.nE → Nat) → Nat) (base : Nat)
    (vs : List (Fin G.nV)) (rs : List (Road G)) {out : Counts G}
    (found : reduce query base vs rs = some out) (e : Fin G.nE) :
    RawPaths.loadUnits out e ≤ spent e rs := by
  induction vs generalizing rs with
  | nil => exact final_spent e rs found
  | cons v vs ih =>
    rw [reduce] at found
    split at found <;> rename_i ord
    · dsimp only at found
      split at found <;> rename_i hs
      · exact (ih _ found).trans (option_spent e rs v ord (by rw [hs]; simp))
      · cases selected : (options rs v ord).find? (fun ps =>
          query (topology G ps) (fun _ => 1) == base) with
        | none => simp [selected] at found
        | some ps =>
          have run : reduce query base vs ps = some out := by simpa [selected] using found
          exact (ih _ run).trans (option_spent e rs v ord (List.mem_of_find?_eq_some selected))
    · exact ih _ found

theorem original_capacity (query : (H : Network 2 r) → (Fin H.nE → Nat) → Nat) (base : Nat)
    (c : Fin G.nE → Nat) {out : Counts G}
    (found : reduce query base (List.finRange G.nV) (initial G c) = some out) :
    RawPaths.checkCapacity c 1 out = true := by
  apply decide_eq_true
  refine ⟨by decide, fun e => ?_⟩
  rw [Nat.one_mul]
  exact (reduce_spent _ _ _ _ found e).trans (init_atMost e c)

end Multiflow.DoubleClique.Island.TwoSide.SmallPartDriver

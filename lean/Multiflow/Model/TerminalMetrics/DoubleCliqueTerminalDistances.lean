import Multiflow.Existence.Reassembly.DoubleCliqueSewnRoutes
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.BigOperators.Group.List

/-! Physical distances capped at two. Walks may repeat vertices or pass
through other terminals. Splitting and erasing them preserves the lower
bound certified by an admissible length on proper routes. -/
namespace Multiflow.DoubleClique
noncomputable section
variable {n m : ℕ} {G : Network n m} {l : Fin G.nE → ℝ}

/-- Admissibility on simple proper terminal routes bounds every walk. -/
theorem admissible_walk_bound (hl : Admissible G l) (s t : Terminal n m)
    (xs : List (Fin G.nE × Fin G.nV)) (w : G.WalksTo (G.terminal s) xs (G.terminal t)) :
    (dist s t : ℝ) ≤ (xs.map fun z => l z.1).sum := by
  obtain ⟨R,sub,reward⟩ := Sewing.routes_of_walk s t xs w
  have total (P : List (Route G)) : (((P.map fun p => dist p.src p.dst).sum : ℕ) : ℝ) ≤
      ((P.flatMap Route.steps).map fun z => l z.1).sum := by
    induction P with
    | nil => simp
    | cons p P ih =>
      simp only [List.map_cons,List.sum_cons,Nat.cast_add,List.flatMap_cons,List.map_append,List.sum_append]
      exact add_le_add ((hl.2 p).trans_eq (pathLength_eq_steps l p)) ih
  have trim := (sub.map (fun z => l z.1)).sum_le_sum (by
    intro z hz
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hz
    exact hl.1 p.1)
  exact (Nat.cast_le.mpr reward).trans ((total R).trans trim)

private def walkPrices (l : Fin G.nE → ℝ) (i : Terminal n m) (u : Fin G.nV) : Set ℝ :=
  {a | a=2 ∨ ∃ xs : List (Fin G.nE × Fin G.nV), G.WalksTo u xs (G.terminal i) ∧ a=(xs.map fun z => l z.1).sum}

private theorem capped_nonempty (i : Terminal n m) (u : Fin G.nV) : (walkPrices l i u).Nonempty :=
  ⟨2,Or.inl rfl⟩

private theorem capped_nonneg (hl : Admissible G l) (i : Terminal n m) (u : Fin G.nV) :
    ∀ x∈walkPrices l i u, (0 : ℝ)≤x := by
  rintro _ (rfl|⟨xs,_,rfl⟩)
  · norm_num
  · apply List.sum_nonneg
    intro a ha
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp ha
    exact hl.1 z.1

/-- One truncated distance from every terminal. The same coordinates
satisfy the vertex and oriented edge inequalities on every component,
including components disconnected from a given terminal. -/
theorem exists_terminal_distances (hl : Admissible G l) :
    ∃ d : Terminal n m → Fin G.nV → ℝ,
      (∀ i v, 0≤d i v) ∧ (∀ i v, d i v≤2) ∧
      (∀ i, d i (G.terminal i)=0) ∧ (∀ i j, (dist i j:ℝ)≤d i (G.terminal j)) ∧
      (∀ i e, |d i (G.edge e).1-d i (G.edge e).2|≤l e) ∧
      (∀ i j v, (dist i j:ℝ)≤d i v+d j v) ∧
      ∀ i j e, (dist i j:ℝ)≤d i (G.edge e).1+l e+d j (G.edge e).2 := by
  let d (i : Terminal n m) (u : Fin G.nV) := sInf (walkPrices l i u)
  have nonneg (i u) : 0≤d i u := le_csInf (capped_nonempty i u) (capped_nonneg hl i u)
  have floor (i u) : BddBelow (walkPrices l i u) := ⟨0,capped_nonneg hl i u⟩
  have cap (i u) : d i u≤2 := csInf_le (floor i u) (Or.inl rfl)
  have by_walk (i u xs) (h : G.WalksTo u xs (G.terminal i)) : d i u≤(xs.map fun z => l z.1).sum :=
    csInf_le (floor i u) (Or.inr ⟨xs,h,rfl⟩)
  have root (i) : d i (G.terminal i)=0 := le_antisymm (by simpa using by_walk i _ [] rfl) (nonneg ..)
  have atMost (i j : Terminal n m) : (dist i j:ℝ)≤2 := by
    cases i <;> cases j <;> simp only [dist] <;> (try split_ifs) <;> norm_num
  have sym (i j : Terminal n m) : dist i j=dist j i := by cases i <;> cases j <;> simp [dist,eq_comm]
  have pinned (i j) : (dist i j:ℝ)≤d i (G.terminal j) := by
    apply le_csInf (capped_nonempty ..)
    rintro _ (rfl|⟨xs,hw,rfl⟩)
    · exact atMost .. 
    · rw [sym i j]; exact admissible_walk_bound hl j i xs hw
  have edge (i e u v) (h : G.Joins e u v) : d i u-d i v≤l e := by
    suffices d i u-l e ≤ d i v by linarith only [this]
    apply le_csInf (capped_nonempty ..)
    rintro _ (rfl|⟨xs,hw,rfl⟩)
    · linarith only [cap i u,hl.1 e]
    · have p := by_walk i u ((e,v)::xs) ⟨h,hw⟩
      simp only [List.map_cons,List.sum_cons] at p
      linarith only [p]
  have lip (i e) : |d i (G.edge e).1-d i (G.edge e).2|≤l e := by
    have h : G.Joins e (G.edge e).1 (G.edge e).2 := Or.inl rfl
    exact abs_le.mpr ⟨by linarith only [edge i e _ _ h.symm],edge i e _ _ h⟩
  have cross (i j v) : (dist i j:ℝ)≤d i v+d j v := by
    suffices (dist i j:ℝ)-d j v≤d i v by linarith only [this]
    apply le_csInf (capped_nonempty ..)
    rintro _ (rfl|⟨xs,hw,rfl⟩)
    · linarith only [atMost i j,nonneg j v]
    · have side := potential_bound l (d j) (fun e u v h => edge j e v u h.symm) xs hw
      have term := pinned j i
      rw [sym j i] at term
      linarith only [term,side]
  refine ⟨d,nonneg,cap,root,pinned,lip,cross,?_⟩
  intro i j e
  have h : G.Joins e (G.edge e).1 (G.edge e).2 := Or.inl rfl
  linarith only [cross i j (G.edge e).1,edge j e _ _ h]

end
end Multiflow.DoubleClique

import Multiflow.Existence.Splitting.MetricThreeSplitDuality
import Multiflow.Existence.Splitting.MetricThreeSplitTurns

namespace Multiflow.MetricThreeSplit
open DoubleClique
noncomputable section
variable {n m : ℕ} {G : Network n m} {l : Fin G.nE → ℝ}

private def walkPrices (l : Fin G.nE → ℝ) (i : Terminal n m) (u : Fin G.nV) : Set ℝ :=
  {a | a=1 ∨ ∃ xs : List (Fin G.nE × Fin G.nV), G.WalksTo u xs (G.terminal i) ∧ a=(xs.map fun z => l z.1).sum}

private theorem capped_nonempty (i : Terminal n m) (u : Fin G.nV) : (walkPrices l i u).Nonempty :=
  ⟨1,Or.inl rfl⟩

private theorem capped_nonneg (R : Reward (Terminal n m)) (hl : PriceFeasible R.pay G l) (i : Terminal n m) (u : Fin G.nV) :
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
theorem exists_terminal_distances (R : Reward (Terminal n m)) (hl : PriceFeasible R.pay G l) :
    ∃ d : Terminal n m → Fin G.nV → ℝ,
      (∀ i v, 0≤d i v) ∧ (∀ i v, d i v≤1) ∧
      (∀ i, d i (G.terminal i)=0) ∧ (∀ i j, (R.pay i j)≤d i (G.terminal j)) ∧
      (∀ i e, |d i (G.edge e).1-d i (G.edge e).2|≤l e) ∧
      (∀ i j v, (R.pay i j)≤d i v+d j v) ∧
      ∀ i j e, (R.pay i j)≤d i (G.edge e).1+l e+d j (G.edge e).2 := by
  let d (i : Terminal n m) (u : Fin G.nV) := sInf (walkPrices l i u)
  have nonneg (i u) : 0≤d i u := le_csInf (capped_nonempty i u) (capped_nonneg R hl i u)
  have floor (i u) : BddBelow (walkPrices l i u) := ⟨0,capped_nonneg R hl i u⟩
  have cap (i u) : d i u≤1 := csInf_le (floor i u) (Or.inl rfl)
  have by_walk (i u xs) (h : G.WalksTo u xs (G.terminal i)) : d i u≤(xs.map fun z => l z.1).sum :=
    csInf_le (floor i u) (Or.inr ⟨xs,h,rfl⟩)
  have root (i) : d i (G.terminal i)=0 := le_antisymm (by simpa using by_walk i _ [] rfl) (nonneg ..)
  have atMost := R.bounded
  have sym := R.symm
  have pinned (i j) : (R.pay i j)≤d i (G.terminal j) := by
    apply le_csInf (capped_nonempty ..)
    rintro _ (rfl|⟨xs,hw,rfl⟩)
    · exact atMost .. 
    · rw [sym i j]; exact walk_price R.self hl j i xs hw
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
  have cross (i j v) : (R.pay i j)≤d i v+d j v := by
    suffices (R.pay i j)-d j v≤d i v by linarith only [this]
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
end Multiflow.MetricThreeSplit

import Multiflow.Existence.Reassembly.DoubleCliquePortGeometryRecovery

/-! Every full physical terminal arm supplies either a same-color geodesic
crossing or the private owner arm of a pure midpoint. -/
namespace Multiflow.DoubleClique.Island.PortGeometry

variable {n m : ℕ} {G : Network n m}

private theorem positive_use (F : Stock G) (e : Fin G.nE) (pos : 0 < load F e) :
    ∃ (r : Route G) (w : ℝ), (r,w) ∈ F ∧ 0 < w ∧ r.uses e = true := by
  induction F with
  | nil => simp [load] at pos
  | cons z tail ih =>
    change 0 < (if z.1.uses e then z.2 else 0) + load tail e at pos
    by_cases ht : 0 < load tail e
    · obtain ⟨r,w,h,p,q⟩ := ih ht
      exact ⟨r,w,List.mem_cons_of_mem _ h,p,q⟩
    by_cases used : z.1.uses e = true
    · exact ⟨z.1,z.2,by simp,by simp only [used,if_true] at pos; linarith,used⟩
    · simp [used] at pos
      contradiction

private theorem walk_cat {u v w : Fin G.nV} {xs ys : PhysicalSteps G}
    (h : G.WalksTo u xs v) (j : G.WalksTo v ys w) : G.WalksTo u (xs ++ ys) w := by
  induction xs generalizing u with
  | nil => exact h ▸ j
  | cons z zs ih => exact ⟨h.1,ih h.2⟩

/-- The statement is symmetric in the physical orientation of the supply
edge. In the first alternative the crossing points out from the island. -/
theorem arm_crossing_or_pure_owner (c : Fin G.nE → ℕ) (dual : PinnedDuality G)
    {F : Stock G} (opt : Optimal G c F) {e u} (t : Terminal n m)
    (adj : G.Joins e u (G.terminal t)) (core : ∀ f ∈ minimizers G c, CoreSite (f.val u))
    (priced : 0 < cutLength c e) (traffic : 0 < load F e) :
    (∃ s z, Crossing c (terminalBlue t) e u (G.terminal t) s z) ∨
    (∃ (a : Fin n) (d : Fin m), (∀ f ∈ minimizers G c, f.val u = .midpoint a d) ∧
      owner (terminalBlue t) a d = t) := by
  obtain ⟨r,w,mem,pos,used⟩ := positive_use F e traffic
  obtain ⟨pre,post,x,y,shape,first,edge,last⟩ :=
    factor_used_edge r.steps r.walksTo (List.contains_iff_mem.mp used)
  have orient : (x = u ∧ y = G.terminal t) ∨ (x = G.terminal t ∧ y = u) := by
    rcases adj with h|h <;> rcases edge with k|k <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj (h.symm.trans k) <;> simp
  have one : G.WalksTo x [(e,y)] y := ⟨edge,rfl⟩
  have xordinary : x = G.terminal r.src ∨ CutParity.Ordinary G x := by
    by_cases nil : pre = []
    · subst pre; exact Or.inl first.symm
    · exact Or.inr (ordinary_interior r shape nil first)
  have yordinary : y = G.terminal r.dst ∨ CutParity.Ordinary G y := by
    cases post with
    | nil => exact Or.inl last
    | cons z zs =>
      apply Or.inr
      apply ordinary_interior r (pre := pre ++ [(e,y)]) (post := zs) (z := z)
        (by simpa [List.append_assoc] using shape) (by simp)
      exact walk_cat first one
  have actual : r.src = t ∨ r.dst = t := by
    rcases orient with ⟨_,ey⟩|⟨ex,_⟩
    · rcases yordinary with eq|ord
      · exact Or.inr (G.terminal_injective (eq.symm.trans ey))
      · exact (ord t ey).elim
    · rcases xordinary with eq|ord
      · exact Or.inl (G.terminal_injective (eq.symm.trans ex))
      · exact (ord t ex).elim
  rcases pair_cases r with same | ⟨a,d,pair⟩
  · have find := crossing_of_positive_route c dual opt mem pos same priced pre post shape first edge last
    have col : terminalBlue r.src = terminalBlue t := by
      rcases actual with eq|eq
      · rw [eq]
      · exact find.destinationColor.symm.trans (congrArg terminalBlue eq)
    rw [col] at find
    left
    rcases orient with ⟨ex,ey⟩|⟨ex,ey⟩ <;> rw [ex,ey] at find
    · exact ⟨_,_,find⟩
    · exact ⟨_,_,find.reverse⟩
  · have idX := seam_price_of_positive c dual opt mem pos pre [] ((e,y)::post) (by simpa using shape)
      first rfl (show G.WalksTo x ((e,y)::post) (G.terminal r.dst) from ⟨edge,last⟩)
    have idY := seam_price_of_positive c dual opt mem pos (pre ++ [(e,y)]) [] post
      (by simpa [List.append_assoc] using shape) (walk_cat first one) rfl last
    have eq : rootHeight c r.src u + rootHeight c r.dst u = cutScale G c * dist r.src r.dst := by
      rcases orient with ⟨ex,_⟩|⟨_,ey⟩
      · simpa [ex,cutWalkLength] using idX
      · simpa [ey,cutWalkLength] using idY
    refine Or.inr ⟨a,d,cross_visit_pure c ?_ core,?_⟩
    · rcases pair with ⟨s,q⟩|⟨s,q⟩ <;> simpa [s,q,dist,Nat.add_comm] using eq
    · rcases pair with ⟨s,q⟩|⟨s,q⟩ <;> rcases actual with tEq|tEq <;>
        rw [← tEq] <;> simp [s,q,owner,terminalBlue]

/-- Each copied physical port has either a crossing witness for its
effective color, or is the private owner arm at a pure midpoint. The
exception applies only when the outside endpoint is that exact terminal. -/
theorem physical_port_witness (c : Fin G.nE → ℕ) (dual : PinnedDuality G)
    {F : Stock G} (opt : Optimal G c F) (base : Fin G.nV) {e u v}
    (adj : G.Joins e u v) (hu : u ∈ CutParity.zeroComponent G c base)
    (hv : v ∉ CutParity.zeroComponent G c base)
    (core : ∀ x, CutParity.Ordinary G x → ∀ f ∈ minimizers G c, CoreSite (f.val x))
    (traffic : 0 < load F e) (copy : Bool)
    (shares : pricedSleeve c e = true → 0 < tagColorLoad F e (fun p => terminalBlue p.src) (!copy)) :
    let b := actualColor G v copy
    (∃ s t, Crossing c b e u v s t) ∨ (∃ (a : Fin n) (d : Fin m),
      (∀ f ∈ minimizers G c, f.val base = .midpoint a d) ∧ v = G.terminal (owner b a d)) := by
  classical
  have ou := CutParity.zeroComponent_ordinary G c hu
  have hp := boundary_positive c dual adj hu hv (core _ ou)
  dsimp only
  by_cases ov : CutParity.Ordinary G v
  · rw [actualColor_ordinary ov]
    let ordinary := fun j : Fin G.nE =>
      CutParity.Ordinary G (G.edge j).1 ∧ CutParity.Ordinary G (G.edge j).2
    have oe : ordinary e := by rcases adj with h|h <;> simp [ordinary,h,ou,ov]
    have sp : pricedSleeve c e = true := by exact decide_eq_true ⟨hp,oe⟩
    apply Or.inl
    exact sleeve_crossing_of_load c dual ordinary
      (fun f hf j h => ⟨core _ h.1 f hf,core _ h.2 f hf⟩) opt oe hp adj (shares sp)
  · unfold CutParity.Ordinary at ov
    push_neg at ov
    obtain ⟨t,rfl⟩ := ov
    rw [actualColor_terminal]
    rcases arm_crossing_or_pure_owner c dual opt t adj (core _ ou) hp traffic with cross|⟨a,d,pure,owns⟩
    · exact Or.inl cross
    · exact Or.inr ⟨a,d,fun f hf => (CutParity.zeroComponent_constant G c hu f hf).trans (pure f hf),
        congrArg G.terminal owns.symm⟩

end Multiflow.DoubleClique.Island.PortGeometry

import Multiflow.Existence.Bridges.DoubleCliqueBridgeShoreRounding

/-! If both open shores can be rounded independently, their actual
half-grid stocks sew with no bridge traffic. Their objective lower bound
uses the pasted dual pin on the original network with the bridge removed. -/
namespace Multiflow.DoubleClique.Island
noncomputable section
open scoped Classical
variable {n m : ℕ} {G : Network n m}

private def pasted (side : Fin G.nV → Bool) (f g : Pinned G) : Pinned G :=
  ⟨fun x => if side x then g.val x else f.val x,
    fun t => by simp [f.property,g.property]⟩

theorem shore_edge_account (stock : Fin G.nE → ℕ) (nd : NoSleeves.NoDirect stock) (e : Fin G.nE)
    (side : Fin G.nV → Bool) (closed : ∀ j, j ≠ e → IsOrdinaryEdge G j →
      side (G.edge j).1 = side (G.edge j).2) (f g : Pinned G) (j : Fin G.nE) :
    let c := shoreCapacity G stock e side
    c false j + c true j = (if j=e then 0 else stock j) ∧
      lengthOf f.val j * (c false j : ℝ) + lengthOf g.val j * (c true j : ℝ) =
        lengthOf (pasted side f g).val j * ((if j=e then 0 else stock j : ℕ) : ℝ) := by
  classical
  by_cases hit : j=e
  · simp [shoreCapacity,hit]
  by_cases zeroCap : stock j = 0
  · simp [shoreCapacity, zeroCap]
  have fixed (x) (no : ¬ CutParity.Ordinary G x) : f.val x=g.val x := by
    change ¬ ∀ r, x ≠ G.terminal r at no
    push_neg at no
    obtain ⟨r,rfl⟩ := no
    exact (f.property r).trans (g.property r).symm
  have base : CutParity.Ordinary G (G.edge j).1 ∨ CutParity.Ordinary G (G.edge j).2 := by
    by_contra! both
    change (¬ ∀ r, (G.edge j).1 ≠ G.terminal r) ∧ (¬ ∀ r, (G.edge j).2 ≠ G.terminal r) at both
    push_neg at both
    obtain ⟨⟨r,hr⟩,⟨t,ht⟩⟩ := both
    have zero := nd j r t (Or.inl (Prod.ext hr ht))
    exact zeroCap zero
  obtain ⟨b,hb,existsOrd⟩ : ∃ b : Bool,
      (∀ x, CutParity.Ordinary G x → ((G.edge j).1=x ∨ (G.edge j).2=x) → side x=b) ∧
        (∃ x, CutParity.Ordinary G x ∧ ((G.edge j).1=x ∨ (G.edge j).2=x)) := by
    rcases base with l|r
    · refine ⟨side (G.edge j).1,?_,_,l,Or.inl rfl⟩
      intro x ox inc
      rcases inc with h|h
      · exact congrArg side h.symm
      · subst x
        exact (closed j hit ⟨l,ox⟩).symm
    · refine ⟨side (G.edge j).2,?_,_,r,Or.inr rfl⟩
      intro x ox inc
      rcases inc with h|h
      · subst x
        exact closed j hit ⟨ox,r⟩
      · exact congrArg side h.symm
  have cap (a : Bool) : shoreCapacity G stock e side a j = if a=b then stock j else 0 := by
    unfold shoreCapacity
    by_cases same : a=b
    · subst a
      obtain ⟨x,ox,inc⟩ := existsOrd
      simp [hit,show ∃ x, CutParity.Ordinary G x ∧ side x=b ∧
        ((G.edge j).1=x ∨ (G.edge j).2=x) from ⟨x,ox,hb x ox inc,inc⟩]
    · have no : ¬ ∃ x, CutParity.Ordinary G x ∧ side x=a ∧
          ((G.edge j).1=x ∨ (G.edge j).2=x) := by
        rintro ⟨x,ox,hx,inc⟩
        exact same (hx.symm.trans (hb x ox inc))
      simp [same,no]
  have atEnd (x) (hx : (G.edge j).1=x ∨ (G.edge j).2=x) :
      (pasted side f g).val x = if b then g.val x else f.val x := by
    by_cases ox : CutParity.Ordinary G x
    · simp [pasted,hb x ox hx]
    · simp [pasted,fixed x ox]
  have l := atEnd _ (Or.inl rfl)
  have r := atEnd _ (Or.inr rfl)
  dsimp only
  rw [cap,cap]
  unfold lengthOf
  rw [l,r]
  cases b <;> simp [hit]

private theorem edge_account (B : UniqueCenterFailure n m) (e : Fin B.G.nE)
    (side : Fin B.G.nV → Bool) (closed : ∀ j, j ≠ e → IsOrdinaryEdge B.G j →
      side (B.G.edge j).1 = side (B.G.edge j).2) (f g : Pinned B.G) (j : Fin B.G.nE) :
    let c := shoreCapacity B.G B.c e side
    c false j + c true j = (if j=e then 0 else B.c j) ∧
      lengthOf f.val j * (c false j : ℝ) + lengthOf g.val j * (c true j : ℝ) =
        lengthOf (pasted side f g).val j * ((if j=e then 0 else B.c j : ℕ) : ℝ) :=
  shore_edge_account B.c B.noDirect e side closed f g j

/-- The parent is the capacity-minimal obstruction. This theorem rules
out two independently half-routable shores, including mixed shores. -/
theorem UniqueCenterFailure.not_both_bridge_grids (B : UniqueCenterFailure n m) (dual : PinnedDuality B.G)
    (e : Fin B.G.nE) (ord : IsOrdinaryEdge B.G e) (side : Fin B.G.nV → Bool)
    (sep : side (B.G.edge e).1 ≠ side (B.G.edge e).2)
    (closed : ∀ j, j ≠ e → IsOrdinaryEdge B.G j → side (B.G.edge j).1=side (B.G.edge j).2)
    (halves : ∀ b : Bool, GridOpt B.G (shoreCapacity B.G B.c e side b) 2) : False := by
  classical
  let c := shoreCapacity B.G B.c e side
  obtain ⟨L,lo,lg⟩ := halves false
  obtain ⟨R,ro,rg⟩ := halves true
  obtain ⟨H,f,hn,hc,he⟩ := dual (fun j => (c false j : ℝ)) (fun _ => Nat.cast_nonneg _)
  obtain ⟨K,g,kn,kc,ke⟩ := dual (fun j => (c true j : ℝ)) (fun _ => Nat.cast_nonneg _)
  have hcost : pinnedCost (c false) f ≤ value L := he.symm.le.trans (lo.2 H ⟨hn,hc⟩)
  have kcost : pinnedCost (c true) g ≤ value R := ke.symm.le.trans (ro.2 K ⟨kn,kc⟩)
  have account := edge_account B e side closed f g
  let cap (j : Fin B.G.nE) : ℕ := if j=e then 0 else B.c j
  have cost : pinnedCost (c false) f + pinnedCost (c true) g = pinnedCost cap (pasted side f g) := by
    unfold pinnedCost dualCost
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => (account j).2)
  obtain ⟨F,valid,sat,empty⟩ := B.empty_bridge dual e ord side sep closed
  have reduced : Feasible B.G cap F := by
    refine ⟨valid.1,fun j => ?_⟩
    by_cases jh : j=e
    · subst j
      simp [cap,empty]
    · simpa [cap,jh] using valid.2 j
  have lower := weakDuality (pinned_admissible (pasted side f g).val (pasted side f g).property) reduced
  change value F ≤ pinnedCost cap (pasted side f g) at lower
  have ready : Feasible B.G B.c (L++R) := by
    refine ⟨fun a ha => (List.mem_append.mp ha).elim (lo.1.1 a) (ro.1.1 a),fun j => ?_⟩
    have up := add_le_add (lo.1.2 j) (ro.1.2 j)
    have natBound : c false j + c true j ≤ B.c j := by
      rw [(account j).1]
      split <;> simp
    have bound : (c false j : ℝ) + c true j ≤ B.c j := by exact_mod_cast natBound
    simpa [load] using up.trans bound
  apply B.bad
  refine ⟨L++R,⟨ready,fun T ht => (value_le_ceiling ht).trans ?_⟩,?_⟩
  · rw [← (ceiling_iff_saturated valid).mpr sat]
    simpa [value] using lower.trans (cost ▸ add_le_add hcost kcost)
  · intro a ha
    exact (List.mem_append.mp ha).elim (lg a) (rg a)

end
end Multiflow.DoubleClique.Island

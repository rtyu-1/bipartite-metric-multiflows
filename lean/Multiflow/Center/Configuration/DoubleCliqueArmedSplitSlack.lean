import Multiflow.Center.Configuration.DoubleCliqueArmedCenter

/-! Equality in the three-child bound forces all three prices to vanish
on each exterior ordinary edge. Each edge uses its own saturated stock. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.CenterSplit
noncomputable section
open scoped Classical
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

private theorem paid_after_rebate (D : FourFork G c v) (e : Fin G.nE) (f : Pinned G) :
    (∑ j, ((c j : ℝ) - (if j = e then 1/2 else 0)) * toll (ports D) f.val j) =
      outsideCharge D f - toll (ports D) f.val e / 2 := by
  simp only [sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,
    if_true]
  change outsideCharge D f - 1/2 * _ = _
  ring

/-- A common equality of the three child costs forces equality of both
endpoint labels in each exterior potential on every ordinary edge
outside the four-port star. -/
theorem flat_exterior_of_equality (B : CenterCase n m centerOrigin) {x : Fin B.G.nV}
    (D : FourFork B.G B.c x) (dual : PinnedDuality B.G)
    (f : Pinned (D.permuted (Equiv.refl _)).network) (g : Pinned (D.permuted uncross).network)
    (h : Pinned (D.permuted outsidePair).network)
    (eq : 3 * terminalCeiling B.G B.c =
      pinnedCost (D.permuted (Equiv.refl _)).capacity f +
      pinnedCost (D.permuted uncross).capacity g + pinnedCost (D.permuted outsidePair).capacity h + 4)
    (e : Fin B.G.nE) (ord : IsOrdinaryEdge B.G e) (off : e ∉ D.armSet) :
    let a := (B.G.edge e).1
    let b := (B.G.edge e).2
    (extension D _ f).val a = (extension D _ f).val b ∧
    (extension D _ g).val a = (extension D _ g).val b ∧
    (extension D _ h).val a = (extension D _ h).val b := by
  obtain ⟨F,feas,sat,slack⟩ := B.half_slack_on_edge dual e ord
  let w (j : Fin B.G.nE) : ℝ := (B.c j : ℝ) - (if j = e then 1/2 else 0)
  have cap (j) : load F j ≤ w j := by
    by_cases he : j = e
    · subst j
      norm_num [w,B.one]
      linarith only [slack]
    · simpa [w,he] using feas.2 j
  have loads (i : Fin 4) : load F ((ports D).edge i) ≤ 1 := by
    simpa [B.one] using feas.2 ((ports D).edge i)
  let A := extension D _ f
  let C := extension D _ g
  let E := extension D _ h
  have row := raw_three_split_real (ports D) w (covers_ports D B.one)
    (fun t => (D.ordinary t).symm) F feas.1 cap 1 loads A.val C.val E.val A.property C.property E.property
  change 6 * value F ≤ (∑ j, w j * toll (ports D) A.val j) +
    (∑ j, w j * toll (ports D) C.val j) + (∑ j, w j * toll (ports D) E.val j) +
    1 * SplitMetric.limit (atPorts D A) (atPorts D C) (atPorts D E) at row
  dsimp only [w] at row
  rw [paid_after_rebate,paid_after_rebate,paid_after_rebate,one_mul,
    (ceiling_iff_saturated feas).mpr sat] at row
  dsimp only [A,C,E] at row
  rw [limit_eq] at row
  have total : toll (ports D) A.val e + toll (ports D) C.val e + toll (ports D) E.val e ≤ 0 := by
    dsimp only [A,C,E]
    linarith only [row,eq,charge_eq D _ f,charge_eq D _ g,charge_eq D _ h]
  have away := mt (range_ports D e).mp off
  simp only [toll,if_neg away,SplitMetric.d] at total
  have zero : siteDist (A.val (B.G.edge e).1) (A.val (B.G.edge e).2) +
    siteDist (C.val (B.G.edge e).1) (C.val (B.G.edge e).2) +
    siteDist (E.val (B.G.edge e).1) (E.val (B.G.edge e).2) ≤ 0 := by exact_mod_cast total
  change A.val (B.G.edge e).1 = A.val (B.G.edge e).2 ∧
    C.val (B.G.edge e).1 = C.val (B.G.edge e).2 ∧ E.val (B.G.edge e).1 = E.val (B.G.edge e).2
  repeat' apply And.intro
  all_goals apply (siteDist_eq_zero _ _).mp; omega

end
end Multiflow.DoubleClique.Island.CenterSplit
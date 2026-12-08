import Multiflow.Center.Configuration.DoubleCliqueArmedSplitConnection

/-! If the four ports belong to separate ordinary exterior components,
each component can be substituted on its own. The integral gap pays
for its only arm at the recentered vertex. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.CenterSplit
noncomputable section
open scoped Classical
open Finset
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

private abbrev Reach (D : FourFork G c v) := Relation.ReflTransGen (ExteriorLink D)

private theorem reach_symm (D : FourFork G c v) {x y} (h : Reach D x y) : Reach D y x := by
  induction h with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨e,ord,away,h⟩ := step
    have back : ExteriorLink D _ _ := ⟨e,ord,away,h.elim Or.inr Or.inl⟩
    exact (Relation.ReflTransGen.single back).trans ih

private def branchTag (D : FourFork G c v) (x : Fin G.nV) : FourPorts :=
  if h : ∃ i, Reach D (D.neighbor i) x then h.choose else (0,false)

private theorem tag_of_reach (D : FourFork G c v)
    (sep : ∀ i j : FourPorts, i ≠ j → ¬Reach D (D.neighbor i) (D.neighbor j))
    {i x} (h : Reach D (D.neighbor i) x) : branchTag D x = i := by
  have ex : ∃ j, Reach D (D.neighbor j) x := ⟨i,h⟩
  rw [branchTag,dif_pos ex]
  by_contra ne
  exact sep _ _ ne (ex.choose_spec.trans (reach_symm D h))

private theorem tag_eq (D : FourFork G c v)
    (sep : ∀ i j : FourPorts, i ≠ j → ¬Reach D (D.neighbor i) (D.neighbor j))
    {x y} (h : ExteriorLink D x y) : branchTag D x = branchTag D y := by
  have walk : Reach D x y := .single h
  by_cases ex : ∃ i, Reach D (D.neighbor i) x
  · obtain ⟨i,hi⟩ := ex
    rw [tag_of_reach D sep hi,tag_of_reach D sep (hi.trans walk)]
  · have ey : ¬ ∃ i, Reach D (D.neighbor i) y := fun ⟨i,hi⟩ => ex ⟨i,hi.trans (reach_symm D walk)⟩
    simp only [branchTag,dif_neg ex,dif_neg ey]

private def branchPin (D : FourFork G c v) (b f : Pinned G) (i : FourPorts) : Pinned G :=
  ⟨fun w => if i = branchTag D w then f.val w else b.val w, fun t => by simp [f.property,b.property]⟩

private theorem common_edge_owner (D : FourFork G c v)
    (sep : ∀ i j : FourPorts, i ≠ j → ¬Reach D (D.neighbor i) (D.neighbor j))
    (b f : Pinned G) (e : Fin G.nE) (away : e ∉ D.armSet) :
    ∃ i : FourPorts, ∀ j, lengthOf (branchPin D b f j).val e =
      if j = i then lengthOf f.val e else lengthOf b.val e := by
  let x := (G.edge e).1
  let y := (G.edge e).2
  have fix (w) (h : ¬CutParity.Ordinary G w) : f.val w = b.val w := by
    change ¬ ∀ t, w ≠ G.terminal t at h
    push_neg at h
    obtain ⟨t,rfl⟩ := h
    rw [f.property,b.property]
  have own : ∃ i, (branchTag D x = i ∨ f.val x = b.val x) ∧ (branchTag D y = i ∨ f.val y = b.val y) := by
    by_cases hx : CutParity.Ordinary G x
    · by_cases hy : CutParity.Ordinary G y
      · exact ⟨branchTag D y,Or.inl (tag_eq D sep ⟨e,⟨hx,hy⟩,away,Or.inl (Prod.eta _).symm⟩),Or.inl rfl⟩
      · exact ⟨branchTag D x,Or.inl rfl,Or.inr (fix _ hy)⟩
    · exact ⟨branchTag D y,Or.inr (fix _ hx),Or.inl rfl⟩
  obtain ⟨i,hx,hy⟩ := own
  have pick (w) (hw : branchTag D w = i ∨ f.val w = b.val w) (j) :
      (branchPin D b f j).val w = if j = i then f.val w else b.val w := by
    rcases hw with same|fixed
    · simp only [branchPin,same]
    · simp only [branchPin,fixed,ite_self]
  refine ⟨i,fun j => ?_⟩
  unfold lengthOf
  change (siteDist ((branchPin D b f j).val x) ((branchPin D b f j).val y) : ℝ) / 2 = _
  rw [pick x hx,pick y hy]
  split <;> rfl

/-- Exterior price is bounded below by the canonical center pin when
the four physical neighbors lie in separate ordinary components. -/
theorem outside_ge_of_separate (B : CenterCase n m centerOrigin) {v : Fin B.G.nV}
    (D : FourFork B.G B.c v)
    (separate : ∀ i j : FourPorts, i ≠ j →
      ¬Relation.ReflTransGen (ExteriorLink D) (D.neighbor i) (D.neighbor j))
    (f : Pinned B.G) : D.exteriorScore (SaturatedCenter.pin B.G) ≤ D.exteriorScore f := by
  let b := SaturatedCenter.pin B.G
  let g := D.atSite f .center
  let mix := branchPin D b g
  have base : b.val v = .center := SaturatedCenter.pin_ordinary D.ordinary
  have recentered (j) : (mix j).val v = .center := by simp [mix,branchPin,g,base]
  have atPort (i : FourPorts) : branchTag D (D.neighbor i) = i := tag_of_reach D separate .refl
  have arm (j : FourPorts) : D.starScore (mix j) ≤ D.starScore b + 1 := by
    calc
      _ ≤ ∑ i : FourPorts, (lengthOf b.val (D.arm i) + if i = j then 1 else 0) := by
        apply sum_le_sum
        intro i _
        by_cases eq : i = j
        · subst i
          rw [if_pos rfl]
          have small := D.center_arm_le (mix j) j
          rw [D.atSite_arm,← recentered j,← D.length_arm] at small
          have nn : 0 ≤ lengthOf b.val (D.arm j) := by unfold lengthOf; positivity
          linarith
        · rw [if_neg eq,add_zero,D.length_arm,D.length_arm,recentered,base]
          have fixed : (mix j).val (D.neighbor i) = b.val (D.neighbor i) := by
            simp [mix,branchPin,atPort,Ne.symm eq]
          rw [fixed]
      _ = _ := by simp [FourFork.starScore,sum_add_distrib]
  obtain ⟨F,valid,sat⟩ := B.saturated
  have top : pinnedCost B.c b = terminalCeiling B.G B.c := (SaturatedCenter.pin_minimum F valid sat).2
  have each (j) : 0 ≤ D.exteriorScore (mix j) - D.exteriorScore b := by
    by_cases eq : mix j = b
    · rw [eq,sub_self]
    · have gap := B.price_gap (mix j) eq
      rw [← top,D.oldPrice_eq,D.oldPrice_eq] at gap
      linarith [arm j]
  have sum_nonneg' := sum_nonneg (s := (univ : Finset FourPorts)) (fun j _ => each j)
  have account : (∑ j, (D.exteriorScore (mix j) - D.exteriorScore b)) =
      D.exteriorScore g - D.exteriorScore b := by
    simp only [FourFork.exteriorScore,← sum_sub_distrib]
    rw [sum_comm]
    apply sum_congr rfl
    intro e he
    obtain ⟨i,own⟩ := common_edge_owner D separate b g e (mem_sdiff.mp he).2
    calc
      _ = ∑ j : FourPorts, if j = i then lengthOf g.val e * (B.c e : ℝ) - lengthOf b.val e * (B.c e : ℝ) else 0 := by
        apply sum_congr rfl
        intro j _
        change lengthOf (branchPin D b g j).val e * _ - _ = _
        rw [own]
        split <;> simp_all
      _ = _ := by simp
  rw [account] at sum_nonneg'
  exact (sub_nonneg.mp sum_nonneg').trans_eq (D.exterior_unchanged f .center)

end
end Multiflow.DoubleClique.Island.CenterSplit


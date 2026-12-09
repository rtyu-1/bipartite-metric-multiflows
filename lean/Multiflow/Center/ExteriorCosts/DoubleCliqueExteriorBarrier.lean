import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorPropagation

/-! Two distinct canonical barriers cannot nominate the same opposite-color
terminal. This removes the repeated-opposite pattern on arbitrary root sets. -/
namespace Multiflow.DoubleClique.Island.ExteriorPrice
open SingleArm SitePrice
variable {n m : ℕ}

def barrier (s : Terminal n m) (x : Site n m) (i : Fin 3) : Row n m :=
  fun j => if i = j then natural s else x

abbrev barrierRow (s t : Terminal n m) (i : Fin 3) : Row n m := barrier s (natural t) i

private theorem natural_join (s : Terminal n m) (u : Site n m) : join (natural s) u = natural s := by cases s <;> rfl

private theorem barrier_join (s t : Terminal n m) (i j : Fin 3) :
    pairRows join (barrierRow s t i) (barrierRow s t j) = barrierRow s t i := by
  funext k
  by_cases h : i = k <;> simp [pairRows,barrierRow,barrier,h,natural_join]

private theorem barrier_chord (s : Terminal n m) (x : Site n m) (i : Fin 3) :
    chords (pairing i) (fill s (barrier s x i)) = 0 := by
  have xx := (siteDist_eq_zero x x).mpr rfl
  fin_cases i <;> simp [chords,pairing,fill,barrier,xx,CenterSplit.uncross,CenterSplit.outsidePair,
    Equiv.swap_apply_def,Fin.sum_univ_two,natural_self]

/-- Every nomination in a canonical split row is at doubled distance at
least two from its own terminal. In particular, it cannot be that terminal
or a midpoint incident with it. -/
theorem Table.barrier_distance {s : Terminal n m} {W : Fin 3 → Row n m} {F : Row n m → ℤ}
    (T : Table s W F) (i : Fin 3) (x : Site n m) (wi : W i = barrier s x i) :
    2 ≤ siteDist x (natural s) := by
  have xx := (siteDist_eq_zero x x).mpr rfl
  have geom : ExteriorPrice.star (fill s (barrier s x i)) x = 2 * siteDist x (natural s) := by
    fin_cases i <;> simp [ExteriorPrice.star,fill,barrier,xx,Fintype.sum_prod_type,Fin.sum_univ_two,Fintype.sum_bool] <;> omega
  have lower := (T.seed_filter i).2.2.1 x
  rw [wi,barrier_chord,geom] at lower
  omega

private theorem corridor {s t : Terminal n m} (cross : dist s t = 1) :
    ∃ z : Site n m, meet (natural s) (natural t) = z ∧ meet (natural t) (natural s) = z ∧
      central z = false ∧ siteDist z (natural s) = 1 ∧ siteDist z (natural t) = 1 := by
  cases s with
  | inl a =>
    cases t with
    | inl b => simp [dist] at cross; split at cross <;> contradiction
    | inr b => exact ⟨.midpoint a b,rfl,rfl,rfl,by simp [natural,siteDist,leftPrice],by simp [natural,siteDist,rightPrice]⟩
  | inr b =>
    cases t with
    | inl a => exact ⟨.midpoint a b,rfl,rfl,rfl,by simp [natural,siteDist,rightPrice],by simp [natural,siteDist,leftPrice]⟩
    | inr a => simp [dist] at cross; split at cross <;> contradiction

theorem Table.distinct_opposite {s t : Terminal n m} {W : Fin 3 → Row n m} {F : Row n m → ℤ}
    (T : Table s W F) (i j : Fin 3) (ne : i ≠ j) (cross : dist s t = 1)
    (wi : W i = barrierRow s t i) (wj : W j = barrierRow s t j) : False := by
  obtain ⟨z,st,ts,away,ds,dt⟩ := corridor cross
  let M := pairRows meet (barrierRow s t i) (barrierRow s t j)
  have zz := (siteDist_eq_zero z z).mpr rfl
  have geom : ExteriorPrice.star (fill s M) z = 2 := by
    fin_cases i <;> fin_cases j <;>
      simp_all [ExteriorPrice.star,fill,M,pairRows,barrierRow,barrier,Fintype.sum_prod_type,Fin.sum_univ_two,Fintype.sum_bool]
  have lower := T.star M z
  have off : centralExtension M z = false := by simp [centralExtension,away]
  have zero : 0 ≤ F M := by
    have rounded : localLower s M z ≤ roundUp (rowParity M) (localLower s M z) := by unfold roundUp; omega
    have bound := rounded.trans lower
    by_cases h : 6 < portSum (0,false) (fill s M) z <;> simp [localLower,h,off,geom] at bound <;> omega
  have hi := T.seed i
  have hj := T.seed j
  rw [wi,barrier_chord] at hi
  rw [wj,barrier_chord] at hj
  have joint := T.uncross (barrierRow s t i) (barrierRow s t j)
  rw [barrier_join,barrier_join] at joint
  change 2 * F M + _ + _ ≤ _ at joint
  omega

end Multiflow.DoubleClique.Island.ExteriorPrice

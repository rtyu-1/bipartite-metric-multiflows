import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorBarrier

/-! Two applications of exterior uncrossing exclude the BBB family directly.
The derivation is uniform in the two part sizes and in the color of the true arm. -/
namespace Multiflow.DoubleClique.Island.ExteriorPrice
open SingleArm SitePrice
open private corridor natural_join barrier_chord from Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorBarrier
variable {n m : ℕ}

private theorem wrong_color {s p q : Terminal n m} (sp : dist s p = 1)
    (sq : dist s q = 1) (pq : p ≠ q) :
    meet (natural p) (natural q) = .center ∧
    meet (natural p) (meet (natural s) (natural q)) = .center ∧
    join (meet (natural s) (natural q)) (natural p) = natural s := by
  have impossible {k} (x y : Fin k) : (if x = y then 0 else 2) ≠ (1:ℕ) := by split <;> decide
  cases s <;> cases p <;> cases q <;>
    simp_all [dist,impossible,natural,meet,join,eq_comm]

private theorem join_first (s p : Terminal n m) (i : Fin 3) (V : Row n m) :
    pairRows join (barrierRow s p i) V = barrierRow s p i := by
  funext k
  by_cases h : i = k <;> simp [pairRows,barrier,barrierRow,h,natural_join]

theorem Table.constant_root_lower {s : Terminal n m} {W : Fin 3 → Row n m} {F : Row n m → ℤ}
    (T : Table s W F) : 2 ≤ F (fun _ => natural s) := by
  let U : Row n m := fun _ => natural s
  have geo : ExteriorPrice.star (fill s U) (natural s) = 0 := by
    simp [ExteriorPrice.star,fill,U,Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_two,natural_self]
  have centralRoot : central (natural s) = false := by cases s <;> rfl
  have off : centralExtension U (natural s) = false := by simp [centralExtension,centralRoot]
  have floor : localLower s U (natural s) ≤ roundUp (rowParity U) (localLower s U (natural s)) := by unfold roundUp; omega
  have lower := floor.trans (T.star U (natural s))
  change 2 ≤ F U
  by_cases h : 6 < portSum (0,false) (fill s U) (natural s) <;> simp [localLower,h,off,geo] at lower <;> omega

/-- Three canonical sharp witnesses cannot all nominate terminals opposite
to the actual arm. Two uncrossings would force the constant-root row below
its noncentral lower bound. -/
theorem Table.no_three_opposite {s : Terminal n m} {W : Fin 3 → Row n m} {F : Row n m → ℤ}
    (T : Table s W F) (t : Fin 3 → Terminal n m) (cross : ∀ i, dist s (t i) = 1)
    (wi : ∀ i, W i = barrierRow s (t i) i) : False := by
  have diff : Function.Injective t := by
    intro i j e
    by_contra ne
    exact T.distinct_opposite i j ne (cross i) (wi i) (by simpa [e] using wi j)
  have info (i j : Fin 3) (ij : i ≠ j) := wrong_color (cross i) (cross j) (diff.ne ij)
  have info02 := info 0 2 (by decide)
  have info10 := info 1 0 (by decide)
  have info12 := info 1 2 (by decide)
  have comm (i : Fin 3) : meet (natural (t i)) (natural s) = meet (natural s) (natural (t i)) := by
    obtain ⟨z,a,b,_⟩ := corridor (cross i)
    exact b.trans a.symm
  let row (i : Fin 3) := barrierRow s (t i) i
  let M : Row n m := ![meet (natural s) (natural (t 2)),.center,meet (natural s) (natural (t 0))]
  have hM : pairRows meet (row 0) (row 2) = M := by
    funext k; fin_cases k <;> simp [row,pairRows,barrierRow,barrier,M,info02.1,comm]
  have val (i) : F (row i) = -2 := by
    have h := T.seed i
    rw [wi,barrier_chord] at h
    simpa [row] using h
  have ij := T.uncross (row 0) (row 2)
  rw [hM] at ij
  unfold row at ij
  rw [join_first,join_first] at ij
  change 2*F M + F (row 0) + F (row 2) ≤ 2*(F (row 0) + F (row 2)) at ij
  rw [val,val] at ij
  have meetO (x : Site n m) : meet x .center = .center := by cases x <;> rfl
  have joinO (x : Site n m) : join .center x = x := by rfl
  have M1 : pairRows meet (row 1) M = (fun _ => .center) := by
    funext k; fin_cases k <;> simp [row,pairRows,barrierRow,barrier,M,info12.2.1,info10.2.1,meetO]
  have J1 : pairRows join M (row 1) = (fun _ => natural s) := by
    funext k; fin_cases k <;> simp [row,pairRows,barrierRow,barrier,M,info12.2.2,info10.2.2,joinO]
  have joint := T.uncross (row 1) M
  rw [M1,J1,T.center] at joint
  unfold row at joint
  rw [join_first] at joint
  change 2*(-2) + F (row 1) + F (fun _ => natural s) ≤ 2*(F (row 1) + F M) at joint
  rw [val] at joint
  have bottom := T.constant_root_lower
  omega

/-- For natural nominations, at least one nomination is on the same side
and differs from the root. The opposite-color nominations are all distinct. -/
theorem Table.natural_pattern {s : Terminal n m} {W : Fin 3 → Row n m} {F : Row n m → ℤ}
    (T : Table s W F) (t : Fin 3 → Terminal n m) (wi : ∀ i, W i = barrierRow s (t i) i) :
    (∀ i, t i ≠ s) ∧ (∃ i, dist s (t i) = 2) ∧
    ∀ i j, i ≠ j → dist s (t i) = 1 → t i ≠ t j := by
  have away (i) : t i ≠ s := by
    intro e
    have d := T.barrier_distance i _ (wi i)
    rw [e,natural_self] at d
    omega
  have one_or_two {p q : Terminal n m} (ne : q ≠ p) : dist p q = 1 ∨ dist p q = 2 := by
    cases p <;> cases q <;> simp_all [dist,eq_comm]
  refine ⟨away,?_,?_⟩
  · by_contra! missing
    exact T.no_three_opposite t (fun i => (one_or_two (away i)).resolve_right (missing i)) wi
  · intro i j ne op eq
    exact T.distinct_opposite i j ne op (wi i) (by simpa [eq] using wi j)

end Multiflow.DoubleClique.Island.ExteriorPrice

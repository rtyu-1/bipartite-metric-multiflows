import Multiflow.Center.ExteriorLabels.DoubleCliqueExteriorCanonicalNominations
import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorBarrier
import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorThreeSeedObstruction

/-! Two midpoint nominations on distinct ports have different coordinates
on the bank opposite the true arm. Two uncrossings suffice, even when
the nominated midpoints coincide. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.ExteriorPrice
open SingleArm SitePrice
open private barrier_chord corridor natural_join from Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorBarrier
open private lower_off from Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorThreeSeedObstruction
variable {n m : ℕ}

private def rowAt (i j : Fin 3) (p q r : Site n m) : Row n m :=
  fun k => if i=k then p else if j=k then q else r

private theorem op_row (op : Site n m → Site n m → Site n m) (i j : Fin 3) (p q r a b c : Site n m) :
    pairRows op (rowAt i j p q r) (rowAt i j a b c) = rowAt i j (op p a) (op q b) (op r c) := by
  funext k
  by_cases h : i=k <;> by_cases t : j=k <;> simp [rowAt,pairRows,h,t]

private theorem star_row (s : Terminal n m) (i j : Fin 3) (ij : i ≠ j) (p q r z : Site n m) :
    ExteriorPrice.star (fill s (rowAt i j p q r)) z =
    siteDist z (natural s) + siteDist z p + siteDist z q + siteDist z r := by
  fin_cases i <;> fin_cases j <;>
    simp_all [ExteriorPrice.star,fill,rowAt,Fintype.sum_prod_type,Fin.sum_univ_two,Fintype.sum_bool] <;> omega

private theorem center_lower {s : Terminal n m} {W F} (T : Table s W F) (U : Row n m)
    (short : ExteriorPrice.star (fill s U) .center ≤ 4) : -2 ≤ F U := by
  by_cases hc : centralExtension U .center = true
  · have c (v : Site n m) : central v = true ↔ v = .center := by cases v <;> simp [central]
    simp only [centralExtension,Bool.and_eq_true,c] at hc
    have eq : U = fun _ => .center := by
      funext i
      fin_cases i
      · exact hc.1.1.2
      · exact hc.1.2
      · exact hc.2
    rw [eq,T.center]
  · have lo := lower_off T U .center (Bool.eq_false_iff.mpr hc)
    omega

private theorem shared_coordinate {s b : Terminal n m} {W F} (T : Table s W F)
    (i j : Fin 3) (ij : i ≠ j) (x y : Site n m) (wi : W i = barrier s x i) (wj : W j = barrier s y j)
    (opposite : dist s b = 1)
    (mx : meet x (natural s) = .center) (my : meet (natural s) y = .center)
    (jx : join x (natural s) = natural b) (jy : join y (natural s) = natural b)
    (symmetric : join y x = join x y)
    (smallMeet : siteDist .center (meet x y) ≤ 2)
    (smallJoin : siteDist (meet (natural s) (natural b)) (join x y) ≤ 2) : False := by
  let A := natural s
  let B := natural b
  let u := join x y
  let M := rowAt i j .center .center (meet x y)
  let P := rowAt i j A B u
  let Q := rowAt i j B A u
  have X : barrier s x i = rowAt i j A x x := by funext k; simp [barrier,rowAt,A]
  have Y : barrier s y j = rowAt i j y A y := by
    funext k
    by_cases h : i=k <;> by_cases t : j=k <;> simp_all [barrier,rowAt,A]
  have hi := T.seed i
  have hj := T.seed j
  rw [wi,barrier_chord] at hi
  rw [wj,barrier_chord] at hj
  have first := T.uncross (barrier s x i) (barrier s y j)
  rw [X,Y,op_row,op_row,op_row] at first
  simp only [A,my,mx,jx,jy,natural_join,symmetric] at first
  change 2 * F M + F P + F Q ≤ _ at first
  rw [← X,← Y,hi,hj] at first
  have lowM : -2 ≤ F M := by
    apply center_lower T
    rw [star_row s i j ij]
    have rad : siteDist .center (natural s) = 2 := by cases s <;> rfl
    have zero : siteDist (.center : Site n m) .center = 0 := rfl
    omega
  obtain ⟨z,az,za,off,nearA,nearB⟩ := corridor opposite
  let N := rowAt i j z z u
  have lowN : -1 ≤ F N := by
    have lo := lower_off T N z (by simp [centralExtension,off])
    change _ - (ExteriorPrice.star (fill s (rowAt i j z z u)) z : ℤ) ≤ _ at lo
    rw [star_row s i j ij,nearA,(siteDist_eq_zero z z).mpr rfl] at lo
    rw [az] at smallJoin
    have endNear : siteDist z u ≤ 2 := smallJoin
    omega
  have second := T.uncross P Q
  dsimp only [P,Q] at second
  rw [op_row,op_row,op_row] at second
  simp only [A,B,az,za,natural_join,meet_self,join_self] at second
  change 2 * F N + F P + F Q ≤ 2*(F P+F Q) at second
  omega

/-- Read the two nominations in either bank orientation. Their coordinates
opposite the true arm differ. No condition on the third witness is used. -/
theorem Table.midpoint_opposite_distinct {s : Terminal n m} {W F} (T : Table s W F)
    (i j : Fin 3) (ij : i ≠ j) (a c : Fin n) (b d : Fin m)
    (wi : W i = barrier s (.midpoint a b) i) (wj : W j = barrier s (.midpoint c d) j) :
    match s with
    | .inl _ => b ≠ d
    | .inr _ => a ≠ c := by
  have first := T.barrier_distance i _ wi
  have second := T.barrier_distance j _ wj
  cases s with
  | inl t =>
    intro eq
    subst d
    have ta : t ≠ a := by intro h; simp [h,natural,siteDist,leftPrice] at first
    have tc : t ≠ c := by intro h; simp [h,natural,siteDist,leftPrice] at second
    apply shared_coordinate T i j ij _ _ wi wj (b := .inr b) rfl <;>
      first | (solve | simp [natural,meet,join,ta,tc]) | skip
    all_goals by_cases h : a=c <;> simp [natural,meet,join,siteDist,leftPrice,rightPrice,ta,tc,ta.symm,tc.symm,h,eq_comm]
  | inr t =>
    intro eq
    subst c
    have tb : t ≠ b := by intro h; simp [h,natural,siteDist,rightPrice] at first
    have td : t ≠ d := by intro h; simp [h,natural,siteDist,rightPrice] at second
    apply shared_coordinate T i j ij _ _ wi wj (b := .inl a) rfl <;>
      first | (solve | simp [natural,meet,join,tb,td]) | skip
    all_goals by_cases h : b=d <;> simp [natural,meet,join,siteDist,leftPrice,rightPrice,tb,td,tb.symm,td.symm,h,eq_comm]

/-- Two midpoint nominations share their coordinate on the true arm's side
and have different coordinates across the two parts. -/
theorem SingleArm.canonical_midpoint_pair {B : CenterCase n m centerOrigin} {v : Fin B.G.nV}
    {D : FourFork B.G B.c v} {s : Terminal n m} (S : SingleArm D s)
    (dual : ∀ H : Network n m, PinnedDuality H) (law : ThreeOwner B)
    {W : Fin 3 → Row n m} (T : Table s W S.price) (i j : Fin 3) (ij : i ≠ j)
    (a c : Fin n) (b d : Fin m)
    (wi : W i = barrier s (.midpoint a b) i) (wj : W j = barrier s (.midpoint c d) j) :
    match s with
    | .inl _ => a = c ∧ b ≠ d
    | .inr _ => b = d ∧ a ≠ c := by
  have ne := T.midpoint_opposite_distinct i j ij a c b d wi wj
  have first := T.barrier_distance i _ wi
  have second := T.barrier_distance j _ wj
  have conditions := S.canonical_nominations dual law T i j ij _ _ wi wj
  cases s with
  | inl t =>
    change b ≠ d at ne
    have ta : t ≠ a := by intro h; simp [h,natural,siteDist,leftPrice] at first
    have tc : t ≠ c := by intro h; simp [h,natural,siteDist,leftPrice] at second
    refine ⟨?_,ne⟩
    by_contra ac
    have h := conditions.2 (by simp [natural,siteDist,leftPrice,ta])
    simp [natural,siteDist,leftPrice,tc,join,ac,ne] at h
  | inr t =>
    change a ≠ c at ne
    have tb : t ≠ b := by intro h; simp [h,natural,siteDist,rightPrice] at first
    have td : t ≠ d := by intro h; simp [h,natural,siteDist,rightPrice] at second
    refine ⟨?_,ne⟩
    by_contra bd
    have h := conditions.2 (by simp [natural,siteDist,rightPrice,tb])
    simp [natural,siteDist,rightPrice,td,join,ne,bd] at h

end Multiflow.DoubleClique.Island.ExteriorPrice

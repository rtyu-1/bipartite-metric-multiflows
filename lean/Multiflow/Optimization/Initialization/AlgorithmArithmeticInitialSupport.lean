import Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialRatio
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Exact support reduction for the nonnegative physical arc/slack system.
A minimum-ratio pivot stays in the affine fiber and removes a positive
coordinate. Repeating these pivots yields a feasible point whose supported
columns have trivial kernel. -/
namespace Multiflow.AlgorithmArithmetic.InitialBox.Physical
open Finset
variable {G : Instance} {n : Nat}

/-- Coordinates currently allowed to carry a dependence. -/
def activeColumns (x : Vec n) := univ.filter fun i => x i ≠ 0

private theorem row_scale (G : Instance) (r : AlgorithmCertificate.LP.Row G)
    (w : Vec (Width G)) (t : ℚ) :
    rowValue G r (fun i => t * w i) = t * rowValue G r w := by
  unfold rowValue
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

namespace SupportReduction

/-- A finite rational feasibility system with an executable search for
a null direction on a prescribed support. -/
structure System (n : Nat) where
  feasible : Vec n → Prop
  null : Vec n → Prop
  move : ∀ x w t, feasible x → null w → feasible (fun i => x i - t * w i)
  neg : ∀ w, null w → null (fun i => -w i)
  find : Vec n → Option (Vec n)
  some_spec : ∀ {x w}, find x = some w → null w ∧ Included w x ∧ Nonzero w
  none_spec : ∀ {x}, find x = none → ∀ w, null w → Included w x → ¬Nonzero w

/-- Exact pivot output. Previous zero coordinates stay zero even when
several coordinates attain the same minimum ratio. -/
structure Pivot (S : System n) (x : Vec n) where
  point : Vec n
  affine : S.feasible point
  nonnegative : ∀ i, 0 ≤ point i
  included : Included point x
  drop : (activeColumns point).card < (activeColumns x).card

open AlgorithmArithmeticCG (BoundedWork coordinates)

private def positivePivot (S : System n) (x w : Vec n) (hx : S.feasible x)
    (nn : ∀ i, 0 ≤ x i) (hw : S.null w) (inc : Included w x)
    (q : RatioWork x w) : Pivot S x := by
  let y := fun i => x i - q.value * w i
  let values := Vector.ofFn y
  have stored : coordinates values = y := by funext i; simp [coordinates, values]
  have tnn : 0 ≤ q.value := by
    obtain ⟨j,hj,tight⟩ := q.attained
    rw [← tight]
    exact div_nonneg (nn j) hj.le
  have kept : Included y x := by
    intro i h
    simp only [y,h,inc i h,mul_zero,sub_zero]
  refine ⟨coordinates values,?_,?_,?_,?_⟩ <;> rw [stored]
  · exact S.move x w q.value hx hw
  · intro i
    apply sub_nonneg.mpr
    by_cases hp : 0 < w i
    · exact (le_div_iff₀ hp).mp (q.le i hp)
    · exact (mul_nonpos_of_nonneg_of_nonpos tnn (le_of_not_gt hp)).trans (nn i)
  · exact kept
  · obtain ⟨j,hj,tight⟩ := q.attained
    have htight : y j = 0 :=
      sub_eq_zero.mpr ((div_eq_iff hj.ne').mp tight)
    apply card_lt_card
    apply (ssubset_iff_of_subset ?_).mpr
    · refine ⟨j, mem_filter.mpr ⟨mem_univ _,fun h => hj.ne' (inc j h)⟩, ?_⟩
      intro h
      exact (mem_filter.mp h).2 htight
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _, fun h => (mem_filter.mp hi).2 (kept i h)⟩

/-- Test all direction signs once. If the direction must be reversed, store
its negation once. The minimum-ratio scan reports its own work and every
updated coordinate costs one multiplication and one subtraction. -/
def supportPivotWithWork (S : System n) (x w : Vec n) (hx : S.feasible x)
    (nn : ∀ i, 0 ≤ x i) (hw : S.null w) (inc : Included w x)
    (nz : Nonzero w) : BoundedWork (Pivot S x) (7*n) := by
  let signs := Vector.ofFn fun i => decide (0 < w i)
  if h : ∃ i : Fin n, signs[i.val] = true then
    have pos : ∃ i, 0 < w i := by simpa [signs] using h
    let q := ratioWork x w pos
    exact ⟨positivePivot S x w hx nn hw inc q, n+q.ops+2*n, by have := q.ops_le; omega⟩
  else
    have neg : ¬ ∃ i, 0 < w i := by simpa [signs] using h
    let data := Vector.ofFn (fun i => -w i)
    let v := coordinates data
    have eq : v = fun i => -w i := by funext i; simp [v, data, coordinates]
    have pos : ∃ i, 0 < v i := by
      obtain ⟨i,hi⟩ := nz
      exact ⟨i,eq ▸ neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt (fun p => neg ⟨i,p⟩)) hi)⟩
    let q := ratioWork x v pos
    exact ⟨positivePivot S x v hx nn (eq ▸ S.neg w hw)
      (fun i zero => by rw [eq]; simp [inc i zero]) q,
      2*n+q.ops+2*n, by have := q.ops_le; omega⟩

/-- Orient the supported direction and advance to the first tight constraint. -/
def supportPivot (S : System n) (x w : Vec n) (hx : S.feasible x)
    (nn : ∀ i, 0 ≤ x i) (hw : S.null w) (inc : Included w x) (nz : Nonzero w) : Pivot S x :=
  (supportPivotWithWork S x w hx nn hw inc nz).value

/-- With an already positive direction the pivot advances by its minimum ratio. -/
theorem supportPivot_move_of_pos (S : System n) (x w : Vec n) (hx : S.feasible x)
    (nn : ∀ i, 0 ≤ x i) (hw : S.null w) (inc : Included w x) (nz : Nonzero w)
    (pos : ∃ i, 0 < w i) :
    ∃ t : ℚ, 0 ≤ t ∧ (supportPivot S x w hx nn hw inc nz).point = fun i => x i - t * w i := by
  let q := ratioWork x w pos
  refine ⟨q.value,?_,?_⟩
  · obtain ⟨j,hj,tight⟩ := q.attained
    rw [←tight]
    exact div_nonneg (nn j) hj.le
  · funext i
    simp [supportPivot,supportPivotWithWork,pos,positivePivot,coordinates,q]

/-- A feasible point on independent support, together with the actual number
of minimum-ratio pivots and the number of columns that remain. -/
structure Result (S : System n) (x : Vec n) where
  point : Vec n
  affine : S.feasible point
  nonnegative : ∀ i, 0 ≤ point i
  included : Included point x
  independent : ∀ w, S.null w → Included w point → ¬Nonzero w
  pivots : Nat
  budget : pivots + (activeColumns point).card ≤ (activeColumns x).card

private theorem pivot_budget {a b c d : Nat} (old : a+b ≤ c) (drop : c < d) : a+1+b ≤ d := by omega

/-- Each successful direction search is followed by a pivot. The final
unsuccessful search is included once. -/
structure Run (S : System n) (x : Vec n) (searchBudget : Nat) where
  value : Result S x
  ops : Nat
  ops_le : ops ≤ (value.pivots+1)*searchBudget + value.pivots*(7*n)

def reduceWithWork (S : System n) (cap : Nat)
    (find : (x : Vec n) → BoundedWork (Option (Vec n)) cap)
    (agree : ∀ x, (find x).value = S.find x)
    (x : Vec n) (hx : S.feasible x) (nn : ∀ i, 0 ≤ x i) : Run S x cap := by
  let search := find x
  match h : search.value with
  | none =>
    exact ⟨⟨x,hx,nn,fun _ hi => hi,S.none_spec ((agree x).symm.trans h),0,by simp⟩,
      search.ops, by simpa using search.ops_le⟩
  | some w =>
    let dir := S.some_spec ((agree x).symm.trans h)
    let pivot := supportPivotWithWork S x w hx nn dir.1 dir.2.1 dir.2.2
    let p := pivot.value
    let rest := reduceWithWork S cap find agree p.point p.affine p.nonnegative
    let r := rest.value
    refine ⟨⟨r.point, r.affine, r.nonnegative, fun i hi => r.included i (p.included i hi),
      r.independent, r.pivots+1, pivot_budget r.budget p.drop⟩, rest.ops+search.ops+pivot.ops, ?_⟩
    calc
      _ ≤ ((r.pivots+1)*cap + r.pivots*(7*n)) + cap + 7*n :=
        Nat.add_le_add (Nat.add_le_add rest.ops_le search.ops_le) pivot.ops_le
      _ = _ := by dsimp only; ring
termination_by (activeColumns x).card
decreasing_by exact p.drop

def reduce (S : System n) (x : Vec n) (hx : S.feasible x)
    (nn : ∀ i, 0 ≤ x i) : Result S x :=
  (reduceWithWork S 0 (fun y => ⟨S.find y,0,Nat.le_refl 0⟩) (fun _ => rfl) x hx nn).value

end SupportReduction

/-- The physical row equations instantiate the thinning loop with sparse
arc/slack rows and the computed rational null direction. -/
def supportSystem (G : Instance) : SupportReduction.System (Width G) where
  feasible := solves G
  null := kernel G
  move x w t hx hw r := by rw [row_sub,row_scale,hw r,mul_zero,sub_zero,hx r]
  neg w hw r := by
    have h := row_scale G r w (-1)
    simpa only [neg_one_mul, hw r, neg_zero] using h
  find := dependentDirection G
  some_spec := dependentDirection_some
  none_spec := dependentDirection_none

abbrev ReducedSupport (G : Instance) (x : Vec (Width G)) := SupportReduction.Result (supportSystem G) x

theorem ReducedSupport.pivots_le {x : Vec (Width G)} (b : ReducedSupport G x) :
    b.pivots ≤ 13 * G.nE := by
  have h := b.budget
  have h' := card_le_card (subset_univ (activeColumns x))
  simp only [card_univ, Fintype.card_fin, width_eq] at h'
  omega

/-- Support reduction takes at most one more direction search than there
are physical columns, each costing at most a cubic graph-size budget. -/
def supportBudget (m : Nat) := 600000*(m+1)^4

def reduceSupportWithWork (G : Instance) (x : Vec (Width G)) (hx : solves G x)
    (nn : ∀ i, 0 ≤ x i) : AlgorithmArithmeticCG.BoundedWork (ReducedSupport G x) (supportBudget G.nE) := by
  let rows := physicalRowVectors G
  let cap := 40000*(G.nE+1)^3
  let find (y : Vec (Width G)) : AlgorithmArithmeticCG.BoundedWork (Option (Vec (Width G))) cap :=
    let q := SupportElimination.findDependencyWork rows y
    ⟨q.value,q.ops,(Nat.le_add_left _ _).trans (dependentDirectionWork_le G y)⟩
  let input := Vector.ofFn x
  let start := AlgorithmArithmeticCG.coordinates input
  have same : start = x := by funext i; simp [start,input,AlgorithmArithmeticCG.coordinates]
  let run := SupportReduction.reduceWithWork (supportSystem G) cap find (fun _ => rfl) start
    (same ▸ hx) (same ▸ nn)
  refine ⟨same ▸ run.value,Width G + 3*rows.length*Width G + run.ops,?_⟩
  have piv := ReducedSupport.pivots_le run.value
  have width := (width_eq G).le
  have length := physicalRowVectors_length_le G
  calc
    _ ≤ (13*G.nE + 3*(39*G.nE)*(13*G.nE)) + ((13*G.nE+1)*cap + (13*G.nE)*(7*(13*G.nE))) := by
      apply Nat.add_le_add
      · exact Nat.add_le_add width (Nat.mul_le_mul (Nat.mul_le_mul_left 3 length) width)
      · apply run.ops_le.trans
        gcongr
    _ ≤ _ := by unfold supportBudget; dsimp only [cap]; ring_nf; omega

def reduceSupport (G : Instance) (x : Vec (Width G)) (hx : solves G x)
    (nn : ∀ i, 0 ≤ x i) : ReducedSupport G x :=
  (reduceSupportWithWork G x hx nn).value

/-- The terminal invariant is ordinary rational linear independence of the
actual columns retained in the physical equality system. -/
theorem linearIndependent_activeColumns (v : Vec (Width G))
    (ind : ∀ w, kernel G w → Included w v → ¬Nonzero w) :
    LinearIndependent ℚ (fun i : activeColumns v =>
      fun r : AlgorithmCertificate.LP.Row G => (((physicalColumns G).get i.val).entry r : ℚ)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c eq i
  let w : Vec (Width G) := fun j => if h : j ∈ activeColumns v then c ⟨j,h⟩ else 0
  have inside : Included w v := by
    intro j hj
    simp [w, activeColumns, hj]
  have ker : kernel G w := by
    intro r
    let term (j : activeColumns v) :=
      c j * (((physicalColumns G).get j.val).entry r : ℚ)
    have restriction : rowValue G r w =
        ∑ j, if h : j ∈ activeColumns v then term ⟨j,h⟩ else 0 := by
      apply sum_congr rfl
      intro j _
      by_cases hj : j ∈ activeColumns v <;> simp [w, hj, term, mul_comm]
    rw [restriction, ← sum_attach_eq_sum_dite, ← univ_eq_attach]
    have := congrFun eq r
    simpa only [term, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using this
  by_contra hi
  exact ind w ker inside ⟨i.val,by simpa only [w,dif_pos i.property] using hi⟩

theorem ReducedSupport.linearIndependent {x : Vec (Width G)} (b : ReducedSupport G x) :
    LinearIndependent ℚ (fun i : activeColumns b.point =>
      fun r : AlgorithmCertificate.LP.Row G => (((physicalColumns G).get i.val).entry r : ℚ)) :=
  linearIndependent_activeColumns b.point b.independent

end Multiflow.AlgorithmArithmetic.InitialBox.Physical

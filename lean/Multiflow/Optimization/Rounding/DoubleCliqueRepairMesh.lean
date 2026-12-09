import Multiflow.Optimization.Pricing.DoubleCliqueHoffmanRepair
import Multiflow.Optimization.Pricing.DoubleCliqueRawStepWork

/-! Bounded right-hand sides for one sign-repair LP. A shared dyadic search
rounds each normalized lower bound outwards. A unit-box feasible correction
survives this rounding, and a near-feasible trial followed by an exact
kernel correction controls both movement and the next negative error. -/
namespace Multiflow.DoubleClique.RepairMesh
open RawPriceProgress
open private powers descend descend_spec from Multiflow.Optimization.Pricing.DoubleCliqueRawStepWork
open private logCost logCost_value logFrom_ops from Multiflow.Optimization.Pricing.DoubleCliqueSparseSetup

private def clip (x : ℚ) := max (-1) (min 1 x)

private theorem clipped (x : ℚ) : -1 ≤ clip x ∧ clip x ≤ 1 :=
  ⟨le_max_left ..,max_le (by norm_num) (min_le_left ..)⟩

/-- The numerator is Q - floor(Q(1-x)), using only a bounded comparison
search on the rational input. -/
private def cell (Q : ℕ) (p : List ℕ) (x : ℚ) : ℤ × ℕ :=
  let y := clip x
  let z := descend p ((Q:ℚ)*(1-y))
  ((Q:ℤ)-z.1,z.2+6)

structure Table (d : ℕ) where
  num : Vector ℤ d
  ops : ℕ

def prepare (Q : ℕ) (scale : ℚ) (a : Fin d → ℚ) : Table d :=
  let bits := logCost (2*Q+1)
  let p := powers bits.value
  let t := Vector.ofFn fun i => cell Q p.2 (a i/scale)
  ⟨Vector.ofFn (fun i => t[i].1),6+bits.ops+bits.value+∑ i : Fin d, (t[i].2+1)⟩

def Table.bound (t : Table d) (Q : ℕ) (i : Fin d) : ℚ := (t.num[i] : ℤ)/ (Q:ℚ)

theorem prepare_spec (Q : ℕ) (pos : 0<Q) (scale : ℚ) (a : Fin d → ℚ) (i : Fin d) :
    let b := (prepare Q scale a).bound Q i
    let v := clip (a i/scale)
    v ≤ b ∧ b < v+1/(Q:ℚ) ∧ b ≤ 1 := by
  let v := clip (a i/scale)
  let x := (Q:ℚ)*(1-v)
  let w := (logCost (2*Q+1)).value
  let f := floorBits w x
  have range := clipped (a i/scale)
  change -1 ≤ v ∧ v ≤ 1 at range
  have pq : (0:ℚ)<Q := by exact_mod_cast pos
  have hi : x < (2:ℚ)^w := by
    have cap := Nat.le_pow_clog (by decide : 1 < 2) (2*Q+1)
    rw [← logCost_value] at cap
    have big : (2:ℚ)*Q+1 ≤ 2^w := by exact_mod_cast cap
    dsimp [x]; nlinarith [mul_nonneg pq.le (sub_nonneg.mpr range.1)]
  have floor := floorBits_spec w x (mul_nonneg pq.le (sub_nonneg.mpr range.2)) hi
  change (f.1:ℚ) ≤ x ∧ x < (f.1:ℚ)+1 ∧ _ at floor
  have formula : (prepare Q scale a).bound Q i = ((Q:ℚ)-f.1)/Q := by
    simp only [prepare,Table.bound,Fin.getElem_fin,Vector.getElem_ofFn,cell,(descend_spec ..).1,
      Int.cast_sub,Int.cast_natCast]
    rfl
  rw [formula]
  change v ≤ _ ∧ _ < v+1/(Q:ℚ) ∧ _ ≤ 1
  rw [le_div_iff₀ pq,div_lt_iff₀ pq,div_le_iff₀ pq,add_mul,div_mul_cancel₀ _ pq.ne']
  dsimp [x] at floor
  exact ⟨by nlinarith only [floor.1],by nlinarith only [floor.2.1],by nlinarith only [Nat.cast_nonneg (α:=ℚ) f.1]⟩

theorem prepare_work (Q : ℕ) (scale : ℚ) (a : Fin d → ℚ) :
    let w := Nat.clog 2 (2*Q+1)
    (prepare Q scale a).ops ≤ 7+4*w+d*(3*w+7) := by
  let w := (logCost (2*Q+1)).value
  have h : (logCost (2*Q+1)).ops = 1+3*w := logFrom_ops _ 1 _
  have per (i : Fin d) : (cell Q (powers w).2 (a i/scale)).2+1 ≤ 3*w+7 := by
    change (descend (powers w).2 ((Q:ℚ)*(1-clip (a i/scale)))).2+6+1 ≤ 3*w+7
    have := (descend_spec w ((Q:ℚ)*(1-clip (a i/scale)))).2
    omega
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => per i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at total
  simp only [prepare,Fin.getElem_fin,Vector.getElem_ofFn]
  change 6+(logCost (2*Q+1)).ops+w+_ ≤ _
  rw [h,←logCost_value]
  change 6+(1+3*w)+w+(∑ i : Fin d, ((cell Q (powers w).2 (a i/scale)).2+1)) ≤ 7+4*w+d*(3*w+7)
  omega

/-- Feasibility at objective zero for the rounded equality/sign LP. -/
theorem zero_feasible (A : Matrix (Fin E) (Fin d) ℤ) (M : ℕ) (one : 1 ≤ M)
    (small : ∀ e i, |A e i| ≤ M) (P : Fin d → Prop) (x y : Fin d → ℚ)
    (same : (A.map (Int.castRingHom ℚ)).mulVec x = (A.map (Int.castRingHom ℚ)).mulVec y)
    (feasible : ∀ i, P i → 0 ≤ y i) (h K : ℚ) (hp : 0<h) (kp : 0<K)
    (budget : (d:ℚ)*((E+1).factorial*((E+1)*M^2+1)^(E+1) : ℕ) ≤ K)
    (defect : ∀ i, P i → -h ≤ x i) (Q : ℕ) (pos : 0<Q) :
    ∃ v : Fin d → ℚ, (A.map (Int.castRingHom ℚ)).mulVec v = 0 ∧
      (∀ i, |v i| ≤ 1) ∧ ∀ i, P i → -v i ≤ (prepare Q (K*h) x).bound Q i := by
  obtain ⟨v,ker,box,ok⟩ := HoffmanRepair.unit_box A M one small P x y same feasible h K hp kp budget defect
  refine ⟨v,ker,box,fun i hi => ?_⟩
  apply le_trans _ (prepare_spec Q pos (K*h) x i).1
  have under := (abs_le.mp (box i)).1
  have lo := (le_max_right ..).trans (ok i hi)
  change -v i ≤ max (-1) (min 1 (x i/(K*h)))
  apply le_trans _ (le_max_right ..)
  rw [neg_div] at lo
  exact le_min (by linarith) (by linarith)

/-- Turn a trial satisfying the rounded sign constraints to tolerance δ
into an exact affine iterate, using a supplied exact kernel snap of radius
Bδ. Bounds are independent of the size of the original right-hand side. -/
theorem repaired (A : Matrix (Fin E) (Fin d) ℚ) (a v u : Fin d → ℚ) (P : Fin d → Prop)
    (Q : ℕ) (pos : 0<Q) (K h B : ℚ) (kp : 1 ≤ K) (hp : 0<h)
    (defect : ∀ i, P i → -h ≤ a i)
    (ker : A.mulVec u = 0) (box : ∀ i, |v i| ≤ 1)
    (signs : ∀ i, P i → -v i ≤ (prepare Q (K*h) a).bound Q i + 1/(Q:ℚ))
    (snap : ∀ i, |u i-v i| ≤ B*(1/(Q:ℚ))) (fine : B*(1/(Q:ℚ)) ≤ 1) :
    let z := a+(K*h) • u
    A.mulVec z = A.mulVec a ∧ (∀ i, |z i-a i| ≤ 2*K*h) ∧
      ∀ i, P i → -(K*h)*((B+2)*(1/(Q:ℚ))) ≤ z i := by
  have scale : 0 < K*h := mul_pos (by linarith) hp
  refine ⟨by simp [Matrix.mulVec_add,Matrix.mulVec_smul,ker],?_,?_⟩
  · intro i
    have uu := (abs_sub_le (u i) (v i) 0)
    simp only [sub_zero] at uu
    change |a i+(K*h)*(u i)-a i| ≤ _
    rw [add_sub_cancel_left,abs_mul,abs_of_pos scale]
    have h0 : |u i| ≤ 2 := by linarith [snap i,box i]
    exact (mul_le_mul_of_nonneg_left h0 scale.le).trans_eq (by ring)
  · intro i hi
    have poor := defect i hi
    have low : -1 ≤ a i/(K*h) := (le_div_iff₀ scale).mpr (by nlinarith only [poor,mul_le_mul_of_nonneg_right kp hp.le])
    have round := (prepare_spec Q pos (K*h) a i).2.1
    have cl : clip (a i/(K*h)) ≤ a i/(K*h) := max_le low (min_le_right ..)
    have v0 := signs i hi
    have u0 := (abs_le.mp (snap i)).1
    have ga : -((B+2)*(1/(Q:ℚ))) ≤ u i+a i/(K*h) := by linarith
    have grown := mul_le_mul_of_nonneg_left ga scale.le
    have cancel : K*h*(a i/(K*h)) = a i := by field_simp [scale.ne']
    rw [mul_add,cancel] at grown
    change _ ≤ a i+(K*h)*u i
    linarith

end Multiflow.DoubleClique.RepairMesh

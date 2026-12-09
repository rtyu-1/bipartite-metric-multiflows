import Multiflow.Model.Networks.DoubleCliqueModel
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Match the two ends of every cut edge in each color. Record indices keep
the identities of their physical local paths. Real shares use a nonnegative
coupling; for shares on a common grid each numerator is split into actual
unit copies and paired bijectively. -/
namespace Multiflow.DoubleClique.Sewing

variable {A B K : Type*} [Fintype A] [Fintype B] [DecidableEq K]

/-- Total endpoint mass with the specified key (physical edge and color). -/
def bankMass {W : Type*} [AddCommMonoid W] (key : A → K) (w : A → W) (k : K) : W :=
  ∑ a, if key a = k then w a else 0

abbrev Copies {I : Type*} (w : I → ℕ) := (i : I) × Fin (w i)

private theorem cardCopies (key : A → K) (w : A → ℕ) (k : K) :
    Fintype.card {a : Copies w // key a.1 = k} = bankMass key w k := by
  classical
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_sigma]
  apply Fintype.sum_congr
  intro a
  by_cases h : key a = k <;> simp [h]

/-- A single global bijection on all copies. It permits arbitrary pairing
within a fiber but never changes its physical edge or color. -/
noncomputable def matchUnits (left : A → K) (right : B → K) (u : A → ℕ) (v : B → ℕ)
    (balanced : ∀ k, bankMass left u k = bankMass right v k) :
    {e : Copies u ≃ Copies v // ∀ a, right (e a).1 = left a.1} := by
  classical
  let f : Copies u → K := fun a => left a.1
  let g : Copies v → K := fun b => right b.1
  let fiber (k : K) : {a // f a = k} ≃ {b // g b = k} :=
    Fintype.equivOfCardEq ((cardCopies left u k).trans
      ((balanced k).trans (cardCopies right v k).symm))
  exact ⟨Equiv.ofFiberEquiv fiber, Equiv.ofFiberEquiv_map fiber⟩

/-- Matching a sleeve in either direction gives a fixed-point-free involution
on the disjoint union of its two sets of endpoint copies. -/
def mate {L R : Type*} (e : L ≃ R) : L ⊕ R → L ⊕ R
  | .inl a => .inr (e a)
  | .inr b => .inl (e.symm b)

theorem mate_involutive {L R : Type*} (e : L ≃ R) : Function.Involutive (mate e) := by
  intro x
  cases x <;> simp [mate]

theorem mate_ne_self {L R : Type*} (e : L ≃ R) (x : L ⊕ R) : mate e x ≠ x := by
  cases x <;> simp [mate]

/-- Projecting a copy matching back to weighted records preserves both
marginals. After division by the common denominator these give the exact
original record weights on both ends, without changing the grid. -/
theorem integral_coupling (left : A → K) (right : B → K) (u : A → ℕ) (v : B → ℕ)
    (balanced : ∀ k, bankMass left u k = bankMass right v k) :
    ∃ x : A → B → ℕ, (∀ a, ∑ b, x a b = u a) ∧ (∀ b, ∑ a, x a b = v b) ∧
      ∀ a b, left a ≠ right b → x a b = 0 := by
  classical
  obtain ⟨e,tag⟩ := matchUnits left right u v balanced
  let x (a : A) (b : B) := ∑ i : Fin (u a), if (e ⟨a,i⟩).1 = b then 1 else 0
  refine ⟨x,?_,?_,?_⟩
  · intro a
    unfold x
    rw [Finset.sum_comm]
    simp
  · intro b
    let select (j : Copies v) : ℕ := if j.1 = b then 1 else 0
    calc
      ∑ a, x a b = ∑ i : Copies u, select (e i) :=
        (Fintype.sum_sigma (fun i : Copies u => select (e i))).symm
      _ = ∑ j : Copies v, select j := e.sum_comp select
      _ = v b := by
        have inner (j : B) : (∑ i : Fin (v j), select ⟨j,i⟩) =
            if j = b then v b else 0 := by
          by_cases h : j = b
          · subst j; simp [select]
          · simp [select,h]
        rw [Fintype.sum_sigma]
        simp_rw [inner]
        simp
  · intro a b different
    apply Finset.sum_eq_zero
    intro i _
    have ne : (e ⟨a,i⟩).1 ≠ b := by
      intro he
      exact different ((tag ⟨a,i⟩).symm.trans (congrArg right he))
    simp [ne]

private theorem own_le (key : A → K) (w : A → ℝ) (nn : ∀ a, 0 ≤ w a) (a : A) :
    w a ≤ bankMass key w (key a) := by
  have h (b : A) : 0 ≤ (if key b = key a then w b else 0) := by split <;> simp [nn]
  simpa [bankMass] using Finset.single_le_sum (fun i _ => h i) (Finset.mem_univ a)

/-- A real coupling on each edge/color fiber also exists at an arbitrary
share profile. Zero-mass fibers are handled without a positivity assumption. -/
theorem real_coupling (left : A → K) (right : B → K) (u : A → ℝ) (v : B → ℝ)
    (hu : ∀ a, 0 ≤ u a) (hv : ∀ b, 0 ≤ v b)
    (balanced : ∀ k, bankMass left u k = bankMass right v k) :
    ∃ x : A → B → ℝ, (∀ a b, 0 ≤ x a b) ∧ (∀ a, ∑ b, x a b = u a) ∧
      (∀ b, ∑ a, x a b = v b) ∧ ∀ a b, left a ≠ right b → x a b = 0 := by
  let T := bankMass left u
  let x (a : A) (b : B) := if left a = right b then u a * v b * (T (left a))⁻¹ else 0
  have Tnonneg (k : K) : 0 ≤ T k := by
    apply Finset.sum_nonneg
    intro a _
    split <;> simp [hu]
  refine ⟨x,?_,?_,?_,?_⟩
  · intro a b
    dsimp [x]
    split
    · exact mul_nonneg (mul_nonneg (hu a) (hv b)) (inv_nonneg.mpr (Tnonneg _))
    · exact le_rfl
  · intro a
    have one (b : B) : x a b = (u a * (T (left a))⁻¹) *
        (if right b = left a then v b else 0) := by
      by_cases he : left a = right b <;> simp [x,he,eq_comm, mul_right_comm]
    simp_rw [one]
    rw [← Finset.mul_sum]
    change _ * bankMass right v (left a) = u a
    rw [← balanced]
    by_cases zero : T (left a) = 0
    · have hz := own_le left u hu a
      change u a ≤ T (left a) at hz
      have z : u a = 0 := (zero ▸ hz).antisymm (hu a)
      simp [z]
    · change (u a * (T (left a))⁻¹) * T (left a) = u a
      simp [mul_assoc,zero]
  · intro b
    have one (a : A) : x a b = (v b * (T (right b))⁻¹) *
        (if left a = right b then u a else 0) := by
      by_cases he : left a = right b <;> simp [x,he,mul_comm,mul_left_comm,mul_assoc]
    simp_rw [one]
    rw [← Finset.mul_sum]
    change (v b * (T (right b))⁻¹) * T (right b) = v b
    by_cases zero : T (right b) = 0
    · have hz := own_le right v hv b
      rw [← balanced] at hz
      change v b ≤ T (right b) at hz
      have z : v b = 0 := (zero ▸ hz).antisymm (hv b)
      simp [z]
    · simp [mul_assoc,zero]
  · intro a b h
    simp [x,h]

/-- A coupling preserving both physical record totals necessarily gives
equal masses at each sleeve and color. Together with the constructions
above this is an exact interface test for either real or grid shares. -/
theorem bankMass_eq_of_coupling {W : Type*} [AddCommMonoid W]
    (left : A → K) (right : B → K) (u : A → W) (v : B → W) (x : A → B → W)
    (row : ∀ a, ∑ b, x a b = u a) (col : ∀ b, ∑ a, x a b = v b)
    (support : ∀ a b, left a ≠ right b → x a b = 0) (k : K) :
    bankMass left u k = bankMass right v k := by
  calc
    bankMass left u k = ∑ a, ∑ b, if left a = k then x a b else 0 := by
      apply Fintype.sum_congr
      intro a
      by_cases h : left a = k <;> simp [h,row]
    _ = ∑ b, ∑ a, if right b = k then x a b else 0 := by
      rw [Finset.sum_comm]
      apply Fintype.sum_congr
      intro b
      apply Fintype.sum_congr
      intro a
      by_cases h : left a = right b
      · rw [h]
      · simp [support a b h]
    _ = bankMass right v k := by
      apply Fintype.sum_congr
      intro b
      by_cases h : right b = k <;> simp [h,col]

/-- The matched key restores one actual physical edge between the two
gates; parallel edges with the same endpoints remain distinguishable. -/
theorem matched_physical_edge {n m : ℕ} (G : Network n m)
    (left : A → Fin G.nE × Bool) (right : B → Fin G.nE × Bool) (u : A → ℕ) (v : B → ℕ)
    (balanced : ∀ k, bankMass left u k = bankMass right v k)
    (a : Copies u) :
    let b := ((matchUnits left right u v balanced).1 a).1
    (right b).2 = (left a.1).2 ∧
    G.Joins (left a.1).1 (G.edge (left a.1).1).1 (G.edge (right b).1).2 := by
  let b := ((matchUnits left right u v balanced).1 a).1
  have h : right b = left a.1 := (matchUnits left right u v balanced).2 a
  exact ⟨congrArg Prod.snd h, Or.inl (by rw [h])⟩

end Multiflow.DoubleClique.Sewing

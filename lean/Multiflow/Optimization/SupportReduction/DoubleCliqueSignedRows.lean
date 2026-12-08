import Multiflow.Existence.InternalEdges.DoubleCliqueIncidence
import Mathlib.Algebra.BigOperators.Field

/-! Assemble the physical balance matrix. Each local sleeve has two signs
before the two-color row operation and at most one after it. -/
namespace Multiflow.DoubleClique.Island.SignedRows

open Finset

inductive Kind
  | none | red | blue | both | difference
  deriving DecidableEq

structure Bank (E : Type*) where
  incident : E → Bool
  redPlus : E → Bool
  bluePlus : E → Bool
  redBase : ℤ
  blueBase : ℤ
  kind : Kind

variable {E I : Type*} [Fintype E]

def sign (b : Bool) : ℝ := if b then 1 else -1

def raw (B : Bank E) (color : Bool) (e : E) : ℝ :=
  if B.incident e then sign (if color then B.redPlus e else B.bluePlus e) else 0

noncomputable def coeff (B : Bank E) (b : Bool) (e : E) : ℝ :=
  match B.kind with
  | .none => 0
  | .red => if b then raw B true e else 0
  | .blue => if b then raw B false e else 0
  | .both => if b then (raw B true e + raw B false e)/2 else (raw B true e - raw B false e)/2
  | .difference => if b then (raw B true e - raw B false e)/2 else 0

def dot (a x : E → ℝ) : ℝ := ∑ e, a e * x e

def balanced (k : Kind) (r b : ℝ) : Prop :=
  match k with
  | .none => True
  | .red => r = 0
  | .blue => b = 0
  | .both => r = 0 ∧ b = 0
  | .difference => r = b

def homogeneous (B : Bank E) (z : E → ℝ) : Prop :=
  balanced B.kind (dot (raw B true) z) (dot (raw B false) z)

/-- Tightness of the selected original balance equations at half shares.
The constants are measured at zero red share. -/
def tight (B : Bank E) : Prop :=
  balanced B.kind ((B.redBase : ℝ) + dot (raw B true) (fun _ => 1/2))
    ((B.blueBase : ℝ) + dot (raw B false) (fun _ => 1/2))

theorem dot_coeff (B : Bank E) (z : E → ℝ) (b : Bool) :
    dot (coeff B b) z =
      let r := dot (raw B true) z
      let s := dot (raw B false) z
      match B.kind with
      | .none => 0
      | .red => if b then r else 0
      | .blue => if b then s else 0
      | .both => if b then (r+s)/2 else (r-s)/2
      | .difference => if b then (r-s)/2 else 0 := by
  cases h : B.kind <;> cases b <;>
    simp [dot,coeff,h,add_mul,sub_mul,div_mul_eq_mul_div,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,← Finset.sum_div]

theorem homogeneous_iff (B : Bank E) (z : E → ℝ) :
    homogeneous B z ↔ ∀ b, dot (coeff B b) z = 0 := by
  simp only [dot_coeff, Bool.forall_bool]
  cases h : B.kind <;> simp [homogeneous,balanced,h,sub_eq_zero] <;>
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

theorem disjoint_signed (B : Bank E) (e : E) :
    (coeff B false e = 0 ∧ (coeff B true e = 0 ∨ coeff B true e = 1 ∨ coeff B true e = -1)) ∨
    (coeff B true e = 0 ∧ (coeff B false e = 0 ∨ coeff B false e = 1 ∨ coeff B false e = -1)) := by
  cases h : B.kind <;> cases i : B.incident e <;> cases r : B.redPlus e <;> cases b : B.bluePlus e <;>
    norm_num [coeff,raw,sign,h,i,r,b]

theorem off_zero (B : Bank E) (b : Bool) {e : E} (he : B.incident e = false) :
    coeff B b e = 0 := by
  cases h : B.kind <;> cases b <;> simp [coeff,raw,he,h]

theorem half_integer_row (B : Bank E) (eq : tight B)
    (parity : ∃ u v : ℤ, B.redBase + B.blueBase = 2*u ∧ B.redBase - B.blueBase = 2*v)
    (b : Bool) : ∃ k : ℤ, dot (coeff B b) (fun _ => 1/2) = (k : ℝ) := by
  obtain ⟨u,v,hs,hd⟩ := parity
  have sum : (B.redBase : ℝ) + B.blueBase = 2*(u : ℝ) := by exact_mod_cast hs
  have diff : (B.redBase : ℝ) - B.blueBase = 2*(v : ℝ) := by exact_mod_cast hd
  rw [dot_coeff]
  cases h : B.kind <;> cases b <;> simp only [h,Bool.false_eq_true,if_false,if_true]
  all_goals simp only [tight,h,balanced] at eq
  all_goals first
    | refine ⟨0,?_⟩; norm_num only [Int.cast_zero]
      done
    | refine ⟨-B.redBase,?_⟩; push_cast; linarith
    | refine ⟨-B.blueBase,?_⟩; push_cast; linarith
    | refine ⟨-u,?_⟩; push_cast; obtain ⟨h1,h2⟩ := eq; linarith
    | refine ⟨-v,?_⟩; push_cast; try obtain ⟨h1,h2⟩ := eq
      linarith

variable [Fintype I] [DecidableEq I] (bank : I → Bank E)

def live (r : I × Bool) : Prop := ∃ e, coeff (bank r.1) r.2 e ≠ 0
noncomputable instance liveDecidable : DecidablePred (live bank) := Classical.decPred _
abbrev Row := {r : I × Bool // live bank r}

noncomputable def matrix : Matrix (Row bank) E ℝ := fun r => coeff (bank r.val.1) r.val.2

theorem kernel_iff (z : E → ℝ) :
    (matrix bank).mulVec z = 0 ↔ ∀ i, homogeneous (bank i) z := by
  constructor
  · intro hz i
    apply (homogeneous_iff _ _).mpr
    intro b
    by_cases hr : live bank (i,b)
    · exact congrFun hz ⟨(i,b),hr⟩
    · have zero (e : E) : coeff (bank i) b e = 0 := by
        by_contra ne
        exact hr ⟨e,ne⟩
      simp [dot,zero]
  · intro hh
    funext r
    exact (homogeneous_iff _ _).mp (hh r.val.1) r.val.2

private theorem physical_count (ends : E → I × I)
    (placed : ∀ i e, (bank i).incident e = true → (ends e).1 = i ∨ (ends e).2 = i)
    (i : I) (e : E) :
    (∑ r : Row bank, if r.val.1 = i then hit (matrix bank) r e else 0) ≤
      (if (ends e).1 = i then 1 else 0) + (if (ends e).2 = i then 1 else 0) := by
  classical
  let hitAt (s : I × Bool) : ℕ := if coeff (bank s.1) s.2 e = 0 then 0 else 1
  have all : (∑ r : Row bank, if r.val.1 = i then hit (matrix bank) r e else 0) ≤
      ∑ s : I × Bool, if s.1 = i then hitAt s else 0 := by
    let f (s : I × Bool) := if s.1 = i then hitAt s else 0
    have part := Fintype.sum_subtype_add_sum_subtype (live bank) f
    change (∑ r : Row bank, f r.val) ≤ ∑ s, f s
    convert (Nat.le_add_right _ _).trans_eq part using 1 <;> congr!
  rw [Fintype.sum_prod_type] at all
  have reduced : (∑ a : I, ∑ b : Bool, if a = i then hitAt (a,b) else 0) =
      hitAt (i,true) + hitAt (i,false) := by
    simp [Fintype.sum_bool, Finset.sum_add_distrib]
  rw [reduced] at all
  apply all.trans
  by_cases inc : (bank i).incident e = true
  · have bound : hitAt (i,true) + hitAt (i,false) ≤ 1 := by
      rcases disjoint_signed (bank i) e with ⟨hf,_⟩ | ⟨ht,_⟩
      · by_cases h : coeff (bank i) true e = 0 <;> simp [hitAt,hf,h]
      · by_cases h : coeff (bank i) false e = 0 <;> simp [hitAt,ht,h]
    apply bound.trans
    rcases placed i e inc with h|h <;> simp [h]
  · have h : (bank i).incident e = false := Bool.eq_false_iff.mpr inc
    simp [hitAt,off_zero _ _ h]

/-- Assuming uniqueness of the exact profile and generation of active tests
by the original local balances, the counting theorem now derives the degree
identity from the actual two endpoints. No matrix, column sparsity, nonzero
rows or signed right-hand sides are supplied by the caller. -/
theorem degree_from_tests {T : Type*} [Fintype T] (A : Matrix T E ℝ) (rhs : T → ℝ)
    (ends : E → I × I)
    (placed : ∀ i e, (bank i).incident e = true → (ends e).1 = i ∨ (ends e).2 = i)
    (feas : ∀ t, rhs t ≤ A.mulVec (fun _ => 1/2) t)
    (unique : ∀ y, (∀ t, rhs t ≤ A.mulVec y t) → y = (fun _ => 1/2))
    (active : ∀ z, (∀ i, homogeneous (bank i) z) → ∀ t,
      rhs t = A.mulVec (fun _ => 1/2) t → A.mulVec z t = 0)
    (eq : ∀ i, tight (bank i)) (par : ∀ i, ∃ u v : ℤ,
      (bank i).redBase + (bank i).blueBase = 2*u ∧ (bank i).redBase - (bank i).blueBase = 2*v)
    (i : I) :
    (∑ e, ((if (ends e).1 = i then 1 else 0) + (if (ends e).2 = i then 1 else 0))) =
      2 * (univ.filter (fun r : Row bank => r.val.1 = i)).card := by
  classical
  have pc := physical_count bank ends placed
  apply island_degree_of_exact_tests A rhs (matrix bank) (fun r => r.val.1) ends feas unique
    (fun z hz => active z ((kernel_iff bank z).mp hz)) _ (fun r => r.property)
    (fun r => half_integer_row _ (eq _) (par _) _) _ pc i
  · intro r e
    rcases disjoint_signed (bank r.val.1) e with ⟨ha,hb⟩|⟨ha,hb⟩ <;>
      cases h : r.val.2 <;> simp_all [matrix]
  · intro e
    have bound := Finset.sum_le_sum (s := univ) (fun i _ => pc i e)
    rw [Finset.sum_comm] at bound
    simpa [Finset.sum_add_distrib,eq_comm] using bound

end Multiflow.DoubleClique.Island.SignedRows

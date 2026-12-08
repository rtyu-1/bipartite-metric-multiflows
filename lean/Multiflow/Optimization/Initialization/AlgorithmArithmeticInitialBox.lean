import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Card

/-! Boxed feasibility for the initial six-commodity LP. At an affine
offset d with total negative mass τ, the box has half-width 2R for R=Kτ.
Only dᵢ ≤ 3R gets an explicit original nonnegativity coordinate. -/
namespace Multiflow.AlgorithmArithmetic.InitialBox
open Finset
variable {n : Nat}

abbrev Vec (n : Nat) := Fin n → ℚ
abbrev Keep (d : Vec n) (R : ℚ) (i : Fin n) := d i ≤ 3*R
abbrev Index (d : Vec n) (R : ℚ) := Fin n ⊕ (Fin n ⊕ {i : Fin n // Keep d R i})
abbrev Box (d : Vec n) (R : ℚ) := Index d R → ℚ

def negative (x : ℚ) := max (-x) 0
def mass {ι : Type} [Fintype ι] (x : ι → ℚ) := ∑ i,negative (x i)

theorem mass_nonneg {ι : Type} [Fintype ι] (x : ι → ℚ) : 0≤mass x :=
  sum_nonneg (fun _ _=>le_max_right _ _)

theorem coord_ge {ι : Type} [Fintype ι] (x : ι → ℚ) (i : ι) : -mass x ≤ x i := by
  have h : negative (x i) ≤ mass x :=
    single_le_sum (f:=fun j=>negative (x j)) (fun _ _=>le_max_right _ _) (mem_univ i)
  have h' : -(x i) ≤ negative (x i) := le_max_left _ _
  linarith

theorem mass_zero_iff {ι : Type} [Fintype ι] (x : ι → ℚ) :
    mass x=0 ↔ ∀ i,0≤x i := by
  constructor
  · intro h i
    simpa only [h,neg_zero] using coord_ge x i
  · intro h
    exact sum_eq_zero fun i _=>max_eq_right (by linarith [h i])

def lift (d w : Vec n) (R : ℚ) : Box d R
  | .inl i => 2*R+w i
  | .inr (.inl i) => 2*R-w i
  | .inr (.inr i) => d i.val+w i.val

def decode {d : Vec n} {R : ℚ} (y : Box d R) (i : Fin n) := y (.inl i)-2*R

/-- Eliminating the free direction w leaves these affine equations in
the nonnegative variables. W is the direction-space membership test. -/
def Equations (W : Vec n → Prop) (d : Vec n) (R : ℚ) (y : Box d R) : Prop :=
  W (decode y) ∧
  (∀ i,y (.inr (.inl i))=4*R-y (.inl i)) ∧
  (∀ i,y (.inr (.inr i))=d i.val+y (.inl i.val)-2*R)

@[simp] theorem decode_lift (d w : Vec n) (R : ℚ) : decode (lift d w R)=w := by
  funext i
  dsimp [decode,lift]
  ring

theorem equations_iff (W : Vec n → Prop) (d : Vec n) (R : ℚ) (y : Box d R) :
    Equations W d R y ↔ ∃ w,W w ∧ y=lift d w R := by
  constructor
  · rintro ⟨hw,hlo,hz⟩
    refine ⟨decode y,hw,?_⟩
    funext j
    rcases j with i | i
    · dsimp [lift,decode];ring
    · rcases i with i | i
      · dsimp [lift,decode];rw [hlo];ring
      · dsimp [lift,decode];rw [hz];ring
  · rintro ⟨w,hw,rfl⟩
    constructor
    · simpa only [decode_lift] using hw
    · constructor <;> intro i <;> dsimp [lift] <;> ring

def affineFeasible (W : Vec n → Prop) (d : Vec n) : Prop :=
  ∃ w,W w ∧ ∀ i,0≤d i+w i

def boxedFeasible (W : Vec n → Prop) (d : Vec n) (R : ℚ) : Prop :=
  ∃ y,Equations W d R y ∧ ∀ j,0≤y j

/-- The proximity assertion used in this reduction is precisely the existence
of one feasible shift bounded by R. -/
def Proximity (W : Vec n → Prop) (d : Vec n) (R : ℚ) : Prop :=
  affineFeasible W d → ∃ w,W w ∧ (∀ i,0≤d i+w i) ∧ ∀ i,|w i|≤R

theorem boxed_iff (W : Vec n → Prop) (d : Vec n) (R : ℚ) (hr : 0≤R)
    (near : Proximity W d R) : boxedFeasible W d R ↔ affineFeasible W d := by
  constructor
  · rintro ⟨y,he,nn⟩
    obtain ⟨w,hw,rfl⟩ := (equations_iff ..).mp he
    refine ⟨w,hw,fun i=>?_⟩
    by_cases kept : Keep d R i
    · exact nn (.inr (.inr ⟨i,kept⟩))
    · have low : 0≤2*R+w i := nn (.inl i)
      change ¬d i≤3*R at kept
      linarith
  · intro h
    obtain ⟨w,hw,ok,small⟩ := near h
    refine ⟨lift d w R,(equations_iff ..).mpr ⟨w,hw,rfl⟩,?_⟩
    intro j
    rcases j with i|i
    · change 0≤2*R+w i
      linarith [(abs_le.mp (small i)).1]
    · rcases i with i|i
      · change 0≤2*R-w i
        linarith [(abs_le.mp (small i)).2]
      · exact ok i.val

private def origin {d : Vec n} {R : ℚ} : Index d R → Fin n
  | .inl i => i
  | .inr (.inl i) => i
  | .inr (.inr i) => i.val

private def witness (d : Vec n) (R : ℚ) (i : Fin n) : Index d R :=
  if h : Keep d R i then .inr (.inr ⟨i,h⟩) else .inl i

private theorem witness_inj (d : Vec n) (R : ℚ) : Function.Injective (witness d R) :=
  Function.LeftInverse.injective (g:=origin) (fun i=>by unfold witness;split <;> rfl)

/-- Every near-feasible boxed output supplies a near-feasible point of the
original affine space, with a coordinatewise displacement bound. -/
theorem recover (W : Vec n → Prop) (d : Vec n) (R η : ℚ) (hη : η≤R)
    (y : Box d R) (he : Equations W d R y) (hm : mass y≤η) :
    W (decode y) ∧ mass (fun i=>d i+decode y i)≤mass y ∧ ∀ i,|decode y i|≤2*R+η := by
  obtain ⟨w,hw,rfl⟩ := (equations_iff ..).mp he
  rw [decode_lift]
  let y := lift d w R
  have low (j : Index d R) : -η≤y j := by linarith [coord_ge y j,show mass y≤η from hm]
  have part (i : Fin n) : negative (d i+w i) ≤ negative (y (witness d R i)) := by
    by_cases h : Keep d R i
    · simp only [witness,dif_pos h];exact le_rfl
    · have hy : -η≤2*R+w i := low (.inl i)
      change ¬d i≤3*R at h
      have pos : -(d i+w i)≤0 := by linarith
      exact (max_eq_right pos).le.trans (le_max_right _ _)
  refine ⟨hw,?_,fun i=>?_⟩
  · calc
      _ ≤ ∑ i,negative (y (witness d R i)) := sum_le_sum fun i _=> part i
      _ = ∑ j ∈ univ.image (witness d R),negative (y j) :=
        (sum_image (f:=fun j=>negative (y j)) (fun _ _ _ _ h=>(witness_inj d R) h)).symm
      _ ≤ mass y := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>le_max_right _ _)
  · apply abs_le.mpr
    have lo : -η≤2*R+w i := low (.inl i)
    have hi : -η≤2*R-w i := low (.inr (.inl i))
    constructor <;> linarith

theorem index_card (d : Vec n) (R : ℚ) :
    Fintype.card (Index d R) = 2*n + Fintype.card {i : Fin n // Keep d R i} := by
  simp [Index,two_mul,Nat.add_assoc]

theorem rows_le (d : Vec n) (R : ℚ) : Fintype.card (Index d R)≤3*n := by
  rw [index_card]
  have h := Fintype.card_subtype_le (fun i : Fin n=>Keep d R i)
  simp only [Fintype.card_fin] at h
  omega

end Multiflow.AlgorithmArithmetic.InitialBox

import Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialPhysical
import Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialProjection

/-! One physical initial feasibility-oracle call. It uses the exact computed
rational projection, supplies the prescribed relative tolerance and decodes
either outcome. The inner relative-error LP routine is a parameter. -/
namespace Multiflow.AlgorithmArithmetic.InitialBox
open Matrix Projection
open AlgorithmArithmeticCG (coordinates)
variable {n r : Nat}

private theorem lift_eq (d w : Vec n) (R : ℚ) :
    lift d w R=anchor d R+copy d R w := by
  funext j
  rcases j with i|j
  · dsimp [lift,anchor,copy];ring
  · rcases j with i|i <;> dsimp [lift,anchor,copy] <;> ring

theorem affine_projected (W : Vec n → Prop) (d : Vec n) (R : ℚ) (B : Columns (Fin n) r)
    (basis : ∀ w,W w ↔ ∃ x,B *ᵥ x=w) (y : Box d R) :
    let C := lifted d R B
    let p := foot C (anchor d R)
    Equations W d R y ↔ ∃ z,y=p+C *ᵥ z := by
  let C := lifted d R B
  let a := anchor d R
  let t := coordinates (coefficients C a).value
  have shift (v : Fin r→ℚ) : lift d (B *ᵥ v) R=a+C *ᵥ v := by
    rw [lift_eq,lifted_apply]
  rw [equations_iff]
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨v,rfl⟩ := (basis _).mp hw
    refine ⟨t+v,?_⟩
    change _ = a-C *ᵥ t+C *ᵥ (t+v)
    rw [shift,mulVec_add];abel
  · rintro ⟨z,rfl⟩
    refine ⟨B *ᵥ (z-t),(basis _).mpr ⟨z-t,rfl⟩,?_⟩
    change a-C *ᵥ t+C *ᵥ z = _
    rw [shift,mulVec_sub];abel

/-- Relative oracle outputs lie on the exact projected affine space. An
infeasible outcome rules out all nonnegative points of this affine space. -/
inductive AuxiliaryAnswer {ι : Type} [Fintype ι] (C : Columns ι r) (p : ι → ℚ) (δ : ℚ) where
  | point (y : ι → ℚ) (affine : ∃ z,y=p+C *ᵥ z) (err : mass y≤δ*l1 p)
  | infeasible (empty : ¬∃ z,∀ j,0≤(p+C *ᵥ z) j)

namespace Physical
variable (G : Instance) (d : Vec (Width G)) (K ε : ℚ)

inductive StepResult where
  | exact (valid : ∀ i,0≤d i)
  | near (x : Vec (Width G)) (affine : solves G x)
      (violation : mass x<ε*mass d) (shift : ∀ i,|x i-d i|≤(2*K+ε)*mass d)
  | infeasible (impossible : ¬feasible G)

/-- The supplied independent direction basis belongs to the original column
order. A zero negative mass returns the input anchor directly. Otherwise
only one relative-error auxiliary solve is used. -/
def oracleStepOnBox (affine : solves G d) (k : 1≤K) (eps : 0<ε) (small : ε≤K)
    (B : Columns (Fin (Width G)) r) (full : independent B)
    (spans : ∀ w,kernel G w ↔ ∃ x,B *ᵥ x=w) (near : Proximity (kernel G) d (K*mass d))
    (solver : let C := lifted d (K*mass d) B
      let p := foot C (anchor d (K*mass d))
      (δ : ℚ) → 0<δ → δ<1 → AuxiliaryAnswer C p δ) : StepResult G d K ε :=
  if zero : mass d=0 then .exact ((mass_zero_iff d).mp zero) else
    let R := K*mass d
    let C := lifted d R B
    let a := anchor d R
    let p := foot C a
    have tau : 0<mass d := lt_of_le_of_ne (mass_nonneg d) (Ne.symm zero)
    have same := affine_projected (kernel G) d R B spans
    have rp : 0<relative (Width G) K ε := by unfold relative;positivity
    have rs : relative (Width G) K ε<1 := by
      unfold relative
      apply (div_lt_iff₀ (by positivity)).mpr
      rw [one_mul]
      have hn : 0≤((Width G):ℚ) := by positivity
      nlinarith [mul_nonneg (show 0≤K by linarith) hn]
    match solver (relative (Width G) K ε) rp rs with
    | .point y eq err =>
      have out := decode_relative G d affine K ε k eps small tau p y
        (foot_spec C (lifted_independent d R full) a) ((same y).mpr eq) err
      .near (fun i=>d i+decode y i) out.1 out.2.1 out.2.2
    | .infeasible empty =>
      .infeasible fun hf=>by
        obtain ⟨y,eq,nonneg⟩ := (boxed_feasibility G d affine K (by linarith) near).mpr hf
        obtain ⟨z,hz⟩ := (same y).mp eq
        exact empty ⟨z,hz ▸ nonneg⟩

/-- Interface for a solver that works for every projected affine space. -/
def oracleStep (affine : solves G d) (k : 1≤K) (eps : 0<ε) (small : ε≤K)
    (B : Columns (Fin (Width G)) r) (full : independent B)
    (spans : ∀ w,kernel G w ↔ ∃ x,B *ᵥ x=w) (near : Proximity (kernel G) d (K*mass d))
    (solver : (C : Columns (Index d (K*mass d)) r) → (p : Box d (K*mass d)) →
      independent C → (∀ z,dotProduct p (C *ᵥ z)=0) →
      (δ : ℚ) → 0<δ → δ<1 → AuxiliaryAnswer C p δ) : StepResult G d K ε :=
  oracleStepOnBox G d K ε affine k eps small B full spans near
    (solver _ _ (lifted_independent _ _ full)
      (orthogonal _ (lifted_independent _ _ full) _))

end Physical
end Multiflow.AlgorithmArithmetic.InitialBox

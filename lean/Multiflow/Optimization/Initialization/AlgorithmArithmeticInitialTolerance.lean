import Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialBox
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The relative error supplied to the auxiliary LP implies the original
near-feasibility and proximity guarantees, including the projected-anchor
constant. All scalar inequalities are over the rational field. -/
namespace Multiflow.AlgorithmArithmetic.InitialBox
open Finset
variable {n : Nat}

def l1 {ι : Type} [Fintype ι] (x : ι→ℚ) := ∑ i,|x i|
def normSq {ι : Type} [Fintype ι] (x : ι→ℚ) := ∑ i,(x i)^2

def anchor (d : Vec n) (R : ℚ) : Box d R := lift d (fun _=>0) R

theorem anchor_coord (d : Vec n) (R : ℚ) (major : mass d≤R) (j : Index d R) :
    |anchor d R j|≤3*R := by
  have rpos := (mass_nonneg d).trans major
  rcases j with i|j
  · change |2*R+0|≤3*R
    apply abs_le.mpr;constructor <;> linarith
  · rcases j with i|i
    · change |2*R-0|≤3*R
      apply abs_le.mpr;constructor <;> linarith
    · change |d i.val+0|≤3*R
      have upper : d i.val≤3*R := i.property
      apply abs_le.mpr;constructor <;> linarith [coord_ge d i.val]

/-- Orthogonality to the displacement is the scalar certificate obtained
by projecting the anchor onto the perpendicular of the direction space. -/
def PerpendicularFoot {ι : Type} [Fintype ι] (a p : ι→ℚ) : Prop := ∑ i,p i*(a i-p i)=0

private theorem energy_projected {ι : Type} [Fintype ι] {a p : ι→ℚ} (h : PerpendicularFoot a p) :
    normSq p ≤ normSq a := by
  have sumId : ∑ i,(a i)^2 = ∑ i,((p i)^2+(a i-p i)^2+2*(p i*(a i-p i))) := by
    apply sum_congr rfl
    intro i _
    ring
  rw [sum_add_distrib,sum_add_distrib,←mul_sum] at sumId
  change ∑ i,p i*(a i-p i)=0 at h
  have nn : 0≤∑ i,(a i-p i)^2 := sum_nonneg fun _ _=>sq_nonneg _
  unfold normSq
  linarith

theorem projected_anchor (d : Vec n) (R : ℚ) (major : mass d≤R) (p : Box d R)
    (foot : PerpendicularFoot (anchor d R) p) : l1 p≤9*n*R := by
  let m : Nat := Fintype.card (Index d R)
  have mr : (m:ℚ)≤3*(n:ℚ) := by exact_mod_cast rows_le d R
  have mpos : (0:ℚ)≤m := by positivity
  have rpos : 0≤R := (mass_nonneg d).trans major
  have head (i : Index d R) : (anchor d R i)^2≤(3*R)^2 := by
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg _) (by linarith : 0≤3*R)).mpr (anchor_coord d R major i)
  have cap : normSq (anchor d R)≤(m:ℚ)*(3*R)^2 := by
    have h := sum_le_sum (s:=univ) fun i _=>head i
    simpa [normSq,m] using h
  have cs : (l1 p)^2≤(m:ℚ)*normSq p := by
    simpa [l1,m,normSq,sq_abs] using
      sum_mul_sq_le_sq_mul_sq univ (fun _ : Index d R=>(1:ℚ)) (fun i=>|p i|)
  have capSq : (l1 p)^2≤((m:ℚ)*(3*R))^2 := by
    calc
      _ ≤ _ := cs
      _ ≤ (m:ℚ)*((m:ℚ)*(3*R)^2) :=
        mul_le_mul_of_nonneg_left ((energy_projected foot).trans cap) mpos
      _ = _ := by ring
  have h := (sq_le_sq₀ (show 0≤l1 p from sum_nonneg (fun _ _=>abs_nonneg _))
    (show 0≤(m:ℚ)*(3*R) by positivity)).mp capSq
  calc
    _ ≤ _ := h
    _ ≤ (3*(n:ℚ))*(3*R) := mul_le_mul_of_nonneg_right mr (by linarith)
    _ = _ := by ring

def relative (n : Nat) (K ε : ℚ) := ε/(32*(K+1)*(n+1))

theorem relative_mass (d : Vec n) (K ε : ℚ) (k : 1≤K) (eps : 0<ε) (tau : 0<mass d)
    (p y : Box d (K*mass d)) (foot : PerpendicularFoot (anchor d (K*mass d)) p)
    (approx : mass y ≤ relative n K ε*l1 p) : mass y < ε*mass d := by
  have major : mass d≤K*mass d := le_mul_of_one_le_left tau.le k
  have bound := projected_anchor d _ major p foot
  let denom : ℚ := 32*(K+1)*((n:ℚ)+1)
  have dp : 0<denom := by dsimp [denom];positivity
  have np : (0:ℚ)≤n := by positivity
  have nk := mul_nonneg np (show 0≤K by linarith)
  have fac : 9*(n:ℚ)*K ≤ denom/2 := by dsimp [denom];nlinarith
  have enlarged : l1 p≤denom/2*mass d := bound.trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right fac tau.le)
  have exactBound : ε/denom*(denom/2*mass d) = (ε*mass d)/2 := by
    field_simp [dp.ne'];ring
  have hm := (show mass y ≤ ε/denom*l1 p from approx).trans
    (mul_le_mul_of_nonneg_left enlarged (div_nonneg eps.le dp.le))
  rw [exactBound] at hm
  linarith [mul_pos eps tau]

/-- Oracle 1 near-feasibility from a relative-error boxed output. The
returned direction uses only the first block of the actual auxiliary point. -/
theorem recover_relative (W : Vec n→Prop) (d : Vec n) (K ε : ℚ) (k : 1≤K) (eps : 0<ε)
    (small : ε≤K) (tau : 0<mass d) (p y : Box d (K*mass d))
    (foot : PerpendicularFoot (anchor d (K*mass d)) p)
    (he : Equations W d (K*mass d) y) (approx : mass y≤relative n K ε*l1 p) :
    W (decode y) ∧ mass (fun i=>d i+decode y i)<ε*mass d ∧
    ∀ i,|decode y i|≤(2*K+ε)*mass d := by
  have err := relative_mass d K ε k eps tau p y foot approx
  obtain ⟨hw,hm,shift⟩ := recover W d _ _ (mul_le_mul_of_nonneg_right small tau.le) y he err.le
  refine ⟨hw,hm.trans_lt err,fun i=>(shift i).trans_eq ?_⟩
  ring

end Multiflow.AlgorithmArithmetic.InitialBox

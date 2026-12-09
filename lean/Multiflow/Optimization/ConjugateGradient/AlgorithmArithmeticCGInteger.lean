import Multiflow.Optimization.ConjugateGradient.AlgorithmArithmeticCGGalerkin
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.GCongr

/-! Integer generators and numerical determinant bounds used for exact
Galerkin coordinates. Bounds are on integers, not on executed operations. -/
namespace Multiflow.AlgorithmArithmeticCG
open Matrix Submodule

abbrev ZVec (d : Nat) := Fin d → ℤ
abbrev ZMatrix (d : Nat) := Matrix (Fin d) (Fin d) ℤ
def castVec {d} (v : ZVec d) : Space d := fun i => (v i : ℚ)

def powerVector {d} (M : ZMatrix d) (u : ZVec d) : Nat → ZVec d
  | 0 => u
  | i+1 => M.mulVec (powerVector M u i)

abbrev IntegralModel {d} (A : Operator d) (M : ZMatrix d) :=
  ∀ v,A (castVec v)=castVec (M.mulVec v)

theorem krylov_span {d} (A : Operator d) (M : ZMatrix d) (w : IntegralModel A M)
    (u : ZVec d) (k : Nat) :
    krylov A (castVec u) k=span ℚ (Set.range fun i : Fin k=>castVec (powerVector M u i.val)) := by
  induction k with
  | zero => simp [krylov]
  | succ k ih =>
    rw [krylov,ih,map_span,←span_union]
    congr 1
    ext v
    constructor
    · rintro (h|⟨y,⟨i,rfl⟩,rfl⟩)
      · exact ⟨0,h.symm⟩
      · exact ⟨i.succ,(w _).symm⟩
    · rintro ⟨i,rfl⟩
      refine Fin.cases (Or.inl rfl) (fun t=>Or.inr ?_) i
      exact ⟨_,⟨t,rfl⟩,w _⟩

theorem boundSum {r : Nat} (f : Fin r→ℤ) (E : ℤ) (b : ∀ i,|f i|≤E) :
    |∑ i,f i| ≤ r*E := by
  calc
    _ ≤ ∑ i,|f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin r,E := Finset.sum_le_sum fun i _=>b i
    _ = _ := by simp

theorem mat_height {d} (M : ZMatrix d) (u : ZVec d) {Q L : ℤ} (hq : 0≤Q)
    (dim : (d:ℤ)≤Q) (hm : ∀ i j,|M i j|≤Q) (hu : ∀ i,|u i|≤L) (hL : 0≤L) (j) :
    |M.mulVec u j| ≤ Q^2*L := by
  have one (i : Fin d) : |M j i*u i| ≤ Q*L := by
    rw [abs_mul];exact mul_le_mul (hm j i) (hu i) (abs_nonneg _) hq
  refine (boundSum _ _ one).trans ?_
  have h := mul_le_mul_of_nonneg_right dim (mul_nonneg hq hL)
  nlinarith only [h]

theorem power_height {d} (M : ZMatrix d) (u : ZVec d) {Q : ℤ} (hq : 1≤Q)
    (dim : (d:ℤ)≤Q) (hm : ∀ i j,|M i j|≤Q) (hu : ∀ i,|u i|≤Q) (k : Nat) (j) :
    |powerVector M u k j|≤Q^(2*k+1) := by
  induction k generalizing j with
  | zero => simpa [powerVector] using hu j
  | succ k ih =>
    have r := mat_height M (powerVector M u k) (by omega : 0≤Q) dim hm ih (by positivity) j
    simpa only [powerVector,← pow_add,show 2+(2*k+1)=2*(k+1)+1 by omega] using r

theorem det_height {r : Nat} (M : ZMatrix r) (C : ℤ) (b : ∀ i j,|M i j|≤C) :
    |M.det|≤(r.factorial:ℤ)*C^r := by
  rw [Matrix.det_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have one (s : Equiv.Perm (Fin r)) : |Equiv.Perm.sign s • ∏ i,M (s i) i|≤C^r := by
    have prod : |∏ i,M (s i) i|≤C^r := by
      rw [Finset.abs_prod]
      apply le_trans (Finset.prod_le_prod (fun _ _=>abs_nonneg _) (fun j _=>b (s j) j))
      simp
    rcases Int.units_eq_one_or (Equiv.Perm.sign s) with eq|eq <;> simpa [eq,Units.smul_def] using prod
  refine (Finset.sum_le_sum (fun s (_ : s∈Finset.univ)=>one s)).trans ?_
  simp [Fintype.card_perm]

end Multiflow.AlgorithmArithmeticCG

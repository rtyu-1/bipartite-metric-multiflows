import Multiflow.Complexity.Pricing.DoubleCliqueProjectionArithmeticExecution
import Multiflow.Complexity.Pricing.DoubleCliqueProjectionInputBits

namespace Multiflow.DoubleClique.ProjectionArithmeticExecution

open CapacityRays ProjectionSearchBits ProjectionInputBits RawPriceProjection
open Multiflow.AlgorithmArithmeticCG (Fits)
open private ProjectionInputBits.build_widen ProjectionInputBits.apply_widen from Multiflow.Complexity.Pricing.DoubleCliqueProjectionInputBits
open private InputPolynomial.fits_length from Multiflow.Complexity.Registers.DoubleCliqueInputPolynomial
open private RawProjectionBits.natFits from Multiflow.Complexity.Pricing.DoubleCliqueProjectionRoundBits

/-- Every reached projection, including the terminal zero or move test, uses
the same undoubled-input polynomial on the ordinary and doubled tables. -/
theorem original :
    ∃ C k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m)
      (c t : Fin G.nE → ℕ), (t=c ∨ t=StrongSparseSpectrum.doubledTable (G:=G) c) →
      ∀ a ∈ sites hn hm t,
        (run t a.rays).1 = payload (directionWithWork t a.rays).1 ∧
        ∀ op∈(run t a.rays).2, ∀ z∈op.registers,
          InputPolynomial.numdenWidth z ≤ C*(InputPolynomial.input G c)^k := by
  obtain ⟨C,k,bound⟩ := outer_search_polynomial
  refine ⟨2*(C+1)+1,k+1,?_⟩
  intro n m hn hm G c t ht a ha
  let S := InputPolynomial.input G c
  let W := (C+1)*S^(k+1)
  have s : 1≤S := by unfold S InputPolynomial.input; omega
  have p : 1≤S^k := Nat.one_le_pow _ _ s
  have q : 1≤S^(k+1) := Nat.one_le_pow _ _ s
  have grow : S≤S^(k+1) := by
    rw [pow_succ]
    simpa using Nat.mul_le_mul_right S p
  have room : C*S^k≤W := by
    exact Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_right s (Nat.le_succ _))
  have capRoom : S≤W := grow.trans (by
    change _≤(C+1)*_
    simpa using Nat.mul_le_mul_right (S^(k+1)) (by omega : 1≤C+1))
  have regs : RoundRegisters hn hm t a (C*S^k) := by
    rcases ht with e|e <;> subst t
    · exact (bound hn hm G c).1 a ha
    · exact (bound hn hm G c).2 a ha
  let L := (Finset.univ.sup c).size
  have small (e : Fin G.nE) : c e ≤ 2^L :=
    (Finset.le_sup (Finset.mem_univ e)).trans (Nat.lt_size_self _).le
  have casts (e : Fin G.nE) : Fits W (t e : ℚ) := by
    apply RawProjectionBits.natFits
    apply le_trans (b:=2^(L+1))
    · rcases ht with rfl|rfl
      · exact (small e).trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
      · rw [StrongSparseSpectrum.doubledTable_eq,pow_succ]
        change 2*c e≤2^L*2
        simpa only [Nat.mul_comm 2] using Nat.mul_le_mul_left 2 (small e)
    · exact Nat.pow_le_pow_right (by decide) ((by unfold L S InputPolynomial.input; omega : L+1≤S).trans capRoom)
  have w := registers t a.rays (s.trans capRoom) casts
    (ProjectionInputBits.build_widen _ regs.rebuild room)
    (ProjectionInputBits.apply_widen _ _ regs.projection room)
  refine ⟨value ..,?_⟩
  intro op hop z hz
  apply (InputPolynomial.fits_length (w op hop z hz)).trans
  change W+W+1≤(2*(C+1)+1)*S^(k+1)
  calc
    _ ≤ W+W+S^(k+1) := by omega
    _ = _ := by unfold W; ring

end Multiflow.DoubleClique.ProjectionArithmeticExecution

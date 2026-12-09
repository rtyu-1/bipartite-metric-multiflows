import Multiflow.Optimization.Pricing.DoubleCliqueZeroQueryReachability

/-! The obstruction for the released exact pricing call in terms of the
encoded input length. Any representation of this family with length bounded
by a fixed polynomial in the graph size inherits the lower bound. -/

namespace Multiflow.DoubleClique.ZeroPricingQuery

open OptimizedPricing.SparseNewton
open Multiflow.AlgorithmArithmeticSparse
open ExactNewtonDenominator

/-- Any fixed polynomial upper bound on the encoded input length of the
witness family rules out *every* polynomial bound in that input length for
the denominator in the actual pricing call used by the original optimizer. -/
theorem original_pricing_encoding_lower (size : ℕ → ℕ) (K h : ℕ)
    (encoded : ∀ j : ℕ, let G := witnessGraph (j^2)
      size j ≤ K*(1+G.nV+G.nE)^h) (C d : ℕ) :
    ∃ j : ℕ, let G := witnessGraph (j^2)
             let e := witnessEdge (j^2)
             let c := fun _ : Fin G.nE => 0
             let pt := Prepared.pricePoint G (Vector.replicate (dim G) 0) 256
             let p := OriginalPrimalPricing.prices (by decide : 0<3) (by decide : 0<3) c
             let r := StrongOriginalBackend.solveCertified (by decide : 0<3) (by decide : 0<3) c
             C*(size j)^d < (length G pt.value e).den.size ∧
               p.calls = 1 ∧
               (∃ feasible : ∀ row ∈ rows G, 0 ≤ slack row pt.value,
                 p.label.val = (OptimizedPricing.SparseValue.readPrices pt.value feasible).witness (by decide) (by decide) c) ∧
               pt.ops ≤ r.rankOps := by
  obtain ⟨j,bits,call,label,cost⟩ := original_pricing_no_polynomial_denominator (C*K^d) (h*d)
  let G := witnessGraph (j^2)
  let n := 1+G.nV+G.nE
  have bound : size j ≤ K*n^h := encoded j
  have upper : C*(size j)^d ≤ C*K^d*n^(h*d) := calc
    _ ≤ C*(K*n^h)^d := Nat.mul_le_mul_left C (Nat.pow_le_pow_left bound d)
    _ = _ := by rw [mul_pow,pow_mul,Nat.mul_assoc]
  exact ⟨j,upper.trans_lt bits,call,label,cost⟩

/-- One concrete encoding writes the number of vertices in unary (including
a terminator), a one-hot edge-endpoint pair, its one-bit zero capacity, and
the six one-hot terminal indices. The number of edges and the two terminal
arities are fixed on this family. Thus there are eight vertex-index fields,
each of width `v`, in addition to the unary header and the capacity bit. -/
def oneHotWitnessBits (j : ℕ) :=
  let G := witnessGraph (j^2)
  G.nV+1 + 8*G.nV + 1

theorem oneHotWitnessBits_le (j : ℕ) :
    let G := witnessGraph (j^2)
    oneHotWitnessBits j ≤ 9*(1+G.nV+G.nE)^1 := by
  simp only [oneHotWitnessBits,pow_one]
  omega

/-- In particular, even when all vertex references are written out in
one-hot form, the observed denominator bit length exceeds any polynomial
in the input length of this explicit table representation. -/
theorem oneHot_no_polynomial (C d : ℕ) :
    ∃ j : ℕ, let G := witnessGraph (j^2)
             let pt := Prepared.pricePoint G (Vector.replicate (dim G) 0) 256
             C*(oneHotWitnessBits j)^d < (length G pt.value (witnessEdge (j^2))).den.size := by
  obtain ⟨j,bits,_⟩ := original_pricing_encoding_lower oneHotWitnessBits 9 1
    oneHotWitnessBits_le C d
  exact ⟨j,bits⟩

end Multiflow.DoubleClique.ZeroPricingQuery

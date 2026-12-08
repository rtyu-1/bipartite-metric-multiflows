import Multiflow.Model.Networks.Enlarged
import Mathlib.Algebra.BigOperators.Ring.List
import Multiflow.Model.Networks.Residual

/-! The published triangle-plus-star integral packing result used by the
minimal-counterexample argument. The external theorem is an explicit
proposition parameter. Its deduction of the enlarged zero-quota case is
proved here, on the original half grid.

Source: A. V. Karzanov, *Half-integral five-terminus flows*, Discrete Applied
Mathematics 18 (1987), 263–278, as stated in H. Hirai, *Bounded fractionality
of the multiflow feasibility problem for demand graph K3 + K3 and related
maximization problems*, August 2010 revision, Theorem 1.2, p. 2.
https://www.kurims.kyoto-u.ac.jp/preprint/file/RIMS1645revision.pdf#page=2
-/
namespace Multiflow.TriangleStar

/-- The six-terminal specialization of Hirai's Theorem 1.2. Removing
`missing` leaves a two-edge star in its color and a triangle in the other
color. Further edges of these prescribed five may have demand zero.
All supplies and quotas are natural numbers; `JointEuler` covers every
vertex. The conclusion requires integral weights on actual paths. -/
def IntegralPacking : Prop :=
  ∀ (G : Instance) (missing : Commodity), G.demand missing = 0 →
    G.JointEuler → G.FractionallyFeasible →
    ∃ F : NatStock G, (∀ k, F.amount k = G.demand k) ∧ ∀ e, F.load e ≤ G.capacity e

theorem half_of_zero (input : IntegralPacking) (G : Instance) (k : Commodity)
    (zero : G.demand k = 0) (he : G.JointEuler) (hf : G.FractionallyFeasible) :
    G.HalfIntegrallyFeasible := by
  obtain ⟨F,hq,hc⟩ := input G k zero he hf
  refine ⟨Residual.doubleWeights F, ?_, ?_⟩
  · intro j
    exact (Residual.sum_doubleWeights F _).trans (congrArg (2 * ·) (hq j))
  · intro e
    exact (Residual.sum_doubleWeights F _).le.trans (Nat.mul_le_mul_left 2 (hc e))

/-- In the enlarged induction, a single zero forces all six numerator
quotas even. Divide the quotas by two, keep each physical capacity intact,
and use Karzanov only at its stated integer Euler scale. -/
theorem enlarged_half_of_zero (input : IntegralPacking) (G : Instance)
    (hi : Enlarged.IntegralDegrees G) (he : Enlarged.JointEuler G)
    (hf : Enlarged.FractionallyFeasible G) (k : Commodity) (zero : G.demand k = 0) :
    Enlarged.HalfIntegrallyFeasible G := by
  let H := Enlarged.halve G
  have heq : Enlarged.embed H = G := Enlarged.embed_halve (Enlarged.zero_forces_integral hi he zero)
  have missing : H.demand k = 0 := by change G.demand k / 2 = 0; simp [zero]
  have realH := (Enlarged.fractional_embed_iff H).mp (heq ▸ hf)
  have eulerH := (Enlarged.jointEuler_embed_iff H).mp (heq ▸ he)
  rw [← heq]
  exact (Enlarged.halfIntegral_embed_iff H).mpr (half_of_zero input H k missing eulerH realH)

/-- Every genuine counterexample in the enlarged class has all six pair
numerators strictly positive, conditional only on the cited external input. -/
theorem positive_of_counterexample (input : IntegralPacking) (G : Instance)
    (hi : Enlarged.IntegralDegrees G) (he : Enlarged.JointEuler G)
    (hf : Enlarged.FractionallyFeasible G) (bad : ¬ Enlarged.HalfIntegrallyFeasible G)
    (k : Commodity) : 0 < G.demand k :=
  Nat.pos_of_ne_zero (fun zero => bad (enlarged_half_of_zero input G hi he hf k zero))

/-- A direct variant at half-unit scale: doubled physical capacities have
even degree everywhere. Integral endpoint degrees of the original instance
make its numerator demand degrees even as well. The integer theorem's
actual path multiplicities are already the required half-unit counts. -/
theorem enlarged_half_of_zero_integralDegrees (input : IntegralPacking) (G : Instance)
    (hi : Enlarged.IntegralDegrees G) (hf : Enlarged.FractionallyFeasible G)
    (k : Commodity) (zero : G.demand k = 0) : Enlarged.HalfIntegrallyFeasible G := by
  let c e := 2 * G.capacity e
  let H := G.withData c G.demand
  have parity : H.JointEuler := by
    intro v
    have sup : H.supplyDegree v = 2 * G.supplyDegree v := by
      unfold Instance.supplyDegree
      rw [← List.sum_map_mul_left]
      apply congrArg List.sum
      apply List.map_congr_left
      intro e _
      change (if (G.edge e).1 = v then 2*G.capacity e else 0) +
        (if (G.edge e).2 = v then 2*G.capacity e else 0) = _
      by_cases h : (G.edge e).1 = v <;> by_cases j : (G.edge e).2 = v <;> simp [h,j,mul_add]
    rw [sup]
    change (2*G.supplyDegree v + G.demandDegree v) % 2 = 0
    have := hi v
    omega
  obtain ⟨R,nn,q,load⟩ := hf
  let T : RealStock H := R.map (fun z => (z.1.withData c G.demand, 2*z.2))
  have trans (test : Route H → Bool) :
      Stock.weightWhere T test = 2 * Stock.weightWhere R (fun p => test (p.withData c G.demand)) :=
    Stock.weightWhere_map R (fun p => p.withData c G.demand) (fun x : ℝ => 2*x) (mul_zero _) (mul_add _) test
  have feasible : H.FractionallyFeasible := by
    refine ⟨T,?_,?_,?_⟩
    · intro z hz
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
      exact mul_nonneg (by norm_num) (nn w hw)
    · intro j
      exact (trans _).trans (q j)
    · intro e
      change Stock.weightWhere T _ ≤ ((2*G.capacity e : Nat) : ℝ)
      rw [trans]
      change 2*R.load e ≤ _
      push_cast
      exact mul_le_mul_of_nonneg_left (load e) (by norm_num)
  obtain ⟨F,Fq,Fe⟩ := input H k zero parity feasible
  let S : NatStock G := F.map (fun z => (z.1.forgetData,z.2))
  have back (test : Route G → Bool) :
      Stock.weightWhere S test = Stock.weightWhere F (fun p => test p.forgetData) :=
    Stock.weightWhere_map F _ id rfl (fun _ _ => rfl) test
  exact ⟨S,fun j => (back _).trans (Fq j),fun e => (back _).le.trans (Fe e)⟩

end Multiflow.TriangleStar

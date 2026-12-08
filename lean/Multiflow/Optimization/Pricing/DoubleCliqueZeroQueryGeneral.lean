import Multiflow.Optimization.Pricing.DoubleCliqueZeroQueryReachability
import Multiflow.Algorithm.Recursion.DoubleCliquePositiveArity

/-! The original half-grid run charges its opening solve on both branches
of the grid test. The quarter-grid run doubles capacities once and then
uses the same opening. Doubling preserves the zero-capacity witness. -/
namespace Multiflow.DoubleClique.ZeroPricingQuery

open ClassifiedOriginal OptimizedPricing.SparseNewton

variable {n m : ℕ}

theorem euler_initial_charge (solve : UnitMethod n m) (G : Network n m)
    (c : Fin G.nE → ℕ) (even : InnerEuler G c) :
    (StrongBackendDispatch.certified G c).ops ≤ (eulerWith solve G c even).initialOps := by
  unfold eulerWith
  dsimp only
  split <;> exact Nat.le_add_right _ _

/-- On the original zero input, the half-grid opening and its LP call
both appear in the general quarter-grid report. -/
theorem zero_query_in_general (solve : UnitMethod n m) (G : Network n m) (hn : 0<n) (hm : 0<m) :
    let c := fun _ : Fin G.nE => 0
    let r := generalWith solve G c
    let pt := Prepared.pricePoint G (Vector.replicate (dim G) 0) 256
    pt.ops ≤ r.initialOps ∧ r.initialOps ≤ r.toCharges.ops := by
  let c := fun _ : Fin G.nE => 0
  let r := generalWith solve G c
  let d := StrongSparseSpectrum.doubledTable (G:=G) c
  have h : d = c := (StrongSparseSpectrum.doubledTable_eq c).trans (by funext e; simp [doubleCapacity,c])
  have even : InnerEuler G d := by
    change InnerEuler G (StrongSparseSpectrum.doubledTable c)
    rw [StrongSparseSpectrum.doubledTable_eq]
    exact innerEuler_doubleCapacity c
  have eq : r.initialOps = (eulerWith solve G d even).initialOps := rfl
  have opening : (StrongBackendDispatch.certified G c).ops ≤ r.initialOps := by
    rw [eq]
    calc
      _ = (StrongBackendDispatch.certified G d).ops := congrArg (fun v => (StrongBackendDispatch.certified G v).ops) h.symm
      _ ≤ _ := euler_initial_charge solve G d even
  have direct : (StrongBackendDispatch.certified G c).ops = (StrongOriginalBackend.solveCertified hn hm c).ops + 16 := by
    rw [StrongBackendDispatch.certified,dif_pos ⟨hn,hm⟩]
    rfl
  have q := zero_query_in_rank_cost G hn hm
  change (Prepared.pricePoint G _ _).ops ≤ (StrongOriginalBackend.solveCertified hn hm c).rankOps ∧ _ at q
  change (Prepared.pricePoint G _ _).ops ≤ r.initialOps ∧ r.initialOps ≤ r.toCharges.ops
  constructor
  · rw [direct] at opening
    exact q.1.trans (q.2.trans ((Nat.le_add_right _ 16).trans opening))
  · unfold Charges.ops
    omega

/-- For every proposed polynomial, the general solver on some zero
input charges the pricing call whose actual edge length exceeds that
polynomial in denominator bits, for every choice of unit solver. -/
theorem general_pricing_no_polynomial_denominator (C d : ℕ) :
    ∃ j : ℕ, let G := ExactNewtonDenominator.witnessGraph (j^2)
             let e := ExactNewtonDenominator.witnessEdge (j^2)
             let c := fun _ : Fin G.nE => 0
             let pt := Prepared.pricePoint G (Vector.replicate (dim G) 0) 256
             C*(1+G.nV+G.nE)^d < (length G pt.value e).den.size ∧
               ∀ solve : UnitMethod 3 3, pt.ops ≤ (generalWith solve G c).initialOps := by
  obtain ⟨j, bits⟩ := ExactNewtonDenominator.no_polynomial_denominator C d
  exact ⟨j,bits,fun solve => (zero_query_in_general solve _ (by decide) (by decide)).1⟩

/-- Specialize the measured opening to the positive-arity quarter-grid
entry, with the same recursive backend argument as the published solver. -/
theorem zero_query_in_positive_arity (hn : 0<n) (hm : 0<m) (backend : PositiveArity.Large)
    (G : Network n m) :
    let pt := Prepared.pricePoint G (Vector.replicate (dim G) 0) 256
    let r := PositiveArity.general hn hm backend G (fun _ => 0)
    pt.ops ≤ r.initialOps ∧ r.initialOps ≤ r.toCharges.ops :=
  zero_query_in_general (PositiveArity.unit hn hm backend) G hn hm

/-- The actual opening of the positive-arity solver contains the large
denominator point for every choice of its recursive backend. -/
theorem positive_arity_no_polynomial_denominator (C d : ℕ) :
    ∃ j : ℕ, let G := ExactNewtonDenominator.witnessGraph (j^2)
             let e := ExactNewtonDenominator.witnessEdge (j^2)
             let c := fun _ : Fin G.nE => 0
             let pt := Prepared.pricePoint G (Vector.replicate (dim G) 0) 256
             C*(1+G.nV+G.nE)^d < (length G pt.value e).den.size ∧
               ∀ backend : PositiveArity.Large,
                 pt.ops ≤ (PositiveArity.general (by decide) (by decide) backend G c).initialOps := by
  obtain ⟨j,bits,charged⟩ := general_pricing_no_polynomial_denominator C d
  exact ⟨j,bits,fun backend => charged (PositiveArity.unit (by decide) (by decide) backend)⟩

end Multiflow.DoubleClique.ZeroPricingQuery

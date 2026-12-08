import Multiflow.Optimization.Pricing.DoubleCliqueBoundedQuery
import Multiflow.Optimization.Pricing.DoubleCliqueRawStepWork

/-! For a zero capacity query the price solver still executes its warm
phase. The row and coordinate counts refer to the supplied network. -/

namespace Multiflow.DoubleClique.ZeroPricingQuery

open Multiflow.AlgorithmArithmeticSparse
open OptimizedPricing OptimizedPricing.BoundedQuery OptimizedPricing.SparseNewton
open OptimizedPricing.SparseNewton.Barrier
open OptimizedPricing.SparseNewton.Barrier.Schedule (startTarget pricePoint pricePhase)
open OptimizedPricing.SparseValue

variable {n m : ℕ}

theorem ratio_zero (G : Network n m) :
    BoundedQuery.ratio G (BoundedQuery.upper (G := G) (fun _ => 0)) = 256 := by
  have upper : BoundedQuery.upper (G := G) (fun _ => 0) = 0 :=
    le_antisymm (BoundedQuery.upper_le _ 0 (fun _ => le_rfl)) (Nat.zero_le _)
  simp [BoundedQuery.ratio, upper]

theorem objective_zero (G : Network n m) :
    objectiveVector G (fun _ => 0) = Vector.replicate (dim G) 0 := by
  apply Vector.ext
  intro i hi
  simp only [objectiveVector, Vector.getElem_ofFn,Vector.getElem_replicate]
  split <;> simp

theorem scale_zero {d} (t : ℚ) :
    Newton.scale t (Vector.replicate d 0) = Vector.replicate d 0 := by
  apply Vector.ext
  intro i hi
  simp [Newton.scale]

/-- The value returned for the actual zero query is exactly the position
computed after the fixed number of zero-objective Newton steps. -/
theorem zero_query_runs_warm (G : Network n m) :
    let p := objectiveVector G (fun _ => 0)
    let B := BoundedQuery.ratio G (BoundedQuery.upper (G := G) (fun _ => 0))
    let z := Vector.replicate (dim G) (0 : ℚ)
    let r := (rows G).length
    let k := Newton.Schedule.steps r (4 * ((r : ℚ) + 1) / (1 / (256 : ℚ)))
    (Prepared.pricePoint G p B).value =
      (Schedule.run G (Newton.Schedule.factor .grow r) ((startTarget G z 256).value, z) k).value.1 := by
  dsimp only
  rw [objective_zero, ratio_zero, Prepared.pricePoint_value]
  simp only [pricePoint, Work.bind, pricePhase, scale_zero, Nat.cast_ofNat]

open CapacityRays RawPriceProgress RawPriceLoop RawStepWork
open private run from Multiflow.Optimization.Pricing.DoubleCliqueRawStepWork

/-- With zero capacities and no previously selected columns, the positive
residual case is impossible: it would require a unit-sized component of a
vector all of whose components are annihilated by the same positive scalar. -/
theorem zero_direction (G : Network n m) (d : Direction G (fun _ => 0) []) :
    d = Direction.zero [] rfl (by simp [represented]) := by
  cases d with
  | zero old same dec =>
    have oldeq : old = [] := List.map_eq_nil_iff.mp same
    subst old
    rfl
  | move old same u a pos dec orth unit norm =>
    have oldeq : old = [] := List.map_eq_nil_iff.mp same
    subst old
    obtain ⟨i, hi⟩ := norm
    have iz : a * u i = 0 := by simpa [represented] using (dec i).symm
    have ui : u i = 0 := (mul_eq_zero.mp iz).resolve_left pos.ne'
    simp [ui] at hi

theorem zero_stationary (G : Network n m) :
    (fun e : Fin G.nE => (stationary (G := G) []).1[e]) = fun _ => 0 := by
  funext e
  simpa [aggregate] using (stationary_spec (G := G) []).1 e

/-- Even on a zero-capacity graph the first original-price iteration makes
one bounded oracle call, on the identically zero vector, and returns its
label. The oracle's actual charge is present in the returned report. -/
theorem zero_price_calls_oracle (G : Network n m) (H : ℕ) (oracle : MeteredOracle G H) :
    let r := RawStepWork.solve (fun _ => 0) H oracle
    let q := oracle (fun _ => 0) (fun _ => Nat.zero_le _)
    r.calls = 1 ∧ r.label.val = q.1.label ∧ r.oracleOps = q.2 := by
  unfold RawStepWork.solve
  rw [run]
  have hd := zero_direction G (RawPriceProjection.directionWithWork (fun _ => 0) []).1
  simp only [hd]
  change 1 = 1 ∧
    (oracle (fun e => (stationary (G := G) []).1[e]) _).1.label = _ ∧
    (oracle (fun e => (stationary (G := G) []).1[e]) _).2 = _
  have congrOracle {b b' : Fin G.nE → ℕ} (eq : b = b')
      (hb : ∀ e, b e ≤ RawPriceLoop.limit G.nE H)
      (hb' : ∀ e, b' e ≤ RawPriceLoop.limit G.nE H) :
      (oracle b hb).1.label = (oracle b' hb').1.label ∧ (oracle b hb).2 = (oracle b' hb').2 := by
    subst b'
    exact ⟨rfl, rfl⟩
  exact ⟨rfl, congrOracle (zero_stationary G) _ _⟩

end Multiflow.DoubleClique.ZeroPricingQuery

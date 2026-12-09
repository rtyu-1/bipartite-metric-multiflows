import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkReward
import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkRoles

/-! The endpoint sum of the executed routes has a direct expression in the
local records. Every free end counts once; a private mixed record lowers
the reward by one, counting that record once over its two orientations. -/
namespace Multiflow.DoubleClique.Island.Frozen.WalkTrace

open GeneratorAssembly
variable {n m a : ℕ} {G : Network n m}

private theorem dist_reward {s t : Terminal n m} (ne : s ≠ t) :
    (dist s t : ℝ) = 2 - (if terminalBlue s ≠ terminalBlue t then 1 else 0) := by
  cases s <;> cases t <;> simp_all [dist,terminalBlue] <;> norm_num

private theorem subtype_indicator {X : Type} [Fintype X] {pred : X → Prop}
    [DecidablePred pred] (f : X → ℝ) :
    (∑ p : {x // pred x}, f p.val) = ∑ x, if pred x then f x else 0 := by
  classical
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) _).symm

theorem Input.counted_reward_by_records (A : Input G a) (ok : A.valid = true)
    (P : PortLaws (A.diagram ok))
    (proper : ∀ p (free : A.mate p = none),
      ∀ v ∈ ((A.journey ok p free).path.walk.steps.map Prod.snd).dropLast,
      ∀ s, v ≠ G.terminal s) :
    (RawPaths.rewardUnits (A.countedPaths ok) : ℝ) =
      (∑ p : End a, if A.mate p = none then (1:ℝ) else 0) -
        ∑ i : Fin a, if P.blue (i,false) ≠ P.blue (i,true) then (1:ℝ) else 0 := by
  classical
  let mixed (p : End a) : ℝ := if P.blue p ≠ P.blue (flip p) then 1 else 0
  let privateEnd (p : End a) : ℝ := if A.mate p = none then 1 else 0
  have observed := A.countedPaths_twice_reward ok proper
  have total : 2 * (RawPaths.rewardUnits (A.countedPaths ok) : ℝ) =
      ∑ p : {p : End a // A.mate p = none}, (2 - mixed p.val) := by
    have converted := congrArg (fun t : ℕ => (t : ℝ)) observed
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum] at converted
    refine converted.trans (Finset.sum_congr rfl (fun p _ => ?_))
    have pair := A.journey_pair ok P p.val p.property
    rw [dist_reward pair.1]
    simp only [mixed,not_congr pair.2]
  replace total := total.trans (subtype_indicator (pred := fun p => A.mate p = none)
    (fun p => 2 - mixed p))
  have point (p : End a) :
      (if A.mate p = none then 2 - mixed p else 0) = 2 * privateEnd p - mixed p := by
    by_cases fr : A.mate p = none
    · simp [privateEnd,fr]
    · have same : P.blue p = P.blue (flip p) := by
        by_contra neq
        exact fr (P.mixed_free p neq).1
      simp [privateEnd,mixed,fr,same]
  simp_rw [point] at total
  rw [Finset.sum_sub_distrib,← Finset.mul_sum] at total
  have twice : (∑ p : End a, mixed p) = 2 *
      ∑ i : Fin a, if P.blue (i,false) ≠ P.blue (i,true) then (1:ℝ) else 0 := by
    rw [Fintype.sum_prod_type,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases same : P.blue (i,false) = P.blue (i,true) <;>
      norm_num [Fintype.sum_bool,mixed,flip,same,eq_comm]
  rw [twice] at total
  change _ = (∑ p, privateEnd p) - _
  linarith

end Multiflow.DoubleClique.Island.Frozen.WalkTrace

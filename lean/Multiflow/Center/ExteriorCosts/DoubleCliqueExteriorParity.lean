import Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorPrice

namespace Multiflow.DoubleClique.Island.ExteriorPrice
noncomputable section
open scoped Classical
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}
  (D : FourFork G c v)

/-- Only the physical pins that are true terminals impose restrictions on
which labels can be specified at the ports of an injective star. -/
theorem profile_of_labels (inj : Function.Injective D.neighbor) (U : FourPorts → Site n m)
    (pinned : ∀ i t, D.neighbor i = G.terminal t → U i = natural t) :
    U ∈ Set.range (labels D) := by
  classical
  let f (x : Fin G.nV) : Site n m :=
    if h : ∃ i, D.neighbor i = x then U h.choose else (SaturatedCenter.pin G).val x
  have atRoot (t) : f (G.terminal t) = natural t := by
    unfold f
    split
    next h => exact pinned _ _ h.choose_spec
    next => exact (SaturatedCenter.pin G).property t
  refine ⟨⟨f,atRoot⟩,funext (fun i => ?_)⟩
  have hit : ∃ j, D.neighbor j = D.neighbor i := ⟨i,rfl⟩
  change (if h : ∃ j, D.neighbor j = D.neighbor i then U h.choose else _) = _
  rw [dif_pos hit,inj hit.choose_spec]

def midIndicator : Site n m → ℕ
  | .midpoint _ _ => 1
  | _ => 0

def midpointCount (U : FourPorts → Site n m) := ∑ i, midIndicator (U i)

theorem parity (U : Profile D) (even : InnerEuler G c) :
    ∃ k : ℤ, cost D U = 2 * (k : ℝ) + (midpointCount U.val : ℝ) := by
  let count := ∑ i, if U.val i = .center then 0 else 1
  have rad : star U.val .center + midpointCount U.val = 2 * count := by
    unfold star midpointCount count
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    cases U.val i <;> simp [siteDist,midIndicator]
  obtain ⟨k,hk⟩ := pinnedCost_integer_of_euler c even (D.atSite (minimizingPin D U) .center)
  let q := ∑ t, degree G c (G.terminal t)
  have ceiling : terminalCeiling G c = (q : ℝ) := by simp [terminalCeiling,q]
  have eq := extension_price D U .center
  rw [hk,ceiling] at eq
  have realRad : (star U.val .center : ℝ) + midpointCount U.val = 2 * (count : ℝ) := by exact_mod_cast rad
  refine ⟨(k : ℤ) - q - count,?_⟩
  push_cast
  linarith
end
end Multiflow.DoubleClique.Island.ExteriorPrice

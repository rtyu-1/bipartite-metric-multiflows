import Multiflow.Existence.InternalEdges.DoubleCliqueCutParity
import Multiflow.Existence.InternalEdges.DoubleCliqueLocalTests

/-! Local dual tests on the actual split copies of physical boundary edges.
At half shares the capacities are precisely the doubled integer island data. -/
namespace Multiflow.DoubleClique.CutParity

open Island

variable {n m p q : ℕ} (G : Network n m) (c : Fin G.nE → ℕ)
    (U : Finset (Fin G.nV)) (label : Fin G.nE → Bool → Terminal p q)
    (sleeve : Fin G.nE → Bool)

private noncomputable def copyOf (k : Fin (localNetwork G U label).nE) : Fin G.nE × Bool :=
  (copyNumber G).symm k

noncomputable def shareBase (k : Fin (localNetwork G U label).nE) : ℝ :=
  let z := copyOf G U label k
  let w : ℝ := localCap G c U label k
  if sleeve z.1 then (if z.2 then 0 else 2*w) else w

noncomputable def shareSlope (k : Fin (localNetwork G U label).nE) (e : Fin G.nE) : ℝ :=
  let z := copyOf G U label k
  let w : ℝ := localCap G c U label k
  if e = z.1 then (if sleeve e then (if z.2 then 2*w else -(2*w)) else 0) else 0

noncomputable def shareCap (x : Fin G.nE → ℝ) (k : Fin (localNetwork G U label).nE) : ℝ :=
  affineAmount (shareBase G c U label sleeve k) (shareSlope G c U label sleeve k) x

private theorem shareCap_eval (x : Fin G.nE → ℝ) (k : Fin (localNetwork G U label).nE) :
    let z := copyOf G U label k
    let w : ℝ := localCap G c U label k
    shareCap G c U label sleeve x k =
      if sleeve z.1 then (if z.2 then 2*w*x z.1 else 2*w*(1-x z.1)) else w := by
  simp only [shareCap,affineAmount,shareSlope,shareBase,ite_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  cases sleeve (copyOf G U label k).1 <;> cases (copyOf G U label k).2 <;> simp
  ring

/-- Capacity at a specified original edge and physical copy. -/
theorem shareCap_copy (x : Fin G.nE → ℝ) (e : Fin G.nE) (b : Bool) :
    let k := (copyNumber G) (e,b)
    let w : ℝ := localCap G c U label k
    shareCap G c U label sleeve x k =
      if sleeve e then (if b then 2*w*x e else 2*w*(1-x e)) else w := by
  dsimp only
  rw [shareCap_eval]
  simp [copyOf]

theorem shareCap_half (k : Fin (localNetwork G U label).nE) :
    shareCap G c U label sleeve (fun _ => 1/2) k = localCap G c U label k := by
  rw [shareCap_eval]
  split
  · split <;> ring
  · rfl

theorem shareCap_nonneg (x : Fin G.nE → ℝ) (box : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    (k : Fin (localNetwork G U label).nE) : 0 ≤ shareCap G c U label sleeve x k := by
  rw [shareCap_eval]
  have lo := (box (copyOf G U label k).1).1
  have hi := sub_nonneg.mpr (box (copyOf G U label k).1).2
  split
  · split <;> positivity
  · positivity

/-- Two variable shares always add back to the doubled capacity of the
original edge. Each copy outside the island has zero capacity. -/
theorem shareCap_pair (x : Fin G.nE → ℝ) (e : Fin G.nE) :
    let k := fun b : Bool => (copyNumber G) (e,b)
    shareCap G c U label sleeve x (k true) + shareCap G c U label sleeve x (k false) =
      2 * (localCap G c U label (k true) : ℝ) := by
  dsimp only
  rw [shareCap_eval,shareCap_eval]
  simp only [copyOf,localCap,Equiv.symm_apply_apply,Bool.false_eq_true,
    if_true,if_false]
  by_cases h : (G.edge e).1 ∈ U ∨ (G.edge e).2 ∈ U <;>
    cases sleeve e <;> simp [h] <;> ring

/-- For every share profile in the box the finite halfspaces test actual
path feasibility in this particular physical island, with both sleeve ends
still charged to the original physical edge variable. -/
theorem local_shares_iff (dual : PinnedDuality (localNetwork G U label))
    (x : Fin G.nE → ℝ) (box : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    (target : ℝ) (slope : Fin G.nE → ℝ) :
    Reaches (localNetwork G U label) (shareCap G c U label sleeve x)
      (affineAmount target slope x) ↔
      ∀ f, shareRhs _ (shareBase G c U label sleeve) target f ≤
        (shareRows _ (shareSlope G c U label sleeve) slope).mulVec x f :=
  reaches_iff_shareRows dual _ _ _ _ _ (shareCap_nonneg G c U label sleeve x box)

end Multiflow.DoubleClique.CutParity

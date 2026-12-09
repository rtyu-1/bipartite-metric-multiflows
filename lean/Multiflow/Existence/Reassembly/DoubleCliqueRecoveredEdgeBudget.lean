import Multiflow.Center.Matchings.DoubleCliquePhysicalEventMatching

/-! The physical edge budget seen from one zero component, counting
original records at their undoubled mass and both copies of an edge. -/
namespace Multiflow.DoubleClique.CutParity.Recovery.LocalStocks

open Island
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} (D : LocalStocks G c)
  {sleeve : Fin G.nE → Bool} {x : Fin G.nE → ℝ}

noncomputable def copyUse (U : Component G c) (z : Copies G) : ℝ :=
  ∑ i : Fin (D.stock U).length,
    ((segmentOf ((D.stock U).get i).1).keys.count z : ℝ) * (((D.stock U).get i).2 / 2)

theorem copyUse_eq (U : Component G c) (z : Copies G) :
    D.copyUse U z = load (D.stock U) (copyId G z) / 2 := by
  unfold copyUse
  simp_rw [mul_div_assoc']
  rw [← Finset.sum_div,← recovered_load (D.stock U) z]
  exact congrArg (fun a : ℝ => a/2) (Fin.sum_univ_fun_getElem (D.stock U)
    (fun a => ((segmentOf a.1).keys.count z : ℝ) * a.2))

private theorem capacities (U : Component G c) (e : Fin G.nE) :
    shareCap G c U.val (D.label U) sleeve x (copyId G (e,false)) +
      shareCap G c U.val (D.label U) sleeve x (copyId G (e,true)) =
      if (G.edge e).1 ∈ U.val ∨ (G.edge e).2 ∈ U.val then 2 * (c e : ℝ) else 0 := by
  rw [shareCap_copy,shareCap_copy]
  cases h : sleeve e <;> by_cases live : (G.edge e).1 ∈ U.val ∨ (G.edge e).2 ∈ U.val <;>
    simp [copyId,localCap,h,live] <;> ring

/-- All original uses of an internal edge live on this one component.
On a boundary edge the inequality also holds viewed from either gate. -/
theorem recovered_edge_budget (sat : D.Saturated sleeve x) (U : Component G c) (e : Fin G.nE) :
    D.copyUse U (e,false) + D.copyUse U (e,true) ≤
      if (G.edge e).1 ∈ U.val ∨ (G.edge e).2 ∈ U.val then (c e : ℝ) else 0 := by
  rw [D.copyUse_eq,D.copyUse_eq,← add_div]
  have h := add_le_add (sat.cap U (copyId G (e,false))) (sat.cap U (copyId G (e,true)))
  rw [D.capacities U e] at h
  split_ifs at h ⊢ <;> linarith

/-- The mass of the two copies at an actual boundary arm exactly pays
its original capacity. This includes true-terminal arms. -/
theorem recovered_boundary_full (sat : D.Saturated sleeve x) (U : Component G c) (arm : Arm G U.val) :
    D.copyUse U (arm.edge,false) + D.copyUse U (arm.edge,true) = c arm.edge := by
  classical
  have live : (G.edge arm.edge).1 ∈ U.val ∨ (G.edge arm.edge).2 ∈ U.val := by
    rcases arm.joins with h|h <;> simp [h,arm.gate.property]
  have full (b : Bool) : load (D.stock U) (copyId G (arm.edge,b)) =
      shareCap G c U.val (D.label U) sleeve x (copyId G (arm.edge,b)) := by
    let t := D.label U arm.edge b
    have stub : physicalStub G U.val (D.label U) (copyId G (arm.edge,b)) = some t := by
      rcases arm.joins with h|h <;> simp [t,physicalStub,copyId,h,arm.gate.property,arm.exterior]
    exact (Finset.sum_eq_sum_iff_of_le (fun j _ => sat.cap U j)).mp (sat.roots U t)
      _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,stub⟩)
  rw [D.copyUse_eq,D.copyUse_eq,full,full,← add_div,D.capacities,if_pos live]
  ring

end Multiflow.DoubleClique.CutParity.Recovery.LocalStocks

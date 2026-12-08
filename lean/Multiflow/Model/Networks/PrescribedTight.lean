import Multiflow.Model.Duality.GammaRecovery

namespace Multiflow.Unarmed
open Gamma

/-- Equality for real capacities forces saturation and geodesicity. -/
theorem prescribed_tight {G : Instance} {c : Fin G.nE → ℝ} {d : Commodity → ℝ}
    (F : RealStock G) (nn : ∀ x ∈ F, 0 ≤ x.2) (quota : ∀ k, F.amount k = d k) (cap : ∀ e,F.load e ≤ c e)
    (f : Fin G.nV → Label) (pin : NaturalPins G f) (tight : realMapCost c f = prescribedTarget d) :
    (∀ e, 0 < edgePrice f e → F.load e = c e) ∧
    (∀ x ∈ F, 0 < x.2 → routeLength f x.1 = 4) := by
  let slack (e : Fin G.nE) := (c e - F.load e) * edgePrice f e
  let detour (x : Route G × ℝ) := x.2 * (routeLength f x.1 - 4)
  have se (e) : 0 ≤ slack e := mul_nonneg (sub_nonneg.mpr (cap e)) (Nat.cast_nonneg _)
  have de (x) (mem : x ∈ F) : 0 ≤ detour x :=
    mul_nonneg (nn x mem) (sub_nonneg.mpr (routeLength_ge_four pin x.1))
  have dsum := SaturatedTerminals.sum_ge_entry F detour de
  have mass := quota_sum G F
  simp only [quota] at mass
  have decomp : (F.map detour).sum = (F.map (fun x => x.2 * routeLength f x.1)).sum -
      4 * (F.map Prod.snd).sum := by
    clear dsum de mass quota nn cap se slack
    induction F with
    | nil => simp
    | cons x rest ih =>
      simp only [List.map_cons,List.sum_cons,ih,detour]; ring
  have zero : (∑ e, slack e) + (F.map detour).sum = 0 := by
    unfold realMapCost prescribedTarget at tight
    simp only [slack,sub_mul,Finset.sum_sub_distrib,used_cost,decomp]
    linarith only [tight,mass]
  constructor
  · intro e pos
    have h := Finset.single_le_sum (fun e _ => se e) (Finset.mem_univ e)
    have z : slack e = 0 := by linarith only [se e,h,zero,dsum.1]
    exact (sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (ne_of_gt pos))).symm
  · intro x mem pos
    have h := Finset.sum_nonneg (s := Finset.univ) (fun e _ => se e)
    have z : detour x = 0 := by linarith only [de x mem,dsum.2 x mem,zero,h]
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (ne_of_gt pos))

end Multiflow.Unarmed

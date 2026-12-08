import Multiflow.Existence.Splitting.DoubleCliqueShavingRegion

/-! Along a segment in the ordinary-edge shaving region, the first
obstruction is attained by one original slack-two pin. The same point
has a real saturated physical stock. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island.ShavingRegion
noncomputable section
open scoped Classical
open Finset
variable {n m : ℕ} (B : CenterCase n m centerOrigin)

private theorem first_row {I : Type*} [Finite I] (active : I → Prop) (a d : I → ℝ)
    (start : ∀ i, active i → a i ≤ 1) (slope : ∀ i, 0 ≤ d i)
    (bad : ∃ i, active i ∧ 1 < a i + d i) :
    ∃ (rate : ℝ) (i : I), 0 ≤ rate ∧ rate < 1 ∧ active i ∧ 0 < d i ∧
      a i + rate*d i = 1 ∧ ∀ j, active j → a j + rate*d j ≤ 1 := by
  classical
  letI := Fintype.ofFinite I
  let A := univ.filter (fun i => active i ∧ 0 < d i)
  let stop (i : I) := (1-a i)/d i
  have inc {i} : i ∈ A ↔ active i ∧ 0 < d i := by simp [A]
  obtain ⟨j,aj,above⟩ := bad
  have posj : 0 < d j := by linarith [start j aj]
  have hit := inc.mpr ⟨aj,posj⟩
  obtain ⟨i,hi,low⟩ := A.exists_min_image stop ⟨j,hit⟩
  obtain ⟨ai,ip⟩ := inc.mp hi
  refine ⟨stop i,i,div_nonneg (sub_nonneg.mpr (start _ ai)) ip.le,
    (low j hit).trans_lt ((div_lt_iff₀ posj).mpr (by linarith)),ai,ip,?_,?_⟩
  · dsimp [stop]; field_simp
  · intro k ak
    rcases (slope k).eq_or_lt with dz|dp
    · rw [← dz,mul_zero,add_zero]; exact start _ ak
    · have le := (le_div_iff₀ dp).mp (low k (inc.mpr ⟨ak,dp⟩))
      linarith

open private zero_price_of_slack from Multiflow.Existence.InternalEdges.DoubleCliqueTightIsland
open private value_le_weighted weightedLength interchange tight_of_weighted_eq from Multiflow.Model.Duality.DoubleCliquePrice

theorem tight_routes (δ : Fin B.G.nE → ℝ) (f : Pinned B.G) (F : Stock B.G)
    (hs : pinnedCost B.c f = terminalCeiling B.G B.c + 1) (active : charge B δ f = 1)
    (feas : Feasible B.G B.c F) (sat : SaturatedPairing B.G B.c F)
    (caps : ∀ e, load F e ≤ (B.c e : ℝ) - δ e) :
    (∀ z ∈ F, 0 < z.2 → pathLength (lengthOf f.val) z.1 = dist z.1.src z.1.dst) ∧
    ∀ e, 0 < lengthOf f.val e → load F e = (B.c e : ℝ)-δ e := by
  have adm := pinned_admissible f.val f.property
  have exactPay : value F = ∑ e, lengthOf f.val e * ((B.c e : ℝ) - δ e) := by
    simp only [mul_sub,Finset.sum_sub_distrib]
    change value F = pinnedCost B.c f - charge B δ f
    rw [hs,active,(ceiling_iff_saturated feas).mpr sat]; ring
  have eq : value F = weightedLength (lengthOf f.val) F := by
    apply (value_le_weighted adm F feas.1).antisymm
    rw [interchange,exactPay]
    exact Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (caps e) (adm.1 e))
  refine ⟨tight_of_weighted_eq adm F feas.1 eq,fun e pos => eq_of_le_of_not_lt (caps e) (fun less => ?_)⟩
  exact pos.ne' (zero_price_of_slack _ adm F feas.1 _ caps exactPay less)

def interpolate {G : Network n m} (a d : Fin G.nE → ℝ) (t : ℝ) (e : Fin G.nE) := a e + t * d e

private theorem affine (a d : Fin B.G.nE → ℝ) (t : ℝ) (f : Pinned B.G) :
    charge B (interpolate (G:=B.G) a d t) f = charge B a f + t * charge B d f := by
  simp [charge,interpolate,mul_add,Finset.sum_add_distrib,Finset.mul_sum,mul_left_comm]

theorem stock_or_first_row (dual : PinnedDuality B.G) (a d : Fin B.G.nE → ℝ)
    (an : ∀ e, 0 ≤ a e) (dn : ∀ e, 0 ≤ d e)
    (ordinary : ∀ e, 0 < a e + d e → IsOrdinaryEdge B.G e)
    (total : ∑ e, (a e + d e) ≤ 1)
    (start : ∀ f : Pinned B.G, pinnedCost B.c f = terminalCeiling B.G B.c + 1 → charge B a f ≤ 1) :
    (∃ F : Stock B.G, Feasible B.G B.c F ∧ SaturatedPairing B.G B.c F ∧
      ∀ e, load F e ≤ (B.c e : ℝ) - interpolate (G:=B.G) a d 1 e) ∨
    ∃ (t : ℝ) (f : Pinned B.G) (F : Stock B.G), 0 ≤ t ∧ t < 1 ∧
      pinnedCost B.c f = terminalCeiling B.G B.c + 1 ∧ 0 < charge B d f ∧
      charge B (interpolate (G:=B.G) a d t) f = 1 ∧ Feasible B.G B.c F ∧ SaturatedPairing B.G B.c F ∧
      (∀ e, load F e ≤ (B.c e : ℝ) - interpolate (G:=B.G) a d t e) := by
  classical
  let active (f : Pinned B.G) := pinnedCost B.c f = terminalCeiling B.G B.c + 1
  have stock (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1)
      (rows : ∀ f, active f → charge B a f + t * charge B d f ≤ 1) := by
    let δ := interpolate (G:=B.G) a d t
    have nn e : 0 ≤ δ e := add_nonneg (an e) (mul_nonneg lo (dn e))
    have le e : δ e ≤ a e + d e := by
      exact add_le_add_left (by simpa using mul_le_mul_of_nonneg_right hi (dn e)) _
    exact (ShavingRegion.exact B dual δ nn (fun e h => ordinary _ (h.trans_le (le e)))
      ((Finset.sum_le_sum fun e _ => le e).trans total)).mpr
      (fun f hf => (affine B a d t f).le.trans (rows f hf))
  by_cases ok : ∀ f, active f → charge B a f + charge B d f ≤ 1
  · exact Or.inl (stock 1 (by norm_num) le_rfl (by simpa using ok))
  right
  push_neg at ok
  obtain ⟨t,f,tn,lt,hf,pos,eq,rows⟩ := first_row active (charge B a) (charge B d) start
    (fun g => Finset.sum_nonneg (fun e _ => mul_nonneg ((pinned_admissible g.val g.property).1 e) (dn e))) ok
  obtain ⟨F,valid,sat,cap⟩ := stock t tn lt.le rows
  exact ⟨t,f,F,tn,lt,hf,pos,(affine B a d t f).trans eq,valid,sat,cap⟩

end
end Multiflow.DoubleClique.Island.ShavingRegion

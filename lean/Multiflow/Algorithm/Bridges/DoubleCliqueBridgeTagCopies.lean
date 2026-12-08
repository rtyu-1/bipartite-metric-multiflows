import Multiflow.Existence.Bridges.DoubleCliqueBridgeTagGrid

/-! Exact half-path copy counts at all four physical tags and all old
terminal arms of a saturated bridge completion. -/
namespace Multiflow.DoubleClique.Island
noncomputable section
open scoped Classical
open Sewing
variable {n m : ℕ} (B : UniqueCenterFailure n m)

private theorem far_sum {G : Network n m} (P : List (Route G)) (far : ∀ p∈P, dist p.src p.dst=2) :
    (P.map fun p => dist p.src p.dst).sum=2*P.length := by
  induction P with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,far x List.mem_cons_self,ih (fun p hp => far p (List.mem_cons_of_mem _ hp))]
    simp only [List.length_cons]; omega

theorem saturated_tag_copies {G : Network n m} (c : Fin G.nE → ℕ) (F : Stock G)
    (valid : Feasible G c F) (grid : OnGrid 2 F) (sat : SaturatedPairing G c F) :
    ∃ P : List (Route G), (∀p∈P, dist p.src p.dst=2) ∧
      (∀ j,(P.filter (fun p => p.uses j)).length ≤ 2*c j) ∧
      (∀ j t, (G.edge j).1=G.terminal t ∨ (G.edge j).2=G.terminal t →
        (P.filter (fun p => p.uses j)).length=2*c j) ∧
      (P.length : ℝ)=terminalCeiling G c := by
  obtain ⟨P,supp,hits,score⟩ := grid_edge_copies (by decide : 0<2) F grid
  have far (p) (hp : p∈P) : dist p.src p.dst=2 := by
    obtain ⟨w,hw,wp⟩ := supp p hp
    exact sat.2 _ hw wp
  refine ⟨P,far,fun j => ?_,fun j t edge => ?_,?_⟩
  · have limit := (hits j).le.trans (mul_le_mul_of_nonneg_left (valid.2 j) (by positivity))
    exact_mod_cast limit
  · have full := incident_full_of_terminalLoad valid t (sat.1 t) j edge
    have eq := hits j
    rw [full] at eq
    exact_mod_cast eq
  · rw [far_sum P far,(ceiling_iff_saturated valid).mpr sat] at score
    push_cast at score
    linarith

theorem UniqueCenterFailure.bridge_tag_copies (dual : ∀ H : Network n m, PinnedDuality H) (e : Fin B.G.nE)
    (oe : IsOrdinaryEdge B.G e) (side : Fin B.G.nV → Bool)
    (across : side (B.G.edge e).1 ≠ side (B.G.edge e).2) (closed : ∀ j, j ≠ e → IsOrdinaryEdge B.G j →
      side (B.G.edge j).1=side (B.G.edge j).2) (red : Bool → Fin n) (blue : Bool → Fin m)
    (color : Bool) (free : ∀ b, ¬ GateTight B e (gateVertex e b) (natural (tagRoot red blue b (!color)))) :
    let H := tagNetwork e red blue
    let d := cornerCapacity B.c e color
    ∃ P : List (Route H), (∀p∈P, dist p.src p.dst=2) ∧
      (∀ j,(P.filter (fun p => p.uses j)).length ≤ 2*d j) ∧
      (∀ j t, (H.edge j).1=H.terminal t ∨ (H.edge j).2=H.terminal t →
        (P.filter (fun p => p.uses j)).length=2*d j) ∧ (P.length : ℝ)=terminalCeiling B.G B.c+2 := by
  obtain ⟨F,feas,grid,sat⟩ := B.bridge_tag_saturated dual e oe side across closed red blue color free
  obtain ⟨P,far,cap,full,len⟩ := saturated_tag_copies _ F feas grid sat
  exact ⟨P,far,cap,full,len.trans (corner_terminalCeiling _ _ oe _ _ _)⟩

end
end Multiflow.DoubleClique.Island

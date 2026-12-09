import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeGateChoices
import Multiflow.Model.Duality.DoubleCliqueWeightedUncrossing

/-! On each bank of an ordinary bridge, no midpoint is a tight gate
label. Meet closure then forces every tight natural gate label on that
bank to have the same color. -/
namespace Multiflow.DoubleClique.Island
noncomputable section
open scoped Classical
open private skipEdge price_skip from Multiflow.Center.Matchings.DoubleCliqueCenterTopologyLeafPins
variable {n m : ℕ} (B : UniqueCenterFailure n m)

theorem UniqueCenterFailure.bridge_deleted_bound (dual : PinnedDuality B.G)
    (e : Fin B.G.nE) (v w : Fin B.G.nV) (join : B.G.Joins e v w)
    (ov : CutParity.Ordinary B.G v) (ow : CutParity.Ordinary B.G w) (side : Fin B.G.nV → Bool)
    (sep : side v ≠ side w) (closed : ∀ j, j ≠ e → IsOrdinaryEdge B.G j →
      side (B.G.edge j).1 = side (B.G.edge j).2) (h : Pinned B.G) :
    terminalCeiling B.G B.c ≤ pinnedCost (fun j => if j=e then 0 else B.c j) h := by
  have oe : IsOrdinaryEdge B.G e := by
    rcases join with a|a <;> simp only [IsOrdinaryEdge,a,Prod.fst,Prod.snd]
    · exact ⟨ov,ow⟩
    · exact ⟨ow,ov⟩
  have cross : side (B.G.edge e).1 ≠ side (B.G.edge e).2 := by
    rcases join with a|a
    · simpa [a] using sep
    · simpa [a] using sep.symm
  obtain ⟨F,feas,sat,empty⟩ := B.empty_bridge dual e oe side cross closed
  have valid : Feasible B.G (fun j => if j=e then 0 else B.c j) F := by
    refine ⟨feas.1,fun j => ?_⟩
    by_cases eq : j=e
    · subst j
      simp [empty]
    · simpa [eq] using feas.2 j
  exact ((ceiling_iff_saturated feas).mpr sat).symm.le.trans
    (weakDuality (pinned_admissible h.val h.property) valid)

theorem UniqueCenterFailure.bridge_gate_nomidpoint (dual : PinnedDuality B.G)
    (e : Fin B.G.nE) (v w : Fin B.G.nV) (join : B.G.Joins e v w)
    (ov : CutParity.Ordinary B.G v) (ow : CutParity.Ordinary B.G w) (side : Fin B.G.nV → Bool)
    (sep : side v ≠ side w) (closed : ∀ j, j ≠ e → IsOrdinaryEdge B.G j →
      side (B.G.edge j).1 = side (B.G.edge j).2) (a : Fin n) (b : Fin m) :
    ¬ GateTight B e w (.midpoint a b) := by
  rintro ⟨f,lab,price⟩
  obtain ⟨g,l,r,pay⟩ := B.reset_bridge_pin dual e v w join ov ow side sep closed f price
  have arm : lengthOf g.val e = 1/2 := by
    rw [LeafMetric.arm_price join g,l,r,lab]
    norm_num [siteDist]
  have diff : g ≠ SaturatedCenter.pin B.G := by
    intro same
    have eq := (congrArg (fun f : Pinned B.G => f.val w) same).trans (SaturatedCenter.pin_ordinary ow)
    rw [r,lab] at eq
    contradiction
  have gap := B.price_gap g diff
  have add := price_skip B g e
  change pinnedCost (skipEdge B e) g=_ at pay
  linarith

theorem UniqueCenterFailure.bridge_gate_monochrome (dual : PinnedDuality B.G)
    (e : Fin B.G.nE) (v w : Fin B.G.nV) (join : B.G.Joins e v w)
    (ov : CutParity.Ordinary B.G v) (ow : CutParity.Ordinary B.G w) (side : Fin B.G.nV → Bool)
    (sep : side v ≠ side w) (closed : ∀ j, j ≠ e → IsOrdinaryEdge B.G j →
      side (B.G.edge j).1 = side (B.G.edge j).2) :
    (∀ a, ¬ GateTight B e w (.left a)) ∨ (∀ b, ¬ GateTight B e w (.right b)) := by
  classical
  by_cases lhs : ∀ a, ¬ GateTight B e w (.left a)
  · exact Or.inl lhs
  push_neg at lhs
  obtain ⟨a,f,fl,fp⟩ := lhs
  right
  rintro b ⟨g,gr,gp⟩
  apply B.bridge_gate_nomidpoint dual e v w join ov ow side sep closed a b
  let cap (j : Fin B.G.nE) : ℝ := ((if j=e then 0 else B.c j : ℕ) : ℝ)
  have ok (j) : 0 ≤ cap j := Nat.cast_nonneg _
  have low := B.bridge_deleted_bound dual e v w join ov ow side sep closed
  have tight := (SitePrice.tight_uncross cap ok f g (terminalCeiling B.G B.c) low fp gp).1
  exact ⟨SitePrice.pinMeet f g,by simp [SitePrice.pinMeet,SitePrice.combine,fl,gr,SitePrice.meet],tight⟩

end
end Multiflow.DoubleClique.Island

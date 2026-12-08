import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeGateColor

/-! A unit terminal arm pointing to a non-tight natural label adds one
unit to the minimum on that bank. The integer all-center gap pays for
midpoint labels, and Euler parity handles equality with the chosen root. -/
namespace Multiflow.DoubleClique.Island
noncomputable section
open scoped Classical
open private skipEdge price_skip from Multiflow.Center.Matchings.DoubleCliqueCenterTopologyLeafPins
open private shorePin glue_labels from Multiflow.Center.Matchings.DoubleCliqueCenterTopologyBridge
open private price_expand from Multiflow.Existence.Splitting.DoubleCliqueSleeveRigidity
variable {n m : ℕ} (B : UniqueCenterFailure n m)

private theorem natural_different_fee (p : Site n m) (t : Terminal n m) (diff : p ≠ natural t) :
    (siteDist .center p : ℝ)/2 ≤ gateFee p t := by
  cases p <;> cases t <;> simp_all [natural,gateFee,siteDist,leftPrice,rightPrice] <;>
    (try split_ifs) <;> norm_num at *

private theorem bridge_single_fee (dual : PinnedDuality B.G)
    (e : Fin B.G.nE) (v w : Fin B.G.nV) (join : B.G.Joins e v w)
    (ov : CutParity.Ordinary B.G v) (ow : CutParity.Ordinary B.G w) (side : Fin B.G.nV → Bool)
    (sep : side v ≠ side w) (closed : ∀ j, j ≠ e → IsOrdinaryEdge B.G j →
      side (B.G.edge j).1=side (B.G.edge j).2) (g : Pinned B.G) (base : g.val v=.center)
    (t : Terminal n m) (free : ¬ GateTight B e w (natural t)) :
    terminalCeiling B.G B.c + 1 ≤ pinnedCost (skipEdge B e) g + gateFee (g.val w) t := by
  let p := SaturatedCenter.pin B.G
  have low := B.bridge_deleted_bound dual e v w join ov ow side sep closed g
  change terminalCeiling B.G B.c ≤ pinnedCost (skipEdge B e) g at low
  by_cases same : g=p
  · have h : g.val w=.center := same ▸ SaturatedCenter.pin_ordinary ow
    have fee : gateFee (g.val w) t=1 := by rw [h]; cases t <;> norm_num [gateFee,natural,siteDist]
    linarith
  have gap := B.price_gap g same
  have add := price_skip B g e
  have price := LeafMetric.arm_price join g
  rw [base] at price
  by_cases hit : g.val w=natural t
  · have strict : terminalCeiling B.G B.c < pinnedCost (skipEdge B e) g := by
      refine lt_of_le_of_ne low (fun eq => free ⟨g,hit,eq.symm⟩)
    have eu : InnerEuler B.G B.c := fun x hx => by rw [B.normal.2 x hx]; decide
    obtain ⟨k,hk⟩ := pinnedCost_integer_of_euler B.c eu g
    obtain ⟨k₀,hk₀⟩ := pinnedCost_integer_of_euler B.c eu p
    obtain ⟨F,feas,sat⟩ := B.saturated
    have cp := (SaturatedCenter.pin_minimum F feas sat).2
    change pinnedCost B.c p=_ at cp
    have edge : lengthOf g.val e=1 := by rw [price,hit]; cases t <;> norm_num [natural,siteDist]
    have more : (k₀ : ℝ)+1<(k : ℝ) := by linarith
    have inc : k₀+1<k := by exact_mod_cast more
    have jump : k₀+2 ≤ k := by omega
    have j : (k₀ : ℝ)+2 ≤ (k : ℝ) := by exact_mod_cast jump
    have fee : gateFee (g.val w) t=0 := by rw [hit]; simp [gateFee,(siteDist_eq_zero _ _).mpr rfl]
    linarith
  · have bound := natural_different_fee (g.val w) t hit
    linarith

private theorem bank_totals (e : Fin B.G.nE) (side : Fin B.G.nV → Bool)
    (closed : ∀ j, j ≠ e → IsOrdinaryEdge B.G j → side (B.G.edge j).1=side (B.G.edge j).2)
    (f : Pinned B.G) :
    pinnedCost (skipEdge B e) (shorePin B side false f) + pinnedCost (skipEdge B e) (shorePin B side true f) =
      pinnedCost (skipEdge B e) f + pinnedCost (skipEdge B e) (SaturatedCenter.pin B.G) := by
  classical
  let p := SaturatedCenter.pin B.G
  unfold pinnedCost dualCost
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hit : j=e
  · simp [skipEdge,hit]
  have fixed (x) (no : ¬ CutParity.Ordinary B.G x) : f.val x=p.val x := by
    change ¬ ∀ t, x ≠ B.G.terminal t at no
    push_neg at no
    obtain ⟨t,rfl⟩ := no
    exact (f.property t).trans (p.property t).symm
  have allow : side (B.G.edge j).1=side (B.G.edge j).2 ∨
      f.val (B.G.edge j).1=p.val (B.G.edge j).1 ∨ f.val (B.G.edge j).2=p.val (B.G.edge j).2 := by
    by_cases l : CutParity.Ordinary B.G (B.G.edge j).1
    · by_cases r : CutParity.Ordinary B.G (B.G.edge j).2
      · exact Or.inl (closed j hit ⟨l,r⟩)
      · exact Or.inr (Or.inr (fixed _ r))
    · exact Or.inr (Or.inl (fixed _ l))
  exact glue_labels _ _ _ _ _ _ _ allow

theorem UniqueCenterFailure.bridge_two_fees (dual : PinnedDuality B.G) (e : Fin B.G.nE)
    (oe : IsOrdinaryEdge B.G e) (side : Fin B.G.nV → Bool)
    (across : side (B.G.edge e).1 ≠ side (B.G.edge e).2) (closed : ∀ j, j ≠ e → IsOrdinaryEdge B.G j →
      side (B.G.edge j).1=side (B.G.edge j).2) (f : Pinned B.G) (s t : Terminal n m)
    (ls : ¬ GateTight B e (B.G.edge e).1 (natural s)) (rt : ¬ GateTight B e (B.G.edge e).2 (natural t)) :
    terminalCeiling B.G B.c + 2 ≤ pinnedCost (skipEdge B e) f +
      gateFee (f.val (B.G.edge e).1) s + gateFee (f.val (B.G.edge e).2) t := by
  let v := (B.G.edge e).1
  let w := (B.G.edge e).2
  have edge : B.G.Joins e v w := Or.inl (Prod.eta _).symm
  let q (x) := shorePin B side (side x) f
  have l := bridge_single_fee B dual e w v edge.symm oe.2 oe.1 side across.symm closed (q v)
    (by simp [q,shorePin,show side w ≠ side v from across.symm,SaturatedCenter.pin_ordinary oe.2,w]) s ls
  have r := bridge_single_fee B dual e v w edge oe.1 oe.2 side across closed (q w)
    (by simp [q,shorePin,show side v ≠ side w from across,SaturatedCenter.pin_ordinary oe.1,v]) t rt
  have ll : (q v).val v=f.val v := by simp [q,shorePin]
  have rr : (q w).val w=f.val w := by simp [q,shorePin]
  rw [ll] at l
  rw [rr] at r
  have sums := bank_totals B e side closed f
  have both : pinnedCost (skipEdge B e) (q v) + pinnedCost (skipEdge B e) (q w) =
      pinnedCost (skipEdge B e) f + pinnedCost (skipEdge B e) (SaturatedCenter.pin B.G) := by
    change side v ≠ side w at across
    cases hv : side v <;> cases hw : side w <;> simp_all only [q,ne_eq,Bool.false_eq_true,Bool.true_eq_false,not_false_eq_true,add_comm] <;> contradiction
  obtain ⟨F,feas,sat⟩ := B.saturated
  have cp := (SaturatedCenter.pin_minimum F feas sat).2
  have add := price_skip B (SaturatedCenter.pin B.G) e
  have zero : lengthOf (SaturatedCenter.pin B.G).val e=0 := by
    simp [lengthOf,SaturatedCenter.pin_ordinary oe.1,SaturatedCenter.pin_ordinary oe.2,siteDist]
  change _ ≤ _ + gateFee (f.val v) s + gateFee (f.val w) t
  linarith

end
end Multiflow.DoubleClique.Island

import Multiflow.Center.Matchings.DoubleCliqueCenterGateSeparator
import Multiflow.Algorithm.FlowAssembly.DoubleCliqueTagCut

/-! On an ordinary bridge, a tight pin can be kept on one entire shore
and reset to center on the other. Two distinct same-color tight gate
pins then confine all actual terminal arms of that shore to their metric
interval, even when the bridge is far from every true terminal. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.Island
noncomputable section
open scoped Classical
open private shorePin glue_labels from Multiflow.Center.Matchings.DoubleCliqueCenterTopologyBridge
open private append_walk from Multiflow.Algorithm.FlowAssembly.DoubleCliqueTagCut
variable {n m : ℕ} (B : CenterCase n m centerOrigin)

theorem CenterCase.reset_bridge_pin (dual : PinnedDuality B.G)
    (e : Fin B.G.nE) (v w : Fin B.G.nV) (join : B.G.Joins e v w)
    (ov : CutParity.Ordinary B.G v) (ow : CutParity.Ordinary B.G w) (side : Fin B.G.nV → Bool)
    (sep : side v ≠ side w) (closed : ∀ j, j ≠ e → IsOrdinaryEdge B.G j →
      side (B.G.edge j).1 = side (B.G.edge j).2)
    (f : Pinned B.G) (tight : pinnedCost (fun j => if j=e then 0 else B.c j) f=terminalCeiling B.G B.c) :
    ∃ g : Pinned B.G, g.val v=.center ∧ g.val w=f.val w ∧
      pinnedCost (fun j => if j=e then 0 else B.c j) g=terminalCeiling B.G B.c := by
  classical
  let c (j : Fin B.G.nE) : ℕ := if j=e then 0 else B.c j
  let p := SaturatedCenter.pin B.G
  let q (k : Bool) := shorePin B side k f
  have ordinary : IsOrdinaryEdge B.G e := by
    rcases join with a|a <;> simp only [IsOrdinaryEdge,a,Prod.fst,Prod.snd]
    · exact ⟨ov,ow⟩
    · exact ⟨ow,ov⟩
  have split : side (B.G.edge e).1 ≠ side (B.G.edge e).2 := by
    rcases join with a|a
    · simpa [a] using sep
    · simpa [a] using sep.symm
  obtain ⟨F,valid,sat,empty⟩ := B.empty_bridge dual e ordinary side split closed
  have feasible : Feasible B.G c F := by
    refine ⟨valid.1,fun j => ?_⟩
    by_cases h : j=e
    · subst j
      simp [c,empty]
    · simpa [c,h] using valid.2 j
  have top := (ceiling_iff_saturated valid).mpr sat
  have lower (g : Pinned B.G) : terminalCeiling B.G B.c ≤ pinnedCost c g :=
    top.symm.le.trans (weakDuality (pinned_admissible g.val g.property) feasible)
  have ct : pinnedCost c p = terminalCeiling B.G B.c := by
    rw [← (SaturatedCenter.pin_minimum F valid sat).2]
    unfold pinnedCost dualCost
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j=e
    · subst j
      simp [c,p,lengthOf,SaturatedCenter.pin_ordinary ordinary.1,SaturatedCenter.pin_ordinary ordinary.2,siteDist]
    · simp [c,h,p]
  have sum : pinnedCost c (q false) + pinnedCost c (q true) = pinnedCost c f + pinnedCost c p := by
    unfold pinnedCost dualCost
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hit : j=e
    · simp [c,hit]
    have fixed (x) (no : ¬ CutParity.Ordinary B.G x) : f.val x = p.val x := by
      change ¬ ∀ r, x ≠ B.G.terminal r at no
      push_neg at no
      obtain ⟨r,rfl⟩ := no
      exact (f.property r).trans (p.property r).symm
    have allow : side (B.G.edge j).1 = side (B.G.edge j).2 ∨
        f.val (B.G.edge j).1=p.val (B.G.edge j).1 ∨ f.val (B.G.edge j).2=p.val (B.G.edge j).2 := by
      by_cases l : CutParity.Ordinary B.G (B.G.edge j).1
      · by_cases r : CutParity.Ordinary B.G (B.G.edge j).2
        · exact Or.inl (closed j hit ⟨l,r⟩)
        · exact Or.inr (Or.inr (fixed _ r))
      · exact Or.inr (Or.inl (fixed _ l))
    exact glue_labels _ _ _ _ _ _ _ allow
  change pinnedCost c f = _ at tight
  rw [tight,ct] at sum
  refine ⟨q (side w),by simp [q,shorePin,sep,SaturatedCenter.pin_ordinary ov],by simp [q,shorePin],?_⟩
  change pinnedCost c (q (side w)) = _
  cases side w <;> linarith [lower (q false),lower (q true)]

private theorem transfer {G : Network n m} (P : Fin G.nV → Prop) (xs : PhysicalSteps G)
    {u w} (walk : G.WalksTo u xs w) (start : P u)
    (step : ∀ e ∈ xs.map Prod.fst, ∀ a b, G.Joins e a b → P a → P b) : P w := by
  induction xs generalizing u with
  | nil => exact (show u=w from walk) ▸ start
  | cons z rest ih =>
    exact ih walk.2 (step z.1 (by simp) u z.2 walk.1 start)
      (fun e he => step e (List.mem_cons_of_mem _ he))

theorem CenterCase.bridge_shore_walk (e : Fin B.G.nE) (v w : Fin B.G.nV)
    (join : B.G.Joins e v w) (ow : CutParity.Ordinary B.G w) (side : Fin B.G.nV → Bool)
    (sep : side v ≠ side w) (closed : ∀ j, j ≠ e → IsOrdinaryEdge B.G j →
      side (B.G.edge j).1=side (B.G.edge j).2)
    (x : Fin B.G.nV) (ox : CutParity.Ordinary B.G x) (sx : side x=side w) :
    ∃ xs : PhysicalSteps B.G, B.G.WalksTo w xs x ∧ ∀ j ∈ xs.map Prod.fst, j ≠ e ∧ IsOrdinaryEdge B.G j := by
  let P (z : Fin B.G.nV) := side z=side w → ∃ xs : PhysicalSteps B.G, B.G.WalksTo w xs z ∧
      ∀ j ∈ xs.map Prod.fst, j ≠ e ∧ IsOrdinaryEdge B.G j
  have init : P w := fun _ => ⟨[],rfl,by simp⟩
  obtain ⟨xs,walk,live⟩ := B.conn w x ow ox
  apply (transfer P xs walk init ?_) sx
  intro j hj a b edge was now
  by_cases hit : j=e
  · subst j
    have orient : (a=v ∧ b=w) ∨ (a=w ∧ b=v) := by
      rcases join with h|h <;> rcases edge with k|k <;> rw [h] at k <;>
        obtain ⟨k₁,k₂⟩ := Prod.mk.inj k <;> aesop
    rcases orient with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact init rfl
    · exact (sep now).elim
  · have oj : IsOrdinaryEdge B.G j := (live j hj).2
    have same := closed j hit oj
    have ab : side a=side b := by
      rcases edge with h|h
      · simpa only [h] using same
      · simpa only [h] using same.symm
    obtain ⟨old,go,clean⟩ := was (ab.trans now)
    refine ⟨old++[(j,b)],append_walk old _ go (show B.G.WalksTo a [(j,b)] b from ⟨edge,rfl⟩),?_⟩
    intro k hk
    simp only [List.map_append,List.map_cons,List.map_nil,List.mem_append,List.mem_cons,List.not_mem_nil,
      or_false] at hk
    rcases hk with prev|rfl
    · exact clean k prev
    · exact ⟨hit,oj⟩

/-- Both tight pins are specified only at w. The other endpoint's
original labels are unrestricted. -/
theorem CenterCase.bridge_root_interval (dual : PinnedDuality B.G)
    (e : Fin B.G.nE) (v w : Fin B.G.nV) (join : B.G.Joins e v w) (ov : CutParity.Ordinary B.G v)
    (ow : CutParity.Ordinary B.G w) (side : Fin B.G.nV → Bool) (sep : side v ≠ side w)
    (closed : ∀ j, j ≠ e → IsOrdinaryEdge B.G j → side (B.G.edge j).1=side (B.G.edge j).2)
    (s t : Terminal n m) (apart : dist s t=2) (f g : Pinned B.G)
    (fs : f.val w=natural s) (gt : g.val w=natural t)
    (ftight : pinnedCost (fun j => if j=e then 0 else B.c j) f=terminalCeiling B.G B.c)
    (gtight : pinnedCost (fun j => if j=e then 0 else B.c j) g=terminalCeiling B.G B.c)
    (x : Fin B.G.nV) (ox : CutParity.Ordinary B.G x) (sx : side x=side w)
    (j : Fin B.G.nE) (r : Terminal n m) (jr : B.G.Joins j x (B.G.terminal r)) :
    dist s r + dist t r=2 := by
  obtain ⟨a,ac,aw,ap⟩ := B.reset_bridge_pin dual e v w join ov ow side sep closed f ftight
  obtain ⟨b,bc,bw,bp⟩ := B.reset_bridge_pin dual e v w join ov ow side sep closed g gtight
  obtain ⟨xs,walk,clean⟩ := B.bridge_shore_walk e v w join ow side sep closed x ox sx
  have ne : j ≠ e := by
    intro h
    subst j
    rcases join with a|a <;> rcases jr with b|b <;> rw [a] at b <;> obtain ⟨l,r⟩ := Prod.mk.inj b <;>
      first | exact ov _ l | exact ov _ r | exact ow _ l | exact ow _ r
  exact (B.two_gate_separator dual e v w join s t apart a b ac bc (aw.trans fs) (bw.trans gt) ap bp).2
    x xs walk clean ox j r ne jr

end
end Multiflow.DoubleClique.Island

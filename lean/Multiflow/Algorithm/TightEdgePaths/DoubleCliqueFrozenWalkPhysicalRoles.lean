import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkPrice
import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkRoles

/-! The endpoint laws of a frozen path come from its classified local
record, the original terminal arm and the physical edge it crosses. -/
namespace Multiflow.DoubleClique.Island.Frozen.WalkTrace

open CutParity CutParity.Recovery LocalStocks PortGeometry
open private good from Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenSewing
variable {n m a : ℕ} (B : Instance n m) (D : LocalStocks B.G B.c) (index : Fin a ≃ D.Record)

private theorem segment_fragment {v} (P : Segment B.G (zeroComponent B.G B.c v))
    (cls : SegmentClass B.c P) (s : Bool) :
    ((P.arm s).blue = (P.arm (!s)).blue ∧ Compatible ((P.arm s).role B.c (P.arm s).blue)
      ((P.arm (!s)).role B.c (P.arm (!s)).blue)) ∨
    ((P.arm s).blue ≠ (P.arm (!s)).blue ∧ pricedSleeve B.c (P.arm s).edge = false ∧
      pricedSleeve B.c (P.arm (!s)).edge = false) := by
  have unmarked (u : Arm B.G (zeroComponent B.G B.c v)) {t}
      (h : u.outside = B.G.terminal t) : pricedSleeve B.c u.edge = false := by
    cases eq : pricedSleeve B.c u.edge with
    | false => rfl
    | true =>
      have ordinary := (good B _ eq).1
      rcases u.joins with edge | edge
      · exact False.elim ((ordinary.2 t) (by rw [edge]; exact h))
      · exact False.elim ((ordinary.1 t) (by rw [edge]; exact h))
  cases cls with
  | bank f b t l r _ e1 e2 =>
    cases f <;> cases s <;>
      simp only [Segment.orient,Bool.false_eq_true,if_false,if_true,Segment.reverse] at l r e1 e2 <;>
      simp [Segment.arm,l,r,e1,e2,Compatible]
  | neutral b x y l r _ _ diff e1 e2 =>
    cases s <;> simp [Segment.arm,l,r,e1,e2,Compatible,diff,diff.symm]
  | cross a b _ diff l r =>
    cases s <;> simp [Segment.arm,diff,diff.symm,unmarked _ l,unmarked _ r]

noncomputable def physicalRoles (dual : PinnedDuality B.G) (atom : D.Atomic)
    (sat : D.Saturated (pricedSleeve B.c) (fun _ => 1/2))
    (classes : ∀ r : D.Record, SegmentClass B.c (D.islandSegment r)) :
    PortLaws ((physicalInput B D index).diagram (physical_valid B D index atom sat)) where
  blue p := (nativeArm B D index p).blue
  role p := portRole B D index p
  across p e q found := by
    obtain ⟨col,ports⟩ := matched_roles B D index atom sat dual found
    exact ⟨col,sleeve_fromRoot ports⟩
  terminal p clear s atRoot := by
    obtain ⟨col,ports⟩ := free_roles B D index atom sat dual clear atRoot
    exact ⟨col,terminal_fromRoot ports⟩
  fragment := by
    rintro ⟨i,s⟩
    let P := D.islandSegment (index i)
    have strip (b : Bool) (f : (U : Finset (Fin B.G.nV)) → Arm B.G U → Bool) :
        f _ (nativeArm B D index (i,b)) = f _ (P.arm b) :=
      (D.port_map (recordEnds B D index (i,b)) f).symm
    have roleEq (b : Bool) : portRole B D index (i,b) = (P.arm b).role B.c (P.arm b).blue :=
      (D.port_map (recordEnds B D index (i,b)) (fun _ u => u.role B.c u.blue)).symm
    have col := strip s (fun _ u => u.blue)
    have opp := strip (!s) (fun _ u => u.blue)
    have mark (b : Bool) := strip b (fun _ u => pricedSleeve B.c u.edge)
    rcases segment_fragment B P (classes _) s with h|h
    · exact Or.inl ⟨col.trans (h.1.trans opp.symm),by simpa only [flip,roleEq] using h.2⟩
    · exact Or.inr ⟨fun same => h.1 (col.symm.trans (same.trans opp)),
        (mate_free_iff B D index atom sat _).2 ((mark s).trans h.2.1),
        (mate_free_iff B D index atom sat _).2 ((mark (!s)).trans h.2.2)⟩

end Multiflow.DoubleClique.Island.Frozen.WalkTrace

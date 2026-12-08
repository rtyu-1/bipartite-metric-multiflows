import Multiflow.Algorithm.PathRecovery.DoubleCliqueLocalRecoveryAssembly
import Multiflow.Algorithm.PathRecovery.DoubleCliqueLocalRecoveryTerminal

/-! Terminal-to-terminal middle records. The walk keeps both physical
arms and all original edges of the recovered interior, including their
multiplicities. -/
namespace Multiflow.DoubleClique.CutParity.Recovery

open Island Island.PortGeometry Sewing RealSewing
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}
  (P : Segment G (zeroComponent G c v)) {s t : Terminal n m}

noncomputable def Segment.terminalJourney (left : P.first.outside = G.terminal s)
    (right : P.last.outside = G.terminal t) : Journey G :=
  let arm : Walk G P.first.gate.val P.first.outside := .cons P.first.edge P.first.joins (.nil _)
  ⟨s,t,((arm.castEnd left).reverse).append (P.toOutside.castEnd right)⟩

theorem Segment.terminalJourney_bill (left : P.first.outside = G.terminal s)
    (right : P.last.outside = G.terminal t) (l : Fin G.nE → ℕ) :
    (P.terminalJourney left right).walk.price l =
      l P.first.edge + P.core.original.price l + l P.last.edge := by
  simp [terminalJourney,toOutside,Walk.price,Nat.add_assoc]

theorem Segment.terminalJourney_proper (left : P.first.outside = G.terminal s)
    (right : P.last.outside = G.terminal t) (ne : s ≠ t) :
    (P.terminalJourney left right).Proper := by
  apply proper_of_two_terminal_ends _ ne
  rw [P.terminalJourney_bill, P.core.fee_zero,fee_join P.first.joins,fee_join P.last.joins,
    mark_ordinary (zeroComponent_ordinary G c P.first.gate.property),
    mark_ordinary (zeroComponent_ordinary G c P.last.gate.property),left,right,mark_terminal,mark_terminal]

/-- A cross-color occurrence in a pure island is a complete original
journey. Its two owner arms have the same height and together pay one
unit of terminal distance. -/
theorem Segment.pure_cross_journey (a : Fin n) (b : Fin m)
    (valid : (SegmentKind.cross a b).Valid P) :
    ∃ left : P.first.outside = G.terminal (owner P.first.blue a b),
    ∃ right : P.last.outside = G.terminal (owner P.last.blue a b),
      (P.terminalJourney left right).Proper ∧
      (P.terminalJourney left right).walk.price (cutLength c) =
        cutScale G c * dist (owner P.first.blue a b) (owner P.last.blue a b) := by
  obtain ⟨pure,colors,left,right⟩ := valid
  have labels : owner P.first.blue a b ≠ owner P.last.blue a b ∧
      dist (owner P.first.blue a b) (owner P.last.blue a b) = 1 := by
    cases h : P.first.blue <;> cases j : P.last.blue <;> simp_all [owner,dist]
  have length (arm : Arm G (zeroComponent G c v)) (h : arm.outside = G.terminal (owner arm.blue a b)) :
      cutLength c arm.edge = (minimizers G c).card := by
    have joins := arm.joins
    rw [h] at joins
    exact (arm_price c _ joins).trans ((height_on_island c arm.gate.property _).trans
      (owner_height_at_pure c _ a b pure))
  refine ⟨left,right,P.terminalJourney_proper left right labels.1,?_⟩
  rw [P.terminalJourney_bill, P.core.zero_price,length P.first left,length P.last right,labels.2,cutScale]
  omega

/-- If both neutral ports of a local record are true-terminal arms,
their labels and length are forced by the two actual terminal incidences. -/
theorem Segment.neutral_terminal_journey {blue : Bool} {r u : Terminal n m}
    (valid : (SegmentKind.neutral blue r u).Valid P) (dual : PinnedDuality G)
    (firstWitness : P.first.OriginalWitness) (lastWitness : P.last.OriginalWitness)
    (left : P.first.outside = G.terminal s) (right : P.last.outside = G.terminal t) :
    s = r ∧ t = u ∧ (P.terminalJourney left right).Proper ∧
      (P.terminalJourney left right).walk.price (cutLength c) = cutScale G c * dist s t := by
  obtain ⟨bl,br,cl,cr,apart,lr,rr⟩ := valid
  have hl := P.first.terminal_cases dual firstWitness left
  have hr := P.last.terminal_cases dual lastWitness right
  rw [bl,lr] at hl
  rw [br,rr] at hr
  obtain ⟨rfl,el⟩ := hl.neutral_eq
  obtain ⟨rfl,er⟩ := hr.neutral_eq
  have score : dist r u = 2 := by cases r <;> cases u <;> simp_all [dist,terminalBlue]
  refine ⟨rfl,rfl,P.terminalJourney_proper left right apart,?_⟩
  rw [P.terminalJourney_bill, P.core.zero_price,el,er,score]
  omega

end Multiflow.DoubleClique.CutParity.Recovery

import Multiflow.Algorithm.PathRecovery.DoubleCliqueLocalRecoveryClass

/-! Original terminal arms can end a bank, meet a neutral record directly,
or constitute a seam whose opposite side is the bare terminal. -/
namespace Multiflow.DoubleClique.CutParity.Recovery

open Island Island.PortGeometry
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ}

inductive TerminalArmEnds {T : Type} (t : T) (L N : ℕ) (height : T → ℕ) :
    Option (PortRole T) → Prop where
  | inward (length : L = height t) : TerminalArmEnds t L N height (some (.toward t))
  | gate (length : L = N) : TerminalArmEnds t L N height (some (.neutral t))
  | seam (s : T) (other : s ≠ t) (length : height s + L = 2 * N) :
      TerminalArmEnds t L N height (some (.away s))

private theorem apart {s t : Terminal n m} (col : terminalBlue s = terminalBlue t)
    (ne : s ≠ t) : dist s t = 2 := by cases s <;> cases t <;> simp_all [dist,terminalBlue]

private theorem self_dist (s : Terminal n m) : dist s s = 0 := by cases s <;> simp [dist]

private theorem to_terminal (dual : PinnedDuality G) {e u s z} (t : Terminal n m)
    (h : Crossing c (terminalBlue t) e u (G.terminal t) s z) :
    TerminalArmEnds t (cutLength c e) (cutScale G c) (fun r => rootHeight c r u)
      (role c (terminalBlue t) u (G.terminal t)) := by
  have inc := h.up
  have pos := h.priced
  have ne : s ≠ t := by
    intro eq; subst s
    rw [rootHeight_terminal,self_dist] at inc
    omega
  have norm := (all_minimizers_price c dual).1
  have ends := h.reverse.total
  rw [rootHeight_terminal,rootHeight_terminal,apart h.sourceColor ne] at ends
  have dest : z = t := by
    by_contra diff
    rw [apart h.destinationColor diff] at ends
    omega
  subst z
  have down := h.down
  have sum := h.total
  rw [rootHeight_terminal,self_dist] at down
  rw [h.outward_role]
  split_ifs
  · apply TerminalArmEnds.seam _ ne
    change rootHeight c s u + cutLength c e = 2 * cutScale G c
    omega
  · apply TerminalArmEnds.inward
    change cutLength c e = rootHeight c t u
    omega
  · exact .gate (by omega)

/-- All three cases use the actual terminal outside this arm and the
height at the original zero-component base. -/
theorem Arm.terminal_cases (dual : PinnedDuality G) {base}
    (arm : Arm G (zeroComponent G c base)) (original : arm.OriginalWitness)
    {t : Terminal n m} (endpt : arm.outside = G.terminal t) :
    TerminalArmEnds t (cutLength c arm.edge) (cutScale G c) (fun r => rootHeight c r base)
      (arm.role c arm.blue) := by
  have heights : (fun r => rootHeight c r base) = (fun r => rootHeight c r arm.gate.val) :=
    funext (fun r => (height_on_island c arm.gate.property r).symm)
  rw [heights]
  rcases original with ⟨s,z,h⟩|⟨a,d,pure,who⟩
  · have blue : arm.blue = terminalBlue t := by unfold Arm.blue; rw [endpt,actualColor_terminal]
    rw [blue,endpt] at h
    unfold Arm.role
    rw [blue,endpt]
    exact to_terminal dual t h
  · have ownerEq := G.terminal_injective (who.symm.trans endpt)
    have hp := arm_price c t (show G.Joins arm.edge arm.gate.val (G.terminal t) by rw [← endpt]; exact arm.joins)
    have fixed : ∀ f ∈ minimizers G c, f.val arm.gate.val = .midpoint a d :=
      fun f hf => (zeroComponent_constant G c arm.gate.property f hf).symm.trans (pure f hf)
    have roleT := pure_owner_role c dual arm.blue a d fixed
    rw [← who,ownerEq] at roleT
    unfold Arm.role
    rw [roleT]
    exact .inward hp

theorem TerminalArmEnds.toward_eq {T : Type} {t r : T} {L N} {d : T → ℕ}
    (h : TerminalArmEnds t L N d (some (.toward r))) : r = t ∧ L = d r := by
  cases h with | inward l => exact ⟨rfl,l⟩

theorem TerminalArmEnds.neutral_eq {T : Type} {t r : T} {L N} {d : T → ℕ}
    (h : TerminalArmEnds t L N d (some (.neutral r))) : r = t ∧ L = N := by
  cases h with | gate l => exact ⟨rfl,l⟩

theorem TerminalArmEnds.away_eq {T : Type} {t r : T} {L N} {d : T → ℕ}
    (h : TerminalArmEnds t L N d (some (.away r))) : r ≠ t ∧ d r + L = 2 * N := by
  cases h with | seam _ ne len => exact ⟨ne,len⟩

end Multiflow.DoubleClique.CutParity.Recovery

import Multiflow.Algorithm.TightEdgePaths.DoubleCliqueFrozenWalkReader
import Multiflow.Algorithm.PathRecovery.DoubleCliqueLocalRecoveryTerminal
import Multiflow.Existence.Reassembly.DoubleCliquePortGeometrySewing

/-! A terminal label can be followed along an entire open chain using just
one predicate on port roles. It holds at the entering end of each atom,
fails at its exit, and holds again after crossing a physical seam. -/
namespace Multiflow.DoubleClique.Island.Frozen.WalkTrace

open PortGeometry CutParity.Recovery
variable {T : Type} {n m a : ℕ} {G : Network n m} {D : Diagram G a}

def FromRoot (s : T) : Option (PortRole T) → Prop
  | some (.toward t) | some (.neutral t) => t = s
  | some (.away t) => t ≠ s
  | none => False

theorem terminal_fromRoot {t : T} {L N : ℕ} {d : T → ℕ} {r : Option (PortRole T)}
    (h : TerminalArmEnds t L N d r) : FromRoot t r := by
  cases h <;> simp_all [FromRoot]

theorem sleeve_fromRoot {L N : ℕ} {du dv : T → ℕ} {x y : Option (PortRole T)}
    (h : SleeveEnds L N du dv x y) (s : T) :
    ¬FromRoot s x → FromRoot s y := by
  classical
  cases h <;> simp_all [FromRoot]
  intros
  subst_vars
  exact Ne.symm (by assumption)

private theorem compatible_leaves {x y : Option (PortRole T)} (h : Compatible x y) (s : T) :
    FromRoot s x → ¬ FromRoot s y := by
  cases x with
  | none => simp [FromRoot]
  | some x =>
    cases y with
    | none => simp [FromRoot]
    | some y =>
      cases x <;> cases y <;> simp_all [FromRoot,Compatible]
      intros
      subst_vars
      exact Ne.symm (by assumption)

structure PortLaws (D : Diagram G a) where
  blue : End a → Bool
  role : End a → Option (PortRole (Terminal n m))
  fragment (p : End a) :
    (blue p = blue (flip p) ∧ Compatible (role p) (role (flip p))) ∨
    (blue p ≠ blue (flip p) ∧ D.seam p = none ∧ D.seam (flip p) = none)
  across (p : End a) (e : Fin G.nE) (q : End a) (paired : D.seam p = some (e,q)) :
    blue p = blue q ∧ ∀ s, ¬ FromRoot s (role p) → FromRoot s (role q)
  terminal (p : End a) (free : D.seam p = none) (s : Terminal n m)
    (atRoot : D.gate p = G.terminal s) : blue p = terminalBlue s ∧ FromRoot s (role p)

namespace PortLaws
variable (P : PortLaws D)

/-- The two ends of a mixed-color record are private, so it is a whole
chain of its own in either orientation. -/
theorem mixed_free (p : End a) (mixed : P.blue p ≠ P.blue (flip p)) :
    D.seam p = none ∧ D.seam (flip p) = none :=
  (P.fragment p).elim (fun h => (mixed h.1).elim) And.right

private theorem pure_chain {p q : End a} (c : Chain D p q) (s : Terminal n m)
    (pure : P.blue p = P.blue (flip p)) (entry : FromRoot s (P.role p)) :
    P.blue p = P.blue q ∧ ¬ FromRoot s (P.role q) := by
  induction c with
  | last p _ =>
    exact ⟨pure,compatible_leaves ((P.fragment p).resolve_right (fun h => h.1 pure)).2 s entry⟩
  | @next p u t e h tail ih =>
    have leave := compatible_leaves ((P.fragment p).resolve_right (fun h => h.1 pure)).2 s entry
    have edge := P.across (flip p) e u h
    have mono : P.blue u = P.blue (flip u) := by
      by_contra diff
      have back := D.symmetric _ _ _ h
      rw [(P.mixed_free u diff).1] at back
      contradiction
    have later := ih mono (edge.2 s leave)
    exact ⟨pure.trans (edge.1.trans later.1),later.2⟩

/-- A traced chain always joins different original terminals. The color
of the far terminal changes exactly on a single private mixed record. -/
theorem terminal_pair {p q : End a} (c : Chain D p q) (free : D.seam p = none)
    (s t : Terminal n m) (start_at : D.gate p = G.terminal s) (end_at : D.gate q = G.terminal t) :
    s ≠ t ∧ (terminalBlue s = terminalBlue t ↔ P.blue p = P.blue (flip p)) := by
  have start := P.terminal p free s start_at
  have finish := P.terminal q c.free_end t end_at
  by_cases pure : P.blue p = P.blue (flip p)
  · obtain ⟨same,apart⟩ := P.pure_chain c s pure start.2
    exact ⟨fun eq => apart (eq.symm ▸ finish.2),
      ⟨fun _ => pure,fun _ => start.1.symm.trans (same.trans finish.1)⟩⟩
  · have done_ : q = flip p := by
      cases c with
      | last => rfl
      | next e h _ => rw [(P.mixed_free p pure).2] at h; contradiction
    have diff : terminalBlue s ≠ terminalBlue t := fun eq =>
      pure (start.1.trans (eq.trans (finish.1.symm.trans (congrArg P.blue done_))))
    exact ⟨fun eq => diff (congrArg terminalBlue eq),iff_of_false diff pure⟩

end PortLaws

theorem Input.journey_pair (A : Input G a) (ok : A.valid = true) (P : PortLaws (A.diagram ok))
    (p : End a) (free : A.mate p = none) :
    let j := A.journey ok p free
    j.first ≠ j.last ∧ (terminalBlue j.first = terminalBlue j.last ↔ P.blue p = P.blue (flip p)) := by
  let j := A.journey ok p free
  exact P.terminal_pair j.path free j.first j.last j.first_at j.last_at

end Multiflow.DoubleClique.Island.Frozen.WalkTrace

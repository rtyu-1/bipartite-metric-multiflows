import Multiflow.Center.Configuration.DoubleCliqueCenterTerminalCount
import Multiflow.Algorithm.FlowAssembly.DoubleCliqueTaggedPartners
import Multiflow.Algorithm.FlowAssembly.DoubleCliqueTagTransport

/-! A color whose terminal arms all end at one ordinary vertex can only
use two-edge routes through that vertex. Other same-color routes cannot
use any of these physical arms. -/
namespace Multiflow.DoubleClique.Island
open CutParity
open scoped Classical
variable {n m : ℕ} {G : Network n m}

def GateForColor (G : Network n m) (v : Fin G.nV) (k : Bool) : Prop :=
  ∀ (e : Fin G.nE) (x : Fin G.nV) (t : Terminal n m),
    G.Joins e x (G.terminal t) → terminalBlue t = k → x = v

theorem UniqueCenterFailure.gate_of_arms (B : UniqueCenterFailure n m)
    {v : Fin B.G.nV} {k : Bool}
    (arms : ∀ x, Ordinary B.G x → x ≠ v → ∀ e t, B.G.Joins e x (B.G.terminal t) →
       terminalBlue t ≠ k) : GateForColor B.G v k := by
  intro e x t j color
  have ord : Ordinary B.G x := by
    intro r hr
    have no := B.noDirect e r t (hr ▸ j)
    simp [B.one] at no
  by_contra ne
  exact arms x ord ne e t j color

private theorem visit_last_gate {v : Fin G.nV} {k : Bool} (gate : GateForColor G v k)
    (t : Terminal n m) (color : terminalBlue t = k)
    (xs : List (Fin G.nE × Fin G.nV)) {w : Fin G.nV}
    (walk : G.WalksTo w xs (G.terminal t)) (more : xs ≠ []) :
    v ∈ w :: xs.map Prod.snd := by
  induction xs generalizing w with
  | nil => exact (more rfl).elim
  | cons a xs ih =>
    by_cases empty : xs = []
    · subst xs
      have atEnd : a.2 = G.terminal t := walk.2
      exact List.mem_cons.mpr (Or.inl (gate a.1 w t (atEnd ▸ walk.1) color).symm)
    · exact List.mem_cons_of_mem _ (ih walk.2 empty)

/-- The first and last arms of this color meet at the same site. Any
additional step would visit the site twice, violating path simplicity. -/
theorem GateForColor.two_edges {v : Fin G.nV} {k : Bool} (gate : GateForColor G v k)
    (ord : Ordinary G v) (p : Route G) (src : terminalBlue p.src = k)
    (dst : terminalBlue p.dst = k) :
    ∃ a b, p.steps = [(a,v),(b,G.terminal p.dst)] ∧
      G.Joins a v (G.terminal p.src) ∧ G.Joins b v (G.terminal p.dst) := by
  have walk := p.walksTo
  have simple := p.simple
  cases cut : p.steps with
  | nil =>
    rw [cut] at walk
    exact (p.distinct (G.terminal_injective walk)).elim
  | cons a rest =>
    rw [cut] at walk simple
    have first := walk.1
    have eq := gate a.1 a.2 p.src first.symm src
    cases rest with
    | nil => exact (ord p.dst (eq.symm.trans walk.2)).elim
    | cons b xs =>
      have tail := walk.2.2
      have clear : a.2 ∉ b.2 :: xs.map Prod.snd :=
        (List.nodup_cons.mp (List.nodup_cons.mp simple).2).1
      have empty : xs = [] := by
        by_contra more
        exact clear (eq ▸ visit_last_gate gate p.dst dst xs tail more)
      subst xs
      have last : b.2 = G.terminal p.dst := tail
      refine ⟨a.1,b.1,?_,eq ▸ first.symm,?_⟩
      · simp [← eq,← last]
      · exact eq ▸ last ▸ walk.2.1

noncomputable def GateForColor.mask (G : Network n m) (v : Fin G.nV) (k : Bool)
    (e : Fin G.nE) : Bool :=
  if ∃ t, G.Joins e v (G.terminal t) ∧ terminalBlue t = k then k else !k

/-- On every same-part terminal route, all physical edges receive the
route's color. A terminal arm can be used only by a path ending there. -/
theorem GateForColor.used_color {v : Fin G.nV} {k : Bool} (gate : GateForColor G v k)
    (ord : Ordinary G v) (p : Route G) (reward : dist p.src p.dst = 2)
    (e : Fin G.nE) (used : p.uses e = true) :
    GateForColor.mask G v k e = terminalBlue p.src := by
  have same : terminalBlue p.src = terminalBlue p.dst := by
    cases h : p.src <;> cases j : p.dst <;> simp_all [dist,terminalBlue]
  by_cases owns : terminalBlue p.src = k
  · obtain ⟨a,b,steps,left,right⟩ := gate.two_edges ord p owns (same.symm.trans owns)
    have mem := List.contains_iff_mem.mp used
    change e ∈ p.steps.map Prod.fst at mem
    simp [steps] at mem
    have hit : ∃ t, G.Joins e v (G.terminal t) ∧ terminalBlue t = k := by
      rcases mem with rfl | rfl
      · exact ⟨_,left,owns⟩
      · exact ⟨_,right,same.symm.trans owns⟩
    simp [mask,owns,hit]
  · have miss : ¬ ∃ t, G.Joins e v (G.terminal t) ∧ terminalBlue t = k := by
      rintro ⟨t,j,h⟩
      rcases end_of_used_arm p j used with rfl | rfl
      · exact owns h
      · exact owns (same.trans h)
    simp only [mask,if_neg miss]
    cases k <;> cases hg : terminalBlue p.src <;> simp_all

end Multiflow.DoubleClique.Island

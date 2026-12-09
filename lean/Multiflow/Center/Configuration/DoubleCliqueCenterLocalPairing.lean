import Multiflow.Center.Matchings.DoubleCliqueCenterArmCycles
import Multiflow.Center.Configuration.DoubleCliqueCenterTerminalCount

/-! If no ordinary vertex has precisely one terminal arm, all terminal
edges can be saturated by length-two paths without using ordinary edges.
Thus an actual minimal obstruction must have a singleton physical arm. -/
namespace Multiflow.DoubleClique.Island
noncomputable section
open scoped Classical
open CutParity
variable {n m : ℕ} {G : Network n m}

namespace TerminalArmEdge
abbrev Index (G : Network n m) := {e : Fin G.nE // TerminalArmEdge G e}

def base (a : Index G) : Fin G.nV := Classical.choose a.property
def root (a : Index G) : Terminal n m := Classical.choose (Classical.choose_spec a.property)

theorem ordinary (a : Index G) : Ordinary G (base a) :=
  (Classical.choose_spec (Classical.choose_spec a.property)).1

theorem joins (a : Index G) : G.Joins a.val (base a) (G.terminal (root a)) :=
  (Classical.choose_spec (Classical.choose_spec a.property)).2

theorem base_eq (a : Index G) {v t} (ov : Ordinary G v) (join : G.Joins a.val v (G.terminal t)) :
    base a = v := (unique_site (ordinary a) ov (joins a) join).1

end TerminalArmEdge

/-- Some ordinary vertex has exactly one physical terminal arm. -/
theorem UniqueCenterFailure.single_terminal_arm (B : UniqueCenterFailure n m)
    (dual : ∀ H : Network n m, PinnedDuality H) :
    ∃ v, Ordinary B.G v ∧ ∃! e : Fin B.G.nE, ∃ t, B.G.Joins e v (B.G.terminal t) := by
  classical
  let A := TerminalArmEdge.Index B.G
  let base : A → Fin B.G.nV := TerminalArmEdge.base
  have isolated : ∃ v, ∃! a : A, base a = v := by
    by_contra! none
    obtain ⟨σ,same,diff⟩ := ArmCycles.rotate_fibers base none
    let edge : A ↪ Fin B.G.nE := ⟨Subtype.val,Subtype.val_injective⟩
    have rew (a : A) : dist (TerminalArmEdge.root a) (TerminalArmEdge.root (σ a)) = 2 :=
      B.distinct_same_color_arms dual (TerminalArmEdge.ordinary a)
        (edge a) (edge (σ a)) (edge.injective.ne (Ne.symm (diff a))) _ _
        (TerminalArmEdge.joins a) (by
          change B.G.Joins (edge (σ a)) (base a) _
          rw [← same a]
          exact TerminalArmEdge.joins (σ a))
    obtain ⟨F,w,val,actual⟩ := ArmCycles.stock edge base TerminalArmEdge.root
      TerminalArmEdge.ordinary TerminalArmEdge.joins σ same rew diff
    have valid : Feasible B.G B.c F := by
      refine ⟨fun a ha => ?_,fun e => ?_⟩
      · rw [w a ha]
        norm_num
      · rw [actual,B.one]
        split <;> norm_num
    exact B.bad ⟨F,⟨valid,fun H hH => (value_le_ceiling hH).trans_eq (B.terminal_count.trans val.symm)⟩,
      fun a ha => ⟨1,by rw [w a ha]; norm_num⟩⟩
  obtain ⟨v,a,atV,unique⟩ := isolated
  subst v
  have ov := TerminalArmEdge.ordinary a
  refine ⟨base a,ov,a.val,⟨_,TerminalArmEdge.joins a⟩,?_⟩
  rintro e ⟨t,join⟩
  let b : A := ⟨e,base a,t,ov,join⟩
  exact congrArg Subtype.val (unique b (TerminalArmEdge.base_eq b ov join))

end
end Multiflow.DoubleClique.Island

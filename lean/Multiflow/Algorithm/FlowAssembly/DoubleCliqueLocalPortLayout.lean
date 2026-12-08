import Multiflow.Existence.Reassembly.DoubleCliqueCanonicalRounding
import Multiflow.Algorithm.FlowAssembly.DoubleCliqueLocalEdgePartition

/-! The canonical rounding theorem with local reciprocal port data.
Inactive edges have no chosen cyclic order or direction. -/
namespace Karzanov.DoubleClique.CanonicalCuts
open Island CutParity
open scoped Classical
variable {n m : ℕ} {G : Network n m} {A B : Type*}

/-- Local port classification on the unit physical graph. A site of
type A has profile AAA and a site of type B has profile ABB. -/
structure LocalPorts (G : Network n m) (A B : Type*) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] where
  site : (A ⊕ B) ↪ Fin G.nV
  ordinary : ∀ v, Ordinary G (site v)
  root : A ⊕ B → Terminal n m
  arm : (A ⊕ B) ↪ Fin G.nE
  armEdge : ∀ v, G.Joins (arm v) (site v) (G.terminal (root v))
  active : Fin G.nE → Bool
  left : ActiveEdge arm active → A ⊕ B
  right : ActiveEdge arm active → A ⊕ B
  activeEdge : ∀ e, G.Joins e.val (site (left e)) (site (right e))
  activeDegree : ∀ v,
    (∑ e, ((if left e = v then 1 else 0) + (if right e = v then 1 else 0))) =
      (match v with | .inl _ => 3 | .inr _ => 1 : ℕ)
  same : ∀ e, terminalBlue (root (left e)) = terminalBlue (root (right e))
  different : ∀ e, root (left e) ≠ root (right e)
  first : InactiveEdge arm active → B
  last : InactiveEdge arm active → B
  inactiveEdge : ∀ e, G.Joins e.val (site (.inr (first e))) (site (.inr (last e)))
  inactiveDegree : ∀ v,
    (∑ e, ((if first e = v then 1 else 0) + (if last e = v then 1 else 0))) = (2:ℕ)
  opposite : ∀ e, terminalBlue (root (.inr (first e))) ≠ terminalBlue (root (.inr (last e)))
  neighbors : ∀ i j, i ≠ j → ∀ x v y,
    Ends first last i x v → Ends first last j v y → root (.inr x) ≠ root (.inr y)

namespace LocalPorts
variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (P : LocalPorts G A B)

/-- The original arms and local classifications determine a canonical
layout. The cycle permutation and global physical edge indexing are
constructed inside the proof. -/
theorem layout : Nonempty (Layout G A B (ActiveEdge P.arm P.active)) := by
  classical
  obtain ⟨tail,head,orient⟩ := orient_inactive P.first P.last P.inactiveDegree
  let next := tail.symm.trans head
  have step (i : B) : Ends P.first P.last (tail.symm i) i (next i) := by
    simpa only [next,Equiv.trans_apply,Equiv.apply_symm_apply] using orient (tail.symm i)
  have edgeInfo (e) (x y : B) (ordered : Ends P.first P.last e x y) :
      G.Joins e.val (P.site (.inr x)) (P.site (.inr y)) ∧
        terminalBlue (P.root (.inr y)) ≠ terminalBlue (P.root (.inr x)) := by
    rcases ordered with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨P.inactiveEdge e,(P.opposite e).symm⟩
    · exact ⟨(P.inactiveEdge e).symm,P.opposite e⟩
  have notSame i := (edgeInfo _ _ _ (step i)).2
  have bits : ∀ a b : Bool, a ≠ b → a = !b := by decide
  have alt (i : B) : terminalBlue (P.root (.inr (next i))) = !terminalBlue (P.root (.inr i)) :=
    bits _ _ (notSame i)
  let native := (Equiv.sumCongr (Equiv.refl (A ⊕ B)) (Equiv.sumCongr (Equiv.refl _) tail.symm)).trans
    (nativeEdges P.arm P.active)
  refine ⟨⟨P.site,P.ordinary,P.root,P.left,P.right,next,native,P.armEdge,P.activeEdge,?_,
    P.activeDegree,P.same,P.different,alt,?_⟩⟩
  · intro i
    change G.Joins (tail.symm i).val (P.site (.inr i)) (P.site (.inr (next i)))
    exact (edgeInfo _ _ _ (step i)).1
  · intro i
    apply P.neighbors (tail.symm i) (tail.symm (next i)) _ i (next i) (next (next i)) (step i) (step (next i))
    intro eq
    exact notSame i (congrArg (fun v => terminalBlue (P.root (.inr v))) (tail.symm.injective eq).symm)

include P in
/-- Local AAA/ABB port data suffices to construct a half-grid optimum,
including an instance whose inactive subgraph has several components. -/
theorem gridOpt (dual : PinnedDuality G) (red : EulerBound 2 m 1) (blue : EulerBound 2 n 1) :
    GridOpt G (fun _ => 1) 2 := by
  obtain ⟨L⟩ := P.layout
  exact L.gridOpt dual red blue

end LocalPorts
end Karzanov.DoubleClique.CanonicalCuts

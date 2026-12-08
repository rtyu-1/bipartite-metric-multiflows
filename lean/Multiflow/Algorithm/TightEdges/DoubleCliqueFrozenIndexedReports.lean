import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenLocalNetworkIndex
import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenCompactSolve

/-! Run the compact local solvers on the indexed physical copies, then
interpret their original numerical rows in the canonical local graph. -/
namespace Multiflow.DoubleClique.Island.Frozen.LocalNetworkIndex
open AlgorithmArithmeticSparse LocalReports
variable {p q : Nat} {G H : Network p q}

private def restore {H G : Network p q} {d : Fin H.nE→Nat} {c : Fin G.nE→Nat}
    (h : H=G) (cap : HEq d c) (x : Checked H d) : Checked G c := by
  cases h;cases cap;exact x

def centerOn (hn : 0<p) (hm : 0<q) (H : Network p q) (d : Fin H.nE→Nat)
    (h : H=G) {c : Fin G.nE→Nat} (cap : HEq d c)
    (unit : ∀e,c e≤1) (eu : InnerEuler G c) (sat : Saturates G c) (owns : HasOwner G c) :
    Work (Checked G c) := by
  have map (F : (K : Network p q)→(Fin K.nE→Nat)→Prop) (x : F G c) : F H d := by
    cases h; cases cap; exact x
  let r := CompactEdges.center (G:=H) hn hm d (map (fun _ c => ∀e,c e≤1) unit)
    (map InnerEuler eu) (map Saturates sat) (map HasOwner owns)
  exact ⟨restore h cap r.value,r.ops⟩

theorem centerOn_eq (hn : 0<p) (hm : 0<q) (H : Network p q) (d : Fin H.nE→Nat)
    (h : H=G) {c : Fin G.nE→Nat} (cap : HEq d c)
    (unit : ∀e,c e≤1) (eu : InnerEuler G c) (sat : Saturates G c) (owns : HasOwner G c) :
    centerOn hn hm H d h cap unit eu sat owns=CompactEdges.center hn hm c unit eu sat owns := by
  cases h;cases cap;rfl

def midpointOn {G : Network 2 2} (H : Network 2 2) (d : Fin H.nE→Nat)
    (h : H=G) {c : Fin G.nE→Nat} (cap : HEq d c) (unit : ∀e,c e≤1) (eu : InnerEuler G c) :
    Work (Checked G c) := by
  have u : ∀e,d e≤1 := by cases h;cases cap;exact unit
  have v : InnerEuler H d := by cases h;cases cap;exact eu
  let r := CompactEdges.midpoint H d u v
  exact ⟨restore h cap r.value,r.ops⟩

theorem midpointOn_eq {G : Network 2 2} (H : Network 2 2) (d : Fin H.nE→Nat)
    (h : H=G) {c : Fin G.nE→Nat} (cap : HEq d c) (unit : ∀e,c e≤1) (eu : InnerEuler G c) :
    midpointOn H d h cap unit eu=CompactEdges.midpoint G c unit eu := by
  cases h;cases cap;rfl

end Multiflow.DoubleClique.Island.Frozen.LocalNetworkIndex

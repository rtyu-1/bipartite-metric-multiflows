import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeLargeForkClosure
import Multiflow.Complexity.Recursion.DoubleCliqueBridgeBilateralWork

/-! The larger recursive call receives the particular plan chosen by the
smaller shore. Its callback can use the stored exclusions for exactly this
terminal. The arithmetic bound charges only the call that actually ran. -/
namespace Multiflow.DoubleClique.Island.BridgeSelectedCall
open AlgorithmArithmeticSparse BridgeRouting BridgeSew BridgePacketRead BridgeSparseProbe BridgeLargeTag
open BridgeCountSchedule (Outcome)
open private sameColor far_symm from Multiflow.Algorithm.Bridges.DoubleCliqueBridgeSchedule
open private linkLeft from Multiflow.Algorithm.Bridges.DoubleCliqueBridgeSparseProbe
open private Covers from Multiflow.Algorithm.Bridges.DoubleCliqueBridgeBilateral
variable {n m : ℕ} {G : Network n m} {cl cr : Fin G.nE → ℕ} {x y : Fin G.nV} {P Q : Tight n m}

def completeAt (left : Read G cl x P) :
    (z : Plan G cl x P Q) → Work (ShoreData G cr y z.tag) → Work (Outcome G cl cr x y)
  | .link L eq _, r => r.bind fun R => ⟨linkLeft L R rfl eq,0⟩
  | .close L ne _ _ clear, r =>
    r.bind fun R =>
      if eq : R.root false=R.root true then
        (left (R.root false) (clear _ (sameColor (R.far false)))).bind fun K =>
          ⟨.link K R (by intro i; cases i; exact far_symm (K.far false); simpa only [←eq] using far_symm (K.far true)),0⟩
      else ⟨.close (BridgePacketRead.close L ne) (BridgePacketRead.close R eq),0⟩

theorem completeAt_eq (left : Read G cl x P) (right : Read G cr y Q) (z : Plan G cl x P Q) :
    completeAt left z (right z.tag z.free)=z.complete left right := by cases z <;> rfl

variable (hn : 2≤n) (hm : 2≤m) (sp : Sparse P) (sq : Sparse Q)
    (checkP : ∀ t,Probe (P t)) (checkQ : ∀ t,Probe (Q t))
    (mono : ∀ a,P a → ∀ b,P b → a.isLeft=b.isLeft)
    (left : Read G cl x P) (covers : ∀ s (L : ShoreData G cl x s),Covers s L P)
    (right : ∀ z : Plan G cl x P Q,Work (ShoreData G cr y z.tag))

def run : Work (Outcome G cl cr x y) :=
  (prepare hn hm sp sq checkP checkQ mono left covers).bind fun z => completeAt left z (right z)

theorem run_ops (available : ∀ t,¬Q t → Nonempty (ShoreData G cr y t))
    (a b p q : ℕ) (lp : ∀ t,(checkP t).ops≤p) (rq : ∀ t,(checkQ t).ops≤q)
    (la : ∀ t h,(left t h).ops≤a)
    (rb : (right (prepare hn hm sp sq checkP checkQ mono left covers).value).ops≤b) :
    (run hn hm sp sq checkP checkQ mono left covers right).ops≤4*p+2*q+3*a+b := by
  classical
  let w := prepare hn hm sp sq checkP checkQ mono left covers
  let r := right w.value
  let stub : Read G cr y Q := fun t h =>
    if ht : w.value.tag=t then ht ▸ r else ⟨Classical.choice (available t h),0⟩
  have atTag : stub w.value.tag w.value.free=r := by simp only [stub,dif_pos rfl]
  have prices : ∀ t h,(stub t h).ops≤b := by
    intro t h
    by_cases ht : w.value.tag=t
    · subst t
      simpa only [stub,dif_pos rfl] using rb
    · simp only [stub,dif_neg ht,Nat.zero_le]
  have eq : run hn hm sp sq checkP checkQ mono left covers right =
      w.bind (Plan.complete left stub) := by
    change (⟨(completeAt left w.value r).value,w.ops+(completeAt left w.value r).ops⟩ : Work (Outcome G cl cr x y)) = _
    rw [←atTag,completeAt_eq]
    rfl
  rw [eq,show w.bind (Plan.complete left stub)=_ from
    BridgeLargeTag.run_eq hn hm sp sq checkP checkQ mono left stub covers]
  exact BridgeBilateral.run_ops hn hm sp sq checkP checkQ mono left stub covers a b p q lp rq la prices

end Multiflow.DoubleClique.Island.BridgeSelectedCall

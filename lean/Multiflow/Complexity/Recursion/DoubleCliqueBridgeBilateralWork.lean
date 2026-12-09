import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeBilateral
import Multiflow.Complexity.Recursion.DoubleCliqueBridgeProbeWork

/-! Count scalar probes and recursive calls along every branch of the
adaptive schedule using the two returned arm endpoints. -/
namespace Multiflow.DoubleClique.Island.BridgeBilateral

open AlgorithmArithmeticSparse BridgeRouting BridgeSew BridgePacketRead BridgeSparseProbe
open private Covers absentColor finish retry from Multiflow.Algorithm.Bridges.DoubleCliqueBridgeBilateral
open private fresh from Multiflow.Algorithm.Bridges.DoubleCliqueBridgeSparseProbe
variable {n m : ℕ} {G : Network n m} {cl cr : Fin G.nE→ℕ} {x y : Fin G.nV} {P Q : Tight n m}
variable (hn : 2≤n) (hm : 2≤m) (sp : Sparse P) (sq : Sparse Q)
    (checkP : ∀ t,Probe (P t)) (checkQ : ∀ t,Probe (Q t))
    (mono : ∀ a,P a → ∀ b,P b → a.isLeft=b.isLeft)
    (left : Read G cl x P) (right : Read G cr y Q)
    (covers : ∀ s (L : ShoreData G cl x s),Covers s L P)
    (a b p q : ℕ)
    (lp : ∀ t,(checkP t).ops≤p) (rq : ∀ t,(checkQ t).ops≤q)
    (la : ∀ t h,(left t h).ops≤a) (rb : ∀ t h,(right t h).ops≤b)

include lp in
private theorem absent_ops {s} (L : ShoreData G cl x s) (cover : Covers s L P) :
    (absentColor L cover checkP mono).ops≤2*p := by
  dsimp only [absentColor]
  have a := lp (L.root false)
  have b := lp (L.root true)
  split
  · exact a.trans (by omega)
  · split <;> exact (Nat.add_le_add a b).trans (by omega)

include lp rq la rb in
private theorem finish_ops {s} (L : ShoreData G cl x s) (cover : Covers s L P) (ne : L.root false≠L.root true) :
    (finish hn hm sq checkP checkQ mono left right L cover ne).ops ≤ 2*p+q+a+b := by
  dsimp only [finish,Work.bind]
  have hc := absent_ops checkP mono p lp L cover
  have hq : (fresh hn hm Q sq checkQ (absentColor L cover checkP mono).value.val).ops≤q := rq _
  split
  · simp only [Nat.add_zero]
    exact (Nat.add_le_add hc (Nat.add_le_add hq (Nat.add_le_add (rb _ _) (la _ _)))).trans (by omega)
  · simp only [Nat.add_zero]
    exact (Nat.add_le_add hc (Nat.add_le_add hq (rb _ _))).trans (by omega)

include lp rq la rb in
private theorem retry_ops (z) (known : Q z) :
    (retry hn hm sp sq checkP checkQ mono left right covers z known).ops ≤ 3*p+q+2*a+b := by
  dsimp only [retry,Work.bind]
  have hp : (fresh hn hm P sp checkP (!z.isLeft)).ops≤p := lp _
  split
  · simp only [Nat.add_zero]
    exact (Nat.add_le_add hp (Nat.add_le_add (la _ _) (rb _ _))).trans (by omega)
  · exact (Nat.add_le_add hp (Nat.add_le_add (la _ _)
      (finish_ops hn hm sq checkP checkQ mono left right a b p q lp rq la rb _ _ _))).trans (by omega)

include lp rq la rb in
theorem run_ops : (run hn hm sp sq checkP checkQ mono left right covers).ops ≤
    4*p+2*q+3*a+b := by
  dsimp only [run,Work.bind]
  have hp : (fresh hn hm P sp checkP true).ops≤p := lp _
  split
  · split
    · exact (Nat.add_le_add hp (Nat.add_le_add (la _ _) (Nat.add_le_add (rq _)
        (retry_ops hn hm sp sq checkP checkQ mono left right covers a b p q lp rq la rb _ _)))).trans (by omega)
    · exact (Nat.add_le_add hp (Nat.add_le_add (la _ _) (Nat.add_le_add (rq _) (rb _ _)))).trans (by omega)
  · exact (Nat.add_le_add hp (Nat.add_le_add (la _ _)
      (finish_ops hn hm sq checkP checkQ mono left right a b p q lp rq la rb _ _ _))).trans (by omega)

end Multiflow.DoubleClique.Island.BridgeBilateral

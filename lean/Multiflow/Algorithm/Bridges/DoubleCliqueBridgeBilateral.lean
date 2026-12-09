import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeSparseProbe
import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeArmSupport

/-! On two sparse shores, returned arm endpoints identify every tight
root in the tag color. The physical schedule needs only singleton tests
on those endpoints and on its proposed tags, on either shore. -/
namespace Multiflow.DoubleClique.Island.BridgeBilateral

open AlgorithmArithmeticSparse BridgeRouting BridgeSew BridgePacketRead BridgeCountSchedule BridgeSparseProbe
open private sameColor far_symm from Multiflow.Algorithm.Bridges.DoubleCliqueBridgeSchedule
open private fresh linkLeft from Multiflow.Algorithm.Bridges.DoubleCliqueBridgeSparseProbe
variable {n m : ℕ} {G : Network n m} {cl cr : Fin G.nE → ℕ} {x y : Fin G.nV}
variable {P Q : Tight n m}

private def opposite (z : T n m) (hz : P z) (mono : ∀ a,P a → ∀ b,P b → a.isLeft=b.isLeft) :
    {b : Bool // ∀ t : T n m,t.isLeft=b → ¬P t} :=
  ⟨!z.isLeft,fun t ht h => by have h' := mono t h z hz; cases z.isLeft <;> simp_all⟩

private abbrev Covers (s : T n m) (L : ShoreData G cl x s) (P : Tight n m) :=
  ∀ z,P z → z.isLeft=s.isLeft → z=L.root false ∨ z=L.root true

private def absentColor {s : T n m} (L : ShoreData G cl x s) (cover : Covers s L P)
    (test : ∀ t,Probe (P t)) (mono : ∀ a,P a → ∀ b,P b → a.isLeft=b.isLeft) :
    Work {b : Bool // ∀ t : T n m,t.isLeft=b → ¬P t} :=
  let a := test (L.root false)
  if ha : a.value=true then ⟨opposite _ (a.correct.mp ha) mono,a.ops⟩
  else
    let b := test (L.root true)
    if hb : b.value=true then ⟨opposite _ (b.correct.mp hb) mono,a.ops+b.ops⟩
    else ⟨⟨s.isLeft,fun t col h => (cover t h col).elim (fun eq => ha (a.correct.mpr (eq ▸ h)))
      (fun eq => hb (b.correct.mpr (eq ▸ h)))⟩,a.ops+b.ops⟩

private def finish (hn : 2≤n) (hm : 2≤m) (sq : Sparse Q)
    (checkP : ∀ t,Probe (P t)) (checkQ : ∀ t,Probe (Q t))
    (mono : ∀ a,P a → ∀ b,P b → a.isLeft=b.isLeft)
    (left : Read G cl x P) (right : Read G cr y Q)
    {s : T n m} (L : ShoreData G cl x s) (cover : Covers s L P) (ne : L.root false≠L.root true) :
    Work (Outcome G cl cr x y) :=
  (absentColor L cover checkP mono).bind fun color =>
    (fresh hn hm Q sq checkQ color.val).bind fun tag =>
      (right tag.root tag.free).bind fun R =>
        if eq : R.root false=R.root true then
          (left (R.root false) (color.property _ ((sameColor (R.far false)).trans tag.side))).bind fun K =>
            ⟨.link K R (by
              intro i
              cases i
              · exact far_symm (K.far false)
              · simpa only [←eq] using far_symm (K.far true)),0⟩
        else ⟨.close (BridgePacketRead.close L ne) (BridgePacketRead.close R eq),0⟩

private def retry (hn : 2≤n) (hm : 2≤m) (sp : Sparse P) (sq : Sparse Q)
    (checkP : ∀ t,Probe (P t)) (checkQ : ∀ t,Probe (Q t))
    (mono : ∀ a,P a → ∀ b,P b → a.isLeft=b.isLeft)
    (left : Read G cl x P) (right : Read G cr y Q) (covers : ∀ s (L : ShoreData G cl x s),Covers s L P)
    (z : T n m) (known : Q z) : Work (Outcome G cl cr x y) :=
  (fresh hn hm P sp checkP (!z.isLeft)).bind fun tag =>
    (left tag.root tag.free).bind fun L =>
      if eq : L.root false=L.root true then
        let off : ¬Q (L.root false) := by
          intro h
          have E := congrArg Sum.isLeft (sq _ h _ known)
          have C := (sameColor (L.far false)).trans tag.side
          cases z.isLeft <;> simp_all
        (right (L.root false) off).bind fun R => ⟨linkLeft L R rfl eq,0⟩
      else finish hn hm sq checkP checkQ mono left right L (covers _ L) eq

/-- At most three smaller child calls and a single larger child call.
Every root test is on an actual candidate or a returned arm endpoint. -/
def run (hn : 2≤n) (hm : 2≤m) (sp : Sparse P) (sq : Sparse Q)
    (checkP : ∀ t,Probe (P t)) (checkQ : ∀ t,Probe (Q t))
    (mono : ∀ a,P a → ∀ b,P b → a.isLeft=b.isLeft)
    (left : Read G cl x P) (right : Read G cr y Q)
    (covers : ∀ s (L : ShoreData G cl x s),Covers s L P) :
    Work (Outcome G cl cr x y) :=
  (fresh hn hm P sp checkP true).bind fun tag =>
    (left tag.root tag.free).bind fun L =>
      if eq : L.root false=L.root true then
        let z := L.root false
        let a := checkQ z
        if h : a.value=true then
          let result := retry hn hm sp sq checkP checkQ mono left right covers z (a.correct.mp h)
          ⟨result.value,a.ops+result.ops⟩
        else
          let R := right z (fun hz => h (a.correct.mpr hz))
          ⟨linkLeft L R.value rfl eq,a.ops+R.ops⟩
      else finish hn hm sq checkP checkQ mono left right L (covers _ L) eq

end Multiflow.DoubleClique.Island.BridgeBilateral

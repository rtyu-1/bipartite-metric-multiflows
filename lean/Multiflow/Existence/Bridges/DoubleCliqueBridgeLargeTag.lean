import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeBilateral
import Multiflow.Algorithm.Bridges.DoubleCliqueBridgePacketTransfer

/-! Before calling the larger shore, the bilateral schedule has selected a
single terminal. Its two possible continuations depend on the endpoints
returned by that call. They also accept packets on an edited physical graph. -/
namespace Multiflow.DoubleClique.Island.BridgeLargeTag
open AlgorithmArithmeticSparse BridgeRouting BridgeSew BridgePacketRead BridgeSparseProbe
open BridgeCountSchedule (Outcome)
open private sameColor far_symm from Multiflow.Algorithm.Bridges.DoubleCliqueBridgeSchedule
open private fresh linkLeft from Multiflow.Algorithm.Bridges.DoubleCliqueBridgeSparseProbe
open private absentColor Covers from Multiflow.Algorithm.Bridges.DoubleCliqueBridgeBilateral
variable {n m : ℕ} {G : Network n m} {cl cr : Fin G.nE → ℕ} {x y : Fin G.nV} {P Q : Tight n m}

inductive Plan (G : Network n m) (c : Fin G.nE→ℕ) (x : Fin G.nV) (P Q : Tight n m) where
  | link {s} (L : ShoreData G c x s) (eq : L.root false=L.root true) (free : ¬Q (L.root false))
  | close {s} (L : ShoreData G c x s) (ne : L.root false≠L.root true)
      (tag : T n m) (free : ¬Q tag) (clear : ∀ t : T n m,t.isLeft=tag.isLeft → ¬P t)

def Plan.tag : Plan G cl x P Q → T n m
  | .link L _ _ => L.root false
  | .close _ _ t _ _ => t

theorem Plan.free (z : Plan G cl x P Q) : ¬Q z.tag := by cases z <;> assumption

private def separated (hn : 2≤n) (hm : 2≤m) (sq : Sparse Q)
    (checkP : ∀ t,Probe (P t)) (checkQ : ∀ t,Probe (Q t))
    (mono : ∀ a,P a → ∀ b,P b → a.isLeft=b.isLeft)
    {s : T n m} (L : ShoreData G cl x s) (cover : Covers s L P) (ne : L.root false≠L.root true) :
    Work (Plan G cl x P Q) :=
  (absentColor L cover checkP mono).bind fun color =>
    (fresh hn hm Q sq checkQ color.val).bind fun t =>
      ⟨.close L ne t.root t.free (fun z hz => color.property z (hz.trans t.side)),0⟩

private def retryTag (hn : 2≤n) (hm : 2≤m) (sp : Sparse P) (sq : Sparse Q)
    (checkP : ∀ t,Probe (P t)) (checkQ : ∀ t,Probe (Q t))
    (mono : ∀ a,P a → ∀ b,P b → a.isLeft=b.isLeft)
    (left : Read G cl x P) (covers : ∀ s (L : ShoreData G cl x s),Covers s L P)
    (z : T n m) (known : Q z) : Work (Plan G cl x P Q) :=
  (fresh hn hm P sp checkP (!z.isLeft)).bind fun tag =>
    (left tag.root tag.free).bind fun L =>
      if eq : L.root false=L.root true then
        let free : ¬Q (L.root false) := by
          intro h
          have e := congrArg Sum.isLeft (sq _ h _ known)
          have c := (sameColor (L.far false)).trans tag.side
          cases z.isLeft <;> simp_all
        ⟨.link L eq free,0⟩
      else separated hn hm sq checkP checkQ mono L (covers _ L) eq

def prepare (hn : 2≤n) (hm : 2≤m) (sp : Sparse P) (sq : Sparse Q)
    (checkP : ∀ t,Probe (P t)) (checkQ : ∀ t,Probe (Q t))
    (mono : ∀ a,P a → ∀ b,P b → a.isLeft=b.isLeft)
    (left : Read G cl x P) (covers : ∀ s (L : ShoreData G cl x s),Covers s L P) :
    Work (Plan G cl x P Q) :=
  (fresh hn hm P sp checkP true).bind fun tag =>
    (left tag.root tag.free).bind fun L =>
      if eq : L.root false=L.root true then
        let q := checkQ (L.root false)
        if h : q.value=true then
          let r := retryTag hn hm sp sq checkP checkQ mono left covers (L.root false) (q.correct.mp h)
          ⟨r.value,q.ops+r.ops⟩
        else ⟨.link L eq (fun hz => h (q.correct.mpr hz)),q.ops⟩
      else separated hn hm sq checkP checkQ mono L (covers _ L) eq

/-- Supply the larger shore just once. A possible second lookup is always
a question to the smaller shore at a returned physical endpoint. -/
def Plan.complete (left : Read G cl x P) (right : Read G cr y Q) : Plan G cl x P Q → Work (Outcome G cl cr x y)
  | .link L eq free =>
    (right (L.root false) free).bind fun R => ⟨linkLeft L R rfl eq,0⟩
  | .close L ne tag free clear =>
    (right tag free).bind fun R =>
      if eq : R.root false=R.root true then
        (left (R.root false) (clear _ (sameColor (R.far false)))).bind fun K =>
          ⟨.link K R (by intro i; cases i; exact far_symm (K.far false); simpa only [←eq] using far_symm (K.far true)),0⟩
      else ⟨.close (BridgePacketRead.close L ne) (BridgePacketRead.close R eq),0⟩

open private finish retry from Multiflow.Algorithm.Bridges.DoubleCliqueBridgeBilateral

private theorem assoc {α β γ : Type} (a : Work α) (f : α→Work β) (g : β→Work γ) :
    (a.bind f).bind g=a.bind (fun x => (f x).bind g) := by
  simp only [Work.bind,Nat.add_assoc]

private theorem separated_eq (hn : 2≤n) (hm : 2≤m) (sq : Sparse Q)
    (checkP : ∀ t,Probe (P t)) (checkQ : ∀ t,Probe (Q t))
    (mono : ∀ a,P a → ∀ b,P b → a.isLeft=b.isLeft)
    (left : Read G cl x P) (right : Read G cr y Q) {s : T n m}
    (L : ShoreData G cl x s) (cover : Covers s L P) (ne : L.root false≠L.root true) :
    (separated hn hm sq checkP checkQ mono L cover ne).bind (Plan.complete left right) =
      finish hn hm sq checkP checkQ mono left right L cover ne := by
  unfold separated finish
  rw [assoc]
  apply congrArg (Work.bind _)
  funext color
  rw [assoc]
  apply congrArg (Work.bind _)
  funext tag
  simp only [Work.bind,Plan.complete,Nat.zero_add]

private theorem retry_eq (hn : 2≤n) (hm : 2≤m) (sp : Sparse P) (sq : Sparse Q)
    (checkP : ∀ t,Probe (P t)) (checkQ : ∀ t,Probe (Q t))
    (mono : ∀ a,P a → ∀ b,P b → a.isLeft=b.isLeft)
    (left : Read G cl x P) (right : Read G cr y Q) (covers : ∀ s (L : ShoreData G cl x s),Covers s L P)
    (z : T n m) (known : Q z) :
    (retryTag hn hm sp sq checkP checkQ mono left covers z known).bind (Plan.complete left right) =
      retry hn hm sp sq checkP checkQ mono left right covers z known := by
  unfold retryTag retry
  rw [assoc]
  apply congrArg (Work.bind _)
  funext tag
  rw [assoc]
  apply congrArg (Work.bind _)
  funext L
  split
  · simp only [Plan.complete,Work.bind,Nat.zero_add,Nat.add_zero]
  · apply separated_eq

/-- Equality of both the returned packet and its arithmetic count with the
compiled bilateral schedule. -/
theorem run_eq (hn : 2≤n) (hm : 2≤m) (sp : Sparse P) (sq : Sparse Q)
    (checkP : ∀ t,Probe (P t)) (checkQ : ∀ t,Probe (Q t))
    (mono : ∀ a,P a → ∀ b,P b → a.isLeft=b.isLeft)
    (left : Read G cl x P) (right : Read G cr y Q) (covers : ∀ s (L : ShoreData G cl x s),Covers s L P) :
    (prepare hn hm sp sq checkP checkQ mono left covers).bind (Plan.complete left right) =
      BridgeBilateral.run hn hm sp sq checkP checkQ mono left right covers := by
  unfold prepare BridgeBilateral.run
  rw [assoc]
  apply congrArg (Work.bind _)
  funext tag
  rw [assoc]
  apply congrArg (Work.bind _)
  funext L
  split
  · dsimp only
    split
    next h =>
      let z := L.root false
      let q := checkQ z
      have old := retry_eq hn hm sp sq checkP checkQ mono left right covers z (q.correct.mp h)
      rw [←old]
      simp only [Work.bind,Nat.add_assoc,z]
    · simp only [Plan.complete,Work.bind,Nat.add_zero]
  · apply separated_eq

/-- Enough data to transfer the unchanged smaller shore into the candidate
parent fork. Its old tags, tight-root tests, and terminal identities remain usable. -/
structure Transfer (G H : Network n m) (cl : Fin G.nE→ℕ) (x : Fin G.nV)
    (a : Fin H.nE→ℕ) (u : Fin H.nV) where
  move : ∀ {s},ShoreData G cl x s → ShoreData H a u s
  roots : ∀ {s} (L : ShoreData G cl x s), (move L).root=L.root

/-- A saturated answer on an edited larger shore gives a saturated
solution on the edited parent, at the precise tag chosen before that call. -/
def Plan.transfer {H : Network n m} {a b c : Fin H.nE→ℕ} {u v : Fin H.nV}
    (z : Plan G cl x P Q) (left : Read G cl x P) (f : Transfer G H cl x a u)
    (e : Fin H.nE) (edge : H.Joins e u v) (room : ∀ j,a j+b j+(if j=e then 1 else 0)≤c j)
    (ceiling : terminalCeiling H c≤terminalCeiling H a+terminalCeiling H b)
    (R : ShoreData H b v z.tag) : BridgePacketTransfer.Full H c := by
  cases z with
  | link L eq free =>
    apply BridgePacketTransfer.link e edge room ceiling (f.move L) R
    intro i
    rw [f.roots]
    cases i
    · exact R.far false
    · simpa only [←eq] using R.far true
  | close L ne t free clear =>
    by_cases same : R.root false=R.root true
    · let z := (left (R.root false) (clear _ (sameColor (R.far false)))).value
      apply BridgePacketTransfer.link e edge room ceiling (f.move z) R
      intro i
      rw [f.roots]
      cases i
      · exact far_symm (z.far false)
      · simpa only [←same] using far_symm (z.far true)
    · apply BridgePacketTransfer.both (fun j => (Nat.le_add_right _ _).trans (room j)) ceiling
      · exact BridgePacketTransfer.close (f.move L) (by rwa [f.roots])
      · exact BridgePacketTransfer.close R same

end Multiflow.DoubleClique.Island.BridgeLargeTag

import Multiflow.Existence.Bridges.DoubleCliqueBridgeRichPermit

/-! Both mixed rich/sparse branches attach a proof-only transfer permit to
the exact large-shore call. The returned packets and the measured costs
are definitionally those of the original one-rich scheduler. -/
namespace Multiflow.DoubleClique.Island.BridgeRichPermit
open AlgorithmArithmeticSparse BridgeRouting BridgeSew BridgePacketRead BridgeCountSchedule BridgeSparseProbe
open private fresh linkLeft from Multiflow.Algorithm.Bridges.DoubleCliqueBridgeSparseProbe
open private sameColor from Multiflow.Algorithm.Bridges.DoubleCliqueBridgeSchedule
variable {n m : ℕ} {G : Network n m} {c a b : Fin G.nE→ℕ} {P Q : Tight n m}

section
variable (hn : 2≤n) (hm : 2≤m) (e : Fin G.nE) (g : Bool) (ord : IsOrdinaryEdge G e)

local notation "x" => gateVertex (G:=G) e g
local notation "y" => gateVertex (G:=G) e (!g)

abbrev Allowed (c a b : Fin G.nE→ℕ) (e : Fin G.nE) (g : Bool) (Q : Tight n m) :=
  ∀ t : Terminal n m, ¬Q t → Permit c a b e g t → Work (ShoreData G b (gateVertex (G:=G) e (!g)) t)

/-- Small sparse, large rich. A repeated small endpoint determines the
large tag. Distinct endpoints use the independent large rich table. -/
def largeRich (sparse : Sparse P) (probe : ∀ t,Probe (P t)) (color : Bool)
    (off : ∀ t : Terminal n m,t.isLeft=color → ¬Q t)
    (small : Read G a x P) (large : Allowed c a b e g Q) (rich : Unit → Work (Table G b)) :
    Work (Outcome G a b x y) :=
  (fresh hn hm P sparse probe color).bind fun tag =>
    (small tag.root tag.free).bind fun L =>
      if eq : L.root false=L.root true then
        (large (L.root false) (off _ ((sameColor (L.far false)).trans tag.side))
          (sparseSmall e g ord L eq)).bind fun R => ⟨linkLeft L R rfl eq,0⟩
      else (rich ()).bind fun R => ⟨.close (BridgePacketRead.close L eq) R,0⟩

/-- Large sparse, small rich. Its nontight tag is determined before the
large call. The small untagged saturated table is needed only as a proof
when transferring a hypothetical distant fork. -/
def largeSparse (sparse : Sparse Q) (probe : ∀ t,Probe (Q t)) (color : Bool)
    (off : ∀ t : Terminal n m,t.isLeft=color → ¬P t)
    (small : Read G a x P) (large : Allowed c a b e g Q) (rich : Unit → Work (Table G a))
    (full : Nonempty (BridgePacketTransfer.Full G a)) : Work (Outcome G b a y x) :=
  (fresh hn hm Q sparse probe color).bind fun tag =>
    let permit : Permit c a b e g tag.root := by
      obtain ⟨smallFull⟩ := full
      exact richSmall e g ord tag.root (fun z hz => off z (hz.trans tag.side)) small smallFull
    (large tag.root tag.free permit).bind fun R =>
      if eq : R.root false=R.root true then
        (small (R.root false) (off _ ((sameColor (R.far false)).trans tag.side))).bind fun L =>
          ⟨linkLeft R L rfl eq,0⟩
      else (rich ()).bind fun L => ⟨.close (BridgePacketRead.close R eq) L,0⟩

theorem largeRich_eq (sparse : Sparse P) (probe : ∀ t,Probe (P t)) (color : Bool)
    (off : ∀ t : Terminal n m,t.isLeft=color → ¬Q t)
    (small : Read G a x P) (large : Read G b y Q) (rich : Unit → Work (Table G b)) :
    largeRich (c:=c) hn hm e g ord sparse probe color off small (fun t h _ => large t h) rich=
      BridgeSparseProbe.versusRich hn hm P Q sparse probe color off small large rich := rfl

theorem largeSparse_eq (sparse : Sparse Q) (probe : ∀ t,Probe (Q t)) (color : Bool)
    (off : ∀ t : Terminal n m,t.isLeft=color → ¬P t)
    (small : Read G a x P) (large : Read G b y Q) (rich : Unit → Work (Table G a))
    (full : Nonempty (BridgePacketTransfer.Full G a)) :
    largeSparse (c:=c) hn hm e g ord sparse probe color off small (fun t h _ => large t h) rich full=
      BridgeSparseProbe.versusRich hn hm Q P sparse probe color off large small rich := rfl

theorem largeRich_ops (sparse : Sparse P) (probe : ∀ t,Probe (P t)) (color : Bool)
    (off : ∀ t : Terminal n m,t.isLeft=color → ¬Q t)
    (small : Read G a x P) (large : Allowed c a b e g Q) (rich : Unit → Work (Table G b))
    (d l r : ℕ) (hp : ∀t,(probe t).ops≤d) (hs : ∀t f,(small t f).ops≤l)
    (hl : ∀t f p,(large t f p).ops≤r) (hr : (rich ()).ops≤r) :
    (largeRich hn hm e g ord sparse probe color off small large rich).ops≤d+l+r := by
  dsimp only [largeRich,Work.bind]
  have h : (fresh hn hm P sparse probe color).ops≤d := hp _
  split <;> simp only [Nat.add_zero]
  · exact (Nat.add_le_add h (Nat.add_le_add (hs _ _) (hl _ _ _))).trans_eq (Nat.add_assoc ..).symm
  · exact (Nat.add_le_add h (Nat.add_le_add (hs _ _) hr)).trans_eq (Nat.add_assoc ..).symm

theorem largeSparse_ops (sparse : Sparse Q) (probe : ∀ t,Probe (Q t)) (color : Bool)
    (off : ∀ t : Terminal n m,t.isLeft=color → ¬P t)
    (small : Read G a x P) (large : Allowed c a b e g Q) (rich : Unit → Work (Table G a))
    (full : Nonempty (BridgePacketTransfer.Full G a))
    (d l r : ℕ) (hp : ∀t,(probe t).ops≤d) (hs : ∀t f,(small t f).ops≤l)
    (hl : ∀t f p,(large t f p).ops≤r) (hr : (rich ()).ops≤l) :
    (largeSparse hn hm e g ord sparse probe color off small large rich full).ops≤d+r+l := by
  dsimp only [largeSparse,Work.bind]
  have h : (fresh hn hm Q sparse probe color).ops≤d := hp _
  split <;> simp only [Nat.add_zero]
  · exact (Nat.add_le_add h (Nat.add_le_add (hl _ _ _) (hs _ _))).trans_eq (Nat.add_assoc ..).symm
  · exact (Nat.add_le_add h (Nat.add_le_add (hl _ _ _) hr)).trans_eq (Nat.add_assoc ..).symm

end
end Multiflow.DoubleClique.Island.BridgeRichPermit

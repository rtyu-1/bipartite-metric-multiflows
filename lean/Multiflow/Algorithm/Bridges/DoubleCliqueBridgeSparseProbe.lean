import Multiflow.Complexity.Recursion.DoubleCliqueBridgeCountSchedule

/-! Query sparse large-shore roots on demand. If the first repeated small
pair happens to be tight across the bridge, that probe reveals the sole
large tight root. Retry on the smaller shore in the opposite color. -/
namespace Multiflow.DoubleClique.Island.BridgeSparseProbe

open AlgorithmArithmeticSparse BridgeRouting BridgeSew BridgePacketRead BridgeCountSchedule
open private sameColor far_symm from Multiflow.Algorithm.Bridges.DoubleCliqueBridgeSchedule
variable {n m : ℕ} {G : Network n m} {cl cr : Fin G.nE → ℕ} {x y : Fin G.nV}

abbrev Tight (n m : ℕ) := T n m → Prop
abbrev Read (G : Network n m) (c : Fin G.nE → ℕ) (v : Fin G.nV) (tight : Tight n m) :=
  (t : T n m) → ¬tight t → Work (ShoreData G c v t)
abbrev Sparse (P : Tight n m) := ∀ a, P a → ∀ b,P b → a=b

structure Probe (P : Prop) where
  value : Bool
  correct : value=true ↔ P
  ops : ℕ

structure Fresh (P : Tight n m) (color : Bool) where
  root : T n m
  free : ¬P root
  side : root.isLeft=color

/-- Two different roots of the requested color suffice on a sparse shore.
Testing the first one yields a legal choice in either case. -/
private def fresh (hn : 2≤n) (hm : 2≤m) (P : Tight n m) (sparse : Sparse P)
    (probe : ∀ t,Probe (P t)) (color : Bool) : Work (Fresh P color) := by
  let a : T n m := if color then .inl ⟨0,by omega⟩ else .inr ⟨0,by omega⟩
  let b : T n m := if color then .inl ⟨1,by omega⟩ else .inr ⟨1,by omega⟩
  have ca : a.isLeft=color := by cases color <;> rfl
  have cb : b.isLeft=color := by cases color <;> rfl
  have ne : a≠b := by cases color <;> simp [a,b]
  let z := probe a
  refine ⟨?_,z.ops⟩
  if h : z.value=true then
    exact ⟨b,fun hb => ne (sparse a (z.correct.mp h) b hb),cb⟩
  else
    exact ⟨a,fun ha => h (z.correct.mpr ha),ca⟩

private def stored (hn : 2≤n) (hm : 2≤m) (l r : List (T n m))
    (sparse : Sparse (·∈l))
    (mono : (∀ i : Fin n, Sum.inl i ∉ r) ∨ (∀ j : Fin m, Sum.inr j ∉ r)) :
    {t : T n m // chooseTag l r = some t} := by
  let out := chooseTag l r
  have good : out.isSome := by
    obtain ⟨t,ht⟩ := chooseTag_some hn hm l r sparse mono
    simp [out,ht]
  exact ⟨out.get good,(Option.some_get good).symm⟩

/-- Select a color absent from the fully scanned smaller list. -/
private def absent (l : List (T n m)) (mono : (∀ i : Fin n, Sum.inl i ∉ l) ∨ (∀ j : Fin m, Sum.inr j ∉ l)) :
    {b : Bool // ∀ t : T n m,t.isLeft=b → t∉l} := by
  if h : l.any Sum.isLeft then
    have k := List.any_eq_true.mp h
    have blue : ∀ j : Fin m, Sum.inr j ∉ l := mono.resolve_left (by
      rintro all
      obtain ⟨r,mem,col⟩ := k
      cases r with
      | inl a => exact all a mem
      | inr b => contradiction)
    exact ⟨false,by rintro (a|b) col; contradiction; exact blue b⟩
  else
    exact ⟨true,by
      intro t ht mem
      exact h (List.any_eq_true.mpr ⟨t,mem,ht⟩)⟩

private def linkLeft {s t : T n m} (L : ShoreData G cl x s) (R : ShoreData G cr y t)
    (tag : t=L.root false) (eq : L.root false=L.root true) : Outcome G cl cr x y := by
  subst t
  exact .link L R (by intro i; cases i; exact R.far false; simpa only [←eq] using R.far true)

/-- Once the small shore closes, query the large shore in a color absent
from the small list. A repeated large pair asks for the final small retry. -/
private def finishRight (hn : 2≤n) (hm : 2≤m) (l : List (T n m)) (P : Tight n m) (sp : Sparse P)
    (probe : ∀ t,Probe (P t)) (mono : (∀ i : Fin n, Sum.inl i ∉ l) ∨ (∀ j : Fin m, Sum.inr j ∉ l))
    (left : Read G cl x (·∈l)) (right : Read G cr y P) {s : T n m}
    (L : ShoreData G cl x s) (ne : L.root false≠L.root true) : Work (Outcome G cl cr x y) :=
  let side := absent l mono
  (fresh hn hm P sp probe side.val).bind fun t =>
    (right t.root t.free).bind fun R =>
      if h : R.root false=R.root true then
        (left (R.root false) (side.property _ ((sameColor (R.far false)).trans t.side))).bind fun K =>
          ⟨.link K R (by
            intro i
            cases i
            · exact far_symm (K.far false)
            · simpa only [←h] using far_symm (K.far true)),0⟩
      else ⟨.close (BridgePacketRead.close L ne) (BridgePacketRead.close R h),0⟩

/-- On the first conflict, the large list's unique root is known. The
second small tag has the opposite color, so its duplicate can always link. -/
private def retryLeft (hn : 2≤n) (hm : 2≤m) (l : List (T n m)) (P : Tight n m) (sp : Sparse P)
    (probe : ∀ t,Probe (P t)) (small : Sparse (·∈l))
    (mono : (∀ i : Fin n, Sum.inl i ∉ l) ∨ (∀ j : Fin m, Sum.inr j ∉ l))
    (left : Read G cl x (·∈l)) (right : Read G cr y P) (z : T n m) (hz : P z) :
    Work (Outcome G cl cr x y) :=
  let tag := stored hn hm l [z] small (by cases z with
    | inl i => exact .inr (by simp)
    | inr j => exact .inl (by simp))
  (left tag.val (chooseTag_spec tag.property).1).bind fun L =>
    if eq : L.root false=L.root true then
      let outside := (chooseTag_spec tag.property).2 _ (sameColor (L.far false))
      let free : ¬P (L.root false) := fun p => outside (by simp [sp _ p _ hz])
      (right (L.root false) free).bind fun R => ⟨linkLeft L R rfl eq,0⟩
    else finishRight hn hm l P sp probe mono left right L eq

/-- The large shore supplies singleton answers and child rows, without
building its full root list. It is recursively solved exactly once. -/
def run (hn : 2≤n) (hm : 2≤m) (l : List (T n m)) (P : Tight n m) (sp : Sparse P)
    (probe : ∀ t,Probe (P t)) (small : Sparse (·∈l))
    (mono : (∀ i : Fin n, Sum.inl i ∉ l) ∨ (∀ j : Fin m, Sum.inr j ∉ l))
    (left : Read G cl x (·∈l)) (right : Read G cr y P) : Work (Outcome G cl cr x y) :=
  let tag := stored hn hm l [] small (.inl (by simp))
  (left tag.val (chooseTag_spec tag.property).1).bind fun L =>
    if eq : L.root false=L.root true then
      let z := L.root false
      let a := probe z
      if h : a.value=true then
        let out := retryLeft hn hm l P sp probe small mono left right z (a.correct.mp h)
        ⟨out.value,a.ops+out.ops⟩
      else
        let R := right z (fun hz => h (a.correct.mpr hz))
        ⟨linkLeft L R.value rfl eq,a.ops+R.ops⟩
    else finishRight hn hm l P sp probe mono left right L eq

/-- One sparse shore against a known rich monochromatic shore. The sparse
test tries a single label in the opposite color. -/
def versusRich (hn : 2≤n) (hm : 2≤m) (P Q : Tight n m) (sp : Sparse P)
    (probe : ∀ t, Probe (P t)) (color : Bool) (off : ∀ t : T n m,t.isLeft=color → ¬Q t)
    (left : Read G cl x P) (right : Read G cr y Q) (rich : Unit → Work (Table G cr)) :
    Work (Outcome G cl cr x y) :=
  (fresh hn hm P sp probe color).bind fun tag =>
    (left tag.root tag.free).bind fun L =>
      if eq : L.root false=L.root true then
        (right (L.root false) (off _ ((sameColor (L.far false)).trans tag.side))).bind fun R =>
          ⟨linkLeft L R rfl eq,0⟩
      else
        (rich ()).bind fun R => ⟨.close (BridgePacketRead.close L eq) R,0⟩

end Multiflow.DoubleClique.Island.BridgeSparseProbe

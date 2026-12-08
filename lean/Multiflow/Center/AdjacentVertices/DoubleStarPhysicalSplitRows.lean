import Multiflow.Center.AdjacentVertices.DoubleStarPhysicalPairs
import Multiflow.Center.AdjacentVertices.DoubleStarExteriorSplit

/-! All six split rows of a physical one-arm/one-arm pair. The labels of the
shared incidence agree with the free center of the unsplit endpoint. -/
variable {centerOrigin : Multiflow.DoubleClique.Island.CenterOrigin}

namespace Multiflow.DoubleClique.DoubleStarExterior
open Island Island.ExteriorPrice Island.ExteriorPrice.SingleArm DoubleStarWitness
variable {n m : ℕ} {B : CenterCase n m centerOrigin} {v w : Fin B.G.nV}
  {D : FourFork B.G B.c v} {E : FourFork B.G B.c w} {s t : Terminal n m} {i j : Fin 3}

private theorem splitBindings (i j : Fin 3) (l h : Bool) (s t : Terminal n m)
    (A B C D z : Site n m) :
    let P := oneOneOrder i j l h
    let X := splitLabels i l (natural s) z A B
    let Y := splitLabels j h (natural t) z C D
    (∀ k : Fin 2, pick X Y (P.slots (.inl k)) = natural (![s,t] k)) ∧
    (∀ k : Fin 4, pick X Y (P.slots (.inr k)) = atPort [A,B,C,D] k) := by
  have left := splitLabels_at i l (natural s) z A B
  have right := splitLabels_at j h (natural t) z C D
  constructor
  · intro k; fin_cases k
    · exact left.1
    · exact right.1
  · intro k; fin_cases k
    · exact left.2.2.1
    · exact left.2.2.2
    · exact right.2.2.1
    · exact right.2.2.2

private theorem bill_in_slots (r other A B C D z : Site n m) (k : Fin 3) :
    DoubleStar.splitBill r A B [other,C,D] k.val z =
    6 + 3 * (siteDist z other + siteDist z C + siteDist z D +
      (match k.val with
      | 0 => siteDist z r + siteDist A B
      | 1 => siteDist z A + siteDist r B
      | _ => siteDist z B + siteDist r A)) := by
  fin_cases k <;> simp [DoubleStar.splitBill,DoubleStar.fee,Nat.add_assoc]

section
variable (S : SingleArm D s) (T : SingleArm E t)
  (shared : Shared D E (port i) (port j)) (l h : Bool)
  (dual : ∀ H : Network n m, PinnedDuality H)
include dual

theorem oneOneSplitLeft (A B' C D' z : Site n m) (k : Fin 3) :
    -(DoubleStar.splitBill (natural s) A B' [natural t,C,D'] k.val z : ℤ) ≤
      3*(oneOneLayout l h shared S.injective T.injective s t S.root T.root).listPrice [A,B',C,D'] := by
  have bindings := splitBindings i j l h s t A B' C D' z
  have low := split_lower_left (oneOneOrder i j l h) shared S.injective T.injective ![s,t]
    (by intro p; fin_cases p; exact S.root; exact T.root) dual (atPort [A,B',C,D']) z
    (splitPairing i l k) (splitLabels i l (natural s) z A B') (splitLabels j h (natural t) z C D')
    (splitLabels_at i l (natural s) z A B').2.1 bindings.1 bindings.2
  dsimp only at low
  rw [remainingFee,split_chords] at low
  rw [bill_in_slots]
  exact low

theorem oneOneSplitRight (A B' C D' z : Site n m) (k : Fin 3) :
    -(DoubleStar.splitBill (natural t) C D' [natural s,A,B'] k.val z : ℤ) ≤
      3*(oneOneLayout l h shared S.injective T.injective s t S.root T.root).listPrice [A,B',C,D'] := by
  have bindings := splitBindings i j l h s t A B' C D' z
  have low := split_lower_right (oneOneOrder i j l h) shared S.injective T.injective ![s,t]
    (by intro p; fin_cases p; exact S.root; exact T.root) dual (atPort [A,B',C,D']) z
    (splitPairing j h k) (splitLabels i l (natural s) z A B') (splitLabels j h (natural t) z C D')
    (splitLabels_at j h (natural t) z C D').2.1 bindings.1 bindings.2
  dsimp only at low
  rw [remainingFee,split_chords] at low
  rw [bill_in_slots]
  exact low

end
end Multiflow.DoubleClique.DoubleStarExterior

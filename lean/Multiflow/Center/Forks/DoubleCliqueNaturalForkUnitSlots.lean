import Multiflow.Center.Forks.DoubleCliqueNaturalForkUnitCertificate

/-! Canonical names for the at most six opposite coordinates of a triple of
ordered link pairs, using the position of their first occurrence. -/
namespace Multiflow.DoubleClique.Island.NaturalFork
variable {n m : ℕ}

def rightName : Site n m → Option (Fin m)
  | .right y | .midpoint _ y => some y
  | _ => none

def oppositeSlots (q : Fin 3 → Fin 2 → Site n m) : List (Option (Fin m)) :=
  [rightName (q 0 0),rightName (q 0 1),rightName (q 1 0),rightName (q 1 1),
   rightName (q 2 0),rightName (q 2 1)]

def SlotNormalized (q : Fin 3 → Fin 2 → Site 3 8) : Prop :=
  ∀ b : Fin 8, some b ∈ oppositeSlots q → (oppositeSlots q).idxOf (some b) = b.val

def SlotBounded (q : Fin 3 → Fin 2 → Site 3 8) : Prop :=
  ∀ k h a b, q k h = .midpoint a b → b.val ≤ 2 * k.val + h.val

private theorem index_le {α : Type*} [BEq α] [LawfulBEq α] (l : List α) (i : ℕ) (hi : i < l.length) :
    l.idxOf l[i] ≤ i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
      simp only [List.getElem_cons_succ,List.idxOf_cons,Bool.cond_eq_ite]
      split
      · omega
      · exact Nat.succ_le_succ (ih i hi')

theorem SlotNormalized.bounded {q : Fin 3 → Fin 2 → Site 3 8} (norm : SlotNormalized q) :
    SlotBounded q := by
  intro k h a b e
  have hi : 2*k.val+h.val < (oppositeSlots q).length := by
    simp only [oppositeSlots,List.length_cons,List.length_nil]
    omega
  have pos : (oppositeSlots q)[2*k.val+h.val] = some b := by
    have eq : rightName (q k h) = some b := by rw [e]; rfl
    fin_cases k <;> fin_cases h <;> exact eq
  have mem := List.getElem_mem (l := oppositeSlots q) hi
  rw [pos] at mem
  have le := index_le (oppositeSlots q) _ hi
  rwa [pos,norm b mem] at le

end Multiflow.DoubleClique.Island.NaturalFork

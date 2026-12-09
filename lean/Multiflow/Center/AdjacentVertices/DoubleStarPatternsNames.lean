import Multiflow.Center.TerminalArms.DoubleCliqueNaturalArmPattern
import Mathlib.Data.List.Basic

/-! First-occurrence numbering of the names in a colored word. The two
color classes have independent counters, and the dictionary is invertible on
the names actually occurring in the word. -/
namespace Multiflow.DoubleClique.DoubleStarPatterns
variable {α : Type} [DecidableEq α]

structure Book (α : Type) where
  reds : List α
  blues : List α

def Book.add (c : α → Bool) (s : Book α) (a : α) : Book α :=
  if c a then
    if a ∈ s.reds then s else ⟨s.reds++[a],s.blues⟩
  else if a ∈ s.blues then s else ⟨s.reds,s.blues++[a]⟩

def Book.fee (c : α → Bool) (s : Book α) (a : α) : Int :=
  if c a then (s.reds.idxOf a : Int)+1 else -((s.blues.idxOf a : Int)+1)

def Book.contains (c : α → Bool) (s : Book α) (a : α) : Prop :=
  if c a then a ∈ s.reds else a ∈ s.blues

def Book.read (c : α → Bool) : Book α → List α → Book α
  | s, [] => s
  | s, a::xs => (s.add c a).read c xs

def scan (c : α → Bool) : Book α → List α → List Int
  | _, [] => []
  | s, a::xs => s.fee c a :: scan c (s.add c a) xs

def name (c : α → Bool) (w : List α) := scan c ⟨[],[]⟩ w

def positive (i : Int) : Bool := decide (0<i)

theorem Book.fee_color (c : α → Bool) (s : Book α) (a : α) :
    positive (s.fee c a) = c a := by
  cases h : c a <;> simp [Book.fee,positive,h]

private theorem seen_add (c : α → Bool) (s : Book α) (a : α) :
    (s.add c a).contains c a := by
  cases h : c a <;> simp [Book.add,Book.contains,h] <;> split <;> simp_all

private theorem has_add (c : α → Bool) {s : Book α} {a : α} (h : s.contains c a) (b : α) :
    (s.add c b).contains c a := by
  cases ha : c a <;> cases hb : c b <;>
    simp [Book.add,Book.contains,ha,hb] at * <;> split <;> simp_all

private theorem idx_self (l : List α) (a : α) : (l++[a]).idxOf a=l.idxOf a := by
  by_cases h : a∈l
  · exact List.idxOf_append_of_mem h
  · simp [List.idxOf_append,h,List.idxOf_eq_length_iff.mpr h]

private theorem fee_here (c : α → Bool) (s : Book α) (a : α) :
    (s.add c a).fee c a = s.fee c a := by
  cases h : c a <;> simp [Book.add,Book.fee,h] <;> split <;> simp [idx_self]

private theorem fee_add (c : α → Bool) {s : Book α} {a : α} (h : s.contains c a) (b : α) :
    (s.add c b).fee c a=s.fee c a := by
  cases ha : c a <;> cases hb : c b <;> simp [Book.add,Book.fee,Book.contains,ha,hb] at * <;>
    split <;> simp_all [List.idxOf_append_of_mem]

private theorem read_has (c : α → Bool) (l : List α) {s : Book α} {a : α}
    (h : s.contains c a) : (s.read c l).contains c a := by
  induction l generalizing s with
  | nil => exact h
  | cons b bs ih => exact ih (has_add c h b)

private theorem mem_read (c : α → Bool) (s : Book α) {a : α} {l : List α}
    (h : a∈l) : (s.read c l).contains c a := by
  induction l generalizing s with
  | nil => simp at h
  | cons b bs ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact read_has c bs (seen_add c s a)
    · exact ih _ h

private theorem read_fee (c : α → Bool) (l : List α) {s : Book α} {a : α}
    (h : s.contains c a) : (s.read c l).fee c a=s.fee c a := by
  induction l generalizing s with
  | nil => rfl
  | cons b bs ih => exact (ih (has_add c h b)).trans (fee_add c h b)

theorem scan_map (c : α → Bool) (s : Book α) (l : List α) :
    scan c s l=l.map ((s.read c l).fee c) := by
  induction l generalizing s with
  | nil => rfl
  | cons b bs ih =>
    simp only [scan,List.map_cons,Book.read,ih]
    rw [read_fee c bs (seen_add c s b),fee_here]

private theorem idx_inj {s : List α} {a b : α} (ha : a∈s) (hb : b∈s)
    (h : s.idxOf a=s.idxOf b) : a=b := by
  have ka := List.getElem_idxOf (l:=s) (List.idxOf_lt_length_iff.2 ha)
  have kb := List.getElem_idxOf (l:=s) (List.idxOf_lt_length_iff.2 hb)
  rw [← ka,← kb]
  congr

theorem read_injective (c : α → Bool) (s : Book α) (l : List α) :
    Set.InjOn ((s.read c l).fee c) {a | a∈l} := by
  intro a ha b hb h
  have x := mem_read c s ha
  have y := mem_read c s hb
  cases ca : c a <;> cases cb : c b <;> simp [Book.fee,Book.contains,ca,cb] at h x y
  all_goals first | exact idx_inj x y h | omega

def nextIds (r b : Nat) : List Int :=
  ((List.range (r+1)).map (fun (i : Nat) => (i:Int)+1)) ++
  ((List.range (b+1)).map (fun (i : Nat) => -((i:Int)+1)))

def afterR (r : Nat) (i : Int) : Nat := max r i.toNat
def afterB (b : Nat) (i : Int) : Nat := max b (-i).toNat

def Grows : Nat → Nat → List Int → Prop
  | _,_,[] => True
  | r,b,i::is => i∈nextIds r b ∧ Grows (afterR r i) (afterB b i) is

private theorem negative_toNat (i : ℕ) : (-1 + -(i : Int)).toNat = 0 := by omega

theorem scan_grows (c : α → Bool) (s : Book α) (l : List α) :
    Grows s.reds.length s.blues.length (scan c s l) := by
  induction l generalizing s with
  | nil => trivial
  | cons a xs ih =>
    refine ⟨?_,?_⟩
    · cases h : c a <;> simp only [Book.fee,h,Bool.false_eq_true,if_false,if_true,nextIds,List.mem_append]
      · exact Or.inr (List.mem_map.mpr ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le List.idxOf_le_length),rfl⟩)
      · exact Or.inl (List.mem_map.mpr ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le List.idxOf_le_length),rfl⟩)
    · have z := ih (s.add c a)
      cases h : c a
      · by_cases e : a∈s.blues
        · have t:=List.idxOf_lt_length_iff.mpr e
          simpa [Book.add,Book.fee,h,e,afterR,afterB,negative_toNat,max_eq_left (Nat.succ_le_of_lt t)] using z
        · simpa [Book.add,Book.fee,h,e,afterR,afterB,negative_toNat,List.idxOf_eq_length_iff.mpr e] using z
      · by_cases e : a∈s.reds
        · have t:=List.idxOf_lt_length_iff.mpr e
          simpa [Book.add,Book.fee,h,e,afterR,afterB,negative_toNat,max_eq_left (Nat.succ_le_of_lt t)] using z
        · simpa [Book.add,Book.fee,h,e,afterR,afterB,negative_toNat,List.idxOf_eq_length_iff.mpr e] using z

end Multiflow.DoubleClique.DoubleStarPatterns

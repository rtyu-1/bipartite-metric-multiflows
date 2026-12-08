import Multiflow.Center.AdjacentVertices.DoubleStarPatternsData
import Multiflow.Center.AdjacentVertices.DoubleStarPatternsNames

/-! Check the finite enumeration of adjacent-star patterns in Lemma C.6. A word is numbered by
first occurrence independently in each color. The four orientations swap only
the two exterior ports at one-arm ends, or the two arms at a two-arm end. -/
namespace Multiflow.DoubleClique.DoubleStarPatterns

def orderOne {α : Type} (r x y z : α) (swap : Bool) : List α :=
  if swap then [r,x,z,y] else [r,x,y,z]

def orderTwo {α : Type} (a b z : α) (swap : Bool) : List α :=
  if swap then [b,a,z] else [a,b,z]

def orient {α : Type} (s : Bool) : List α → List α
  | [r,x,y,z] => orderOne r x y z s
  | [a,b,z] => orderTwo a b z s
  | w => w

def pairOK {α : Type} [DecidableEq α] (c : α → Bool) (r x y : α) : Bool :=
  (c x != c y) || ((x == y) == (c x == c r))

def oneOK {α : Type} [DecidableEq α] (c : α → Bool) (r x y z : α) : Bool :=
  (r != x) && (r != y) && (r != z) && ((c x == c r) || (c y == c r) || (c z == c r)) &&
    pairOK c r x y && pairOK c r x z && pairOK c r y z

def leftOK : List Int → Bool
  | [r,x,y,z] => positive r && positive x && oneOK positive r x y z
  | _ => false

def farOK : List Int → Bool
  | [s,x,y,z] => oneOK positive s x y z
  | [a,b,z] => (positive a == positive b) && (positive a == positive z) &&
      (a != b) && (a != z) && (b != z)
  | _ => false

/-- Binary search for the page followed by equality with the full word. -/
def listed (w : List Int) : Bool :=
  if w < [1, 2, -1, 2, -2, -1, -1, -1] then
    if w < [1, 2, -1, -2, 1, -3, -2, 3] then
      if w < [1, 2, -1, -2, -2, -3, -3, -3] then
        if w < [1, 2, -1, -2, -3, 1, -4, -4] then
          page0.contains w
        else
          page1.contains w
      else
        if w < [1, 2, -1, -2, -2, 1, -1, -1] then
          page2.contains w
        else
          page3.contains w
    else
      if w < [1, 2, -1, -2, 2, 1, -2, 1] then
        if w < [1, 2, -1, -2, 1, 3, -2, 3] then
          page4.contains w
        else
          page5.contains w
      else
        if w < [1, 2, -1, -2, 3, -2, -3, 2] then
          page6.contains w
        else
          if w < [1, 2, -1, -2, 3, 4, -3, -4] then
            page7.contains w
          else
            page8.contains w
  else
    if w < [1, 2, -1, 2, 3, -1, -2, 1] then
      if w < [1, 2, -1, 2, -1, 2, -2, 1] then
        if w < [1, 2, -1, 2, -2, 3, -3, -3] then
          page9.contains w
        else
          page10.contains w
      else
        if w < [1, 2, -1, 2, 1, 2, 2, 2] then
          page11.contains w
        else
          if w < [1, 2, -1, 2, 2, 1, -2, -1] then
            page12.contains w
          else
            page13.contains w
    else
      if w < [1, 2, 2, 2, -1, 3, -2, 1] then
        if w < [1, 2, -1, 2, 3, 4, 1] then
          page14.contains w
        else
          page15.contains w
      else
        if w < [1, 2, 2, 2, 2, 1, -1, -2] then
          page16.contains w
        else
          if w < [1, 2, 2, 2, 3, 4, -1, -2] then
            page17.contains w
          else
            page18.contains w

theorem listed_sound {w : List Int} (h : listed w=true) : w∈representatives := by
  unfold listed at h
  split at h <;> (repeat' split at h) <;> simp only [List.contains_iff_mem] at h <;>
    simp only [representatives,List.mem_append] <;> tauto

def hit (l h : List Int) : Bool :=
  [false,true].any fun a => [false,true].any fun b =>
    listed (name positive (orient a l ++ orient b h))

theorem hit_sound (l h : List Int) (yes : hit l h=true) :
    ∃ a b : Bool, name positive (orient a l ++ orient b h) ∈ representatives := by
  obtain ⟨a,_,ha⟩ := List.any_eq_true.mp yes
  obtain ⟨b,_,ok⟩ := List.any_eq_true.mp ha
  exact ⟨a,b,listed_sound ok⟩

def checkGrow (r b : Nat) : Nat → (List Int → Bool) → Bool
  | 0, test => test []
  | d+1, test => (nextIds r b).all (fun i =>
      checkGrow (afterR r i) (afterB b i) d (fun t => test (i::t)))

theorem checkGrow_sound {r b d : Nat} {xs : List Int} (len : xs.length=d)
    (g : Grows r b xs) {f : List Int→Bool} (all : checkGrow r b d f=true) : f xs=true := by
  induction xs generalizing r b d f with
  | nil => subst d; exact all
  | cons i tail ih =>
    subst d
    exact ih rfl g.2 (List.all_eq_true.mp all i g.1)

def counts : Nat → Nat → List Int → Nat × Nat
  | r,b,[] => (r,b)
  | r,b,i::t => counts (afterR r i) (afterB b i) t

theorem grows_append {r b : Nat} (l h : List Int) (g : Grows r b (l++h)) :
    Grows r b l ∧ Grows (counts r b l).1 (counts r b l).2 h := by
  induction l generalizing r b with
  | nil => exact ⟨trivial,g⟩
  | cons i t ih => exact ⟨⟨g.1,(ih g.2).1⟩,(ih g.2).2⟩

def headers : List (List Int) := [[1,2,2,2],[1,2,2,-1],[1,2,-1,2],[1,2,-1,-2]]

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem headers_checked : checkGrow 0 0 4 (fun l => !leftOK l || headers.contains l)=true := by decide +kernel

def good (l h : List Int) := !farOK h || hit l h

end Multiflow.DoubleClique.DoubleStarPatterns

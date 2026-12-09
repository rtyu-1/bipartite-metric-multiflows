import Multiflow.Complexity.Rounding.DoubleCliqueCompactRecoveryBits

/-! A replay of the rational operations in the pivoted integer determinant.
The pivot scan stops on the same row as the original routine. The counters
allow a full pivot scan and a sign change even if these are unnecessary. -/
namespace Multiflow.DoubleClique.EliminationExecution

open Multiflow.AlgorithmArithmetic Multiflow.AlgorithmArithmeticCG CompactRecoveryBits
open private Rows entries firstPivot trailing eliminateRows from Multiflow.Optimization.SupportReduction.AlgorithmArithmeticMinorDet

inductive Op
  | test (a : ℚ)
  | divide (a b : ℚ)
  | multiply (a b : ℚ)
  | subtract (a b : ℚ)
  | negate (a : ℚ)
  deriving Inhabited

def Op.registers : Op → List ℚ
  | .test a => [a,0]
  | .divide a b => [a,b,a/b]
  | .multiply a b => [a,b,a*b]
  | .subtract a b => [a,b,a-b]
  | .negate a => [a,-a]

private def scan {n : ℕ} (A : MinorDet.Square (n+1)) : List (Fin (n+1)) → Option (Fin (n+1)) × List Op
  | [] => (none,[])
  | i :: tail =>
    if A i 0 ≠ 0 then (some i,[.test (A i 0)]) else
      let more := scan A tail
      (more.1,.test (A i 0) :: more.2)

private theorem scan_value {n : ℕ} (A : MinorDet.Square (n+1)) (xs : List (Fin (n+1))) :
    (scan A xs).1 = xs.find? (fun i => decide (A i 0 ≠ 0)) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => by_cases h : A i 0=0 <;> simp [scan,List.find?,h,ih]

private theorem scan_pivot {n : ℕ} (A : MinorDet.Square (n+1)) :
    (scan A (List.finRange (n+1))).1 = firstPivot A := scan_value A _

private theorem scan_length {n : ℕ} (A : MinorDet.Square (n+1)) (xs : List (Fin (n+1))) :
    (scan A xs).2.length ≤ xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih => by_cases h : A i 0=0 <;> simp [scan,h]; omega

private def rowOps {n : ℕ} (A : MinorDet.Square (n+1)) (p : Fin (n+1)) (i : Fin n) : List Op :=
  let u := p.succAbove i
  let q := A u 0 / A p 0
  .divide (A u 0) (A p 0) :: (List.finRange n).flatMap fun j =>
    [.multiply q (A p j.succ), .subtract (A u j.succ) (q*A p j.succ)]

private def rowsOps {n : ℕ} (A : MinorDet.Square (n+1)) (p : Fin (n+1)) : List Op :=
  (List.finRange n).flatMap (rowOps A p)

private theorem flat_length {α β : Type} (xs : List α) (f : α → List β) (k : ℕ)
    (each : ∀ i, (f i).length = k) : (xs.flatMap f).length = xs.length*k := by
  induction xs with
  | nil => simp
  | cons i rest ih => simp [each,ih,Nat.succ_mul,Nat.add_comm]

private theorem rows_length {n : ℕ} (A : MinorDet.Square (n+1)) (p : Fin (n+1)) :
    (rowsOps A p).length = n*(n*2+1) := by
  unfold rowsOps
  rw [flat_length (k:=n*2+1),List.length_finRange]
  intro i
  unfold rowOps
  rw [List.length_cons, flat_length (k:=2),List.length_finRange]
  intro j
  rfl

/-- The value follows exactly the successful/singular branches of the
runtime routine. On a successful return, sign change is conditional. -/
def run : (n : ℕ) → Rows n → ℚ × List Op
  | 0, _ => (1,[])
  | n+1,t =>
    let A := entries t
    let inspected := scan A (List.finRange (n+1))
    match inspected.1 with
    | none => (0,inspected.2)
    | some p =>
      let child := run n (trailing A p)
      let q := A p 0 * child.1
      (if Even p.val then q else -q,
       inspected.2 ++ rowsOps A p ++ child.2 ++ [.multiply (A p 0) child.1] ++
         if Even p.val then [] else [.negate q])

theorem value (n : ℕ) (t : Rows n) : (run n t).1 = (eliminateRows n t).value := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [run,eliminateRows]
    rw [scan_pivot]
    cases h : firstPivot (entries t) with
    | none => simp only [h]
    | some p => simp only [h,ih]

theorem charge (n : ℕ) (t : Rows n) : (run n t).2.length ≤ (eliminateRows n t).ops := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let A := entries t
    have scans := scan_length A (List.finRange (n+1))
    rw [List.length_finRange] at scans
    dsimp only [run,eliminateRows]
    rw [scan_pivot]
    cases h : firstPivot A with
    | none => simpa only [show entries t = A from rfl,h] using scans
    | some p =>
      change _ ≤ _
      have ch := ih (trailing A p)
      simp only [show entries t = A from rfl,h,List.length_append,
        List.length_cons,List.length_nil,rows_length]
      split <;> simp <;> nlinarith

private def Within (B : ℕ) (ops : List Op) := ∀ op∈ops, ∀ z∈op.registers, Fits B z

private theorem scan_within {n B : ℕ} (A : MinorDet.Square (n+1))
    (bound : ∀ i j, Fits B (A i j)) (xs : List (Fin (n+1))) : Within B (scan A xs).2 := by
  induction xs with
  | nil => simp [Within,scan]
  | cons i xs ih =>
    have single : ∀ z∈(Op.test (A i 0)).registers, Fits B z := by
      simpa [Op.registers] using And.intro (bound i 0) ((show Fits 0 (0:ℚ) by norm_num [Fits]).widen (Nat.zero_le _))
    by_cases h : A i 0=0
    · intro op mem
      simp only [scan,h,ne_eq,not_true_eq_false,↓reduceIte,List.mem_cons] at mem
      rcases mem with rfl | mem
      · simpa [h] using single
      · exact ih op mem
    · simpa [Within,scan,h] using single

private theorem entry_fits {n B : ℕ} (t : Rows n) (fit : EliminationFits B n t) :
    ∀ i j, Fits B (entries t i j) := by
  cases n with
  | zero => intro i; exact Fin.elim0 i
  | succ n => exact fit.1

private theorem result_fits {n B : ℕ} (t : Rows n) (fit : EliminationFits B n t) :
    Fits B (eliminateRows n t).value := by
  cases n with
  | zero => exact fit
  | succ n => exact fit.2.1

private theorem within_append {B : ℕ} {xs ys : List Op} (x : Within B xs) (y : Within B ys) :
    Within B (xs++ys) := by
  intro e mem
  exact (List.mem_append.mp mem).elim (x e) (y e)

theorem registers {n B : ℕ} (t : Rows n) (fit : EliminationFits B n t) :
    Within (3*B) (run n t).2 := by
  induction n with
  | zero => simp [Within,run]
  | succ n ih =>
    let A := entries t
    have atA (i j) : Fits (3*B) (A i j) := (fit.1 i j).widen (by omega)
    have scanned := scan_within A atA (List.finRange (n+1))
    have known := fit.2.2
    dsimp only [run]
    rw [scan_pivot]
    rw [show entries t = A from rfl]
    cases h : firstPivot A with
    | none => exact scanned
    | some p =>
      simp only [show entries t = A from rfl,h] at known
      obtain ⟨ratios,products,acc,child⟩ := known
      have ch := ih (trailing A p) child
      have rowBound : Within (3*B) (rowsOps A p) := by
        intro op mem
        obtain ⟨i,_,hm⟩ := List.mem_flatMap.mp mem
        have ratio := (ratios i).widen (show B+B≤3*B by omega)
        rcases List.mem_cons.mp hm with rfl | hm
        · simpa [Op.registers] using And.intro (atA _ _) (And.intro (atA _ _) ratio)
        · obtain ⟨j,_,hm⟩ := List.mem_flatMap.mp hm
          have product := (products i j).widen (show B+B+B≤3*B by omega)
          rcases List.mem_cons.mp hm with rfl | hm
          · simpa [Op.registers] using And.intro ratio (And.intro (atA _ _) product)
          · rcases List.mem_singleton.mp hm with rfl
            have entry := (entry_fits _ child i j).widen (show B≤3*B by omega)
            simp only [entries,trailing,Fin.getElem_fin,Vector.getElem_ofFn] at entry
            simpa [Op.registers] using And.intro (atA _ _) (And.intro product entry)
      dsimp only
      repeat' apply within_append
      · exact scanned
      · exact rowBound
      · exact ch
      · have out := (result_fits _ child).widen (show B≤3*B by omega)
        simpa [Within,Op.registers,value] using
          And.intro (atA p 0) (And.intro out (acc.widen (show B+B≤3*B by omega)))
      · split
        · simp [Within]
        · rename_i odd
          have returned := (result_fits t fit).widen (show B≤3*B by omega)
          simp only [eliminateRows,show entries t=A from rfl,h,odd,↓reduceIte] at returned
          simpa [Within,Op.registers,value] using
            And.intro (acc.widen (show B+B≤3*B by omega)) returned

/-- Specialize to the exact rational table made by the integer determinant
entry point. Every comparison operand and arithmetic write is included. -/
theorem integer {n L : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (small : ∀ i j, |A i j| ≤ 2^L) :
    let tape := run n (Vector.ofFn fun i => Vector.ofFn fun j => (A i j : ℚ))
    tape.1.num = (MinorDet.integer A).value ∧ tape.2.length ≤ (MinorDet.integer A).ops ∧
      ∀ op ∈ tape.2, ∀ z ∈ op.registers, Fits (3 * determinantBits n L) z :=
  ⟨congrArg Rat.num (value ..),charge ..,registers _ (integer_elimination_fits A L small)⟩

end Multiflow.DoubleClique.EliminationExecution

import Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticDyadicCache

/-! Bisection over a stored table of dyadic lengths and slope products.
The origin residues of the chosen half are carried into the next call.
The reference estimator occurs only in the proof of the selected index. -/
namespace Multiflow.Algorithm.ArithmeticDivision.DyadicCache
open Multiflow.AlgorithmArithmeticCG (Work)
open private powers loop from Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticDivisionDyadicSeek
variable {p q : ℕ} {a : Fin p → ℕ}

structure Block (a : Fin p → ℕ) (q : ℕ) where
  len : ℕ
  products : Products a q len

private def ladder (a : Fin p → ℕ) (small : ∀ i, a i < q) : ℕ → Block a q × List (Block a q)
  | 0 => (⟨1,first a small⟩,[])
  | k+1 =>
    let b := ladder a small k
    (⟨b.1.len+b.1.len,twice b.1.products⟩,b.1::b.2)

private theorem ladder_lengths (a : Fin p → ℕ) (small : ∀ i, a i < q) (k : ℕ) :
    (ladder a small k).1.len = (powers k).1 ∧
    (ladder a small k).2.map Block.len = (powers k).2 := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih => simp only [ladder,powers,ih.1,ih.2,List.map_cons,and_self]

abbrev Estimate (a : Fin p → ℕ) (q : ℕ) :=
  (b : Block a q) → (lo : ℕ) → Origin a q lo → Work ℚ

private def descend (estimate : Estimate a q) (blocks : List (Block a q))
    (lo : ℕ) (start : Origin a q lo) : Work ℕ :=
  match blocks with
  | [] => ⟨lo,0⟩
  | b::bs =>
    let mid := lo+b.len
    let right := shift start b.products
    let leftValue := estimate b lo start
    let rightValue := estimate b mid right
    let ans := if leftValue.value ≤ rightValue.value then descend estimate bs lo start
               else descend estimate bs mid right
    ⟨ans.value,leftValue.ops+rightValue.ops+3*p+ans.ops+3⟩

private theorem descend_value (estimate : Estimate a q) (ref : ℕ → ℕ → Work ℚ)
    (agree : ∀ b lo start, (estimate b lo start).value=(ref lo b.len).value)
    (bs : List (Block a q)) (lo : ℕ) (start : Origin a q lo) :
    (descend estimate bs lo start).value = (loop ref lo (bs.map Block.len)).value := by
  induction bs generalizing lo with
  | nil => rfl
  | cons b bs ih =>
    simp only [descend,loop,List.map_cons,agree]
    split <;> exact ih ..

private theorem descend_ops (estimate : Estimate a q) (one : ℕ)
    (cost : ∀ b lo start, (estimate b lo start).ops ≤ one)
    (bs : List (Block a q)) (lo : ℕ) (start : Origin a q lo) :
    (descend estimate bs lo start).ops ≤ bs.length*(2*one+3*p+3) := by
  induction bs generalizing lo with
  | nil => simp [descend]
  | cons b bs ih =>
    simp only [descend,List.length_cons,Nat.succ_mul]
    split <;> rename_i h
    · have x := ih lo start
      have l := cost b lo start
      have r := cost b (lo+b.len) (shift start b.products)
      nlinarith only [x,l,r]
    · have x := ih (lo+b.len) (shift start b.products)
      have l := cost b lo start
      have r := cost b (lo+b.len) (shift start b.products)
      nlinarith only [x,l,r]

def search (small : ∀ i, a i<q) (estimate : Estimate a q) (k : ℕ) : Work ℕ :=
  let tree := ladder a small k
  let out := descend estimate tree.2 1 (initial a small)
  ⟨out.value,k*(6*p+1)+out.ops⟩

theorem search_value (small : ∀ i, a i<q) (estimate : Estimate a q) (ref : ℕ → ℕ → Work ℚ)
    (agree : ∀ b lo start, (estimate b lo start).value=(ref lo b.len).value) (k : ℕ) :
    (search small estimate k).value = (DyadicSeek.select ref k).value := by
  simpa only [search,DyadicSeek.select,(ladder_lengths a small k).2] using
    descend_value estimate ref agree (ladder a small k).2 1 (initial a small)

theorem search_work (small : ∀ i, a i<q) (estimate : Estimate a q) (one : ℕ)
    (cost : ∀ b lo start, (estimate b lo start).ops≤one) (k : ℕ) :
    (search small estimate k).ops ≤ k*(2*one+9*p+4) := by
  have num (j : ℕ) : (ladder a small j).2.length=j := by
    induction j with | zero => rfl | succ j ih => simp [ladder,ih]
  have h := descend_ops estimate one cost (ladder a small k).2 1 (initial a small)
  rw [num] at h
  exact (Nat.add_le_add_left h _).trans_eq (by ring)

end Multiflow.Algorithm.ArithmeticDivision.DyadicCache

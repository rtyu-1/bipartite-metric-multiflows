import Multiflow.Optimization.IntegerArithmetic.AlgorithmArithmeticDivisionDyadicSeek

/-! Store products of every slope with the dyadic block length, and the
current left endpoint modulo the quotient order. Moving to the right
half and doubling a block require at most one carry per slope. -/
namespace Multiflow.Algorithm.ArithmeticDivision.DyadicCache
open Multiflow.AlgorithmArithmeticCG (Work)
variable {p q : ℕ}

private def add (q x y : ℕ) : ℕ × ℕ :=
  let t := x+y
  if q ≤ t then (1,t-q) else (0,t)

private theorem add_spec {x y : ℕ} (hx : x<q) (hy : y<q) :
    x+y = q*(add q x y).1+(add q x y).2 ∧ (add q x y).2<q := by
  by_cases h : q≤x+y <;> simp [add,h] <;> omega

structure Products (a : Fin p → ℕ) (q n : ℕ) where
  data : Vector (ℕ × ℕ) p
  equation : ∀ i : Fin p, a i*n=q*data[i].1+data[i].2
  small : ∀ i : Fin p, data[i].2<q

def first (a : Fin p → ℕ) (small : ∀ i, a i < q) : Products a q 1 :=
  ⟨Vector.ofFn (fun i => (0,a i)),by simp,by simpa⟩

def twice {a : Fin p → ℕ} {n : ℕ} (c : Products a q n) : Products a q (n+n) := by
  let row (i : Fin p) :=
    let z := c.data[i]
    let carry := add q z.2 z.2
    (z.1+z.1+carry.1,carry.2)
  let v := Vector.ofFn row
  refine ⟨v,?_,?_⟩
  · intro i
    have g : v[i]=row i := Vector.getElem_ofFn i.isLt
    rw [g,Nat.mul_add,c.equation]
    dsimp only [row]
    rw [Nat.mul_add,Nat.mul_add]
    have h := (add_spec (c.small i) (c.small i)).1
    omega
  · intro i
    change (v[i]).2<q
    rw [show v[i]=row i from Vector.getElem_ofFn i.isLt]
    exact (add_spec (c.small i) (c.small i)).2

structure Origin (a : Fin p → ℕ) (q lo : ℕ) where
  data : Vector ℕ p
  equation : ∀ i : Fin p, a i*lo%q=data[i]
  small : ∀ i : Fin p, data[i]<q

def initial (a : Fin p → ℕ) (small : ∀ i, a i<q) : Origin a q 1 :=
  ⟨Vector.ofFn a,by intro i;simp [Nat.mod_eq_of_lt (small i)],by simpa⟩

def shift {a : Fin p → ℕ} {lo n : ℕ} (o : Origin a q lo) (c : Products a q n) : Origin a q (lo+n) := by
  let v := Vector.ofFn fun i : Fin p => (add q o.data[i] c.data[i].2).2
  refine ⟨v,?_,?_⟩
  · intro i
    have h := add_spec (o.small i) (c.small i)
    have small := c.small i
    have mod : a i*n%q=c.data[i].2 := by rw [c.equation];simp only [Nat.mul_add_mod_self_left];exact Nat.mod_eq_of_lt small
    rw [Nat.mul_add,Nat.add_mod,o.equation,mod,h.1]
    rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt h.2]
    simp [v]
  · intro i
    simpa [v] using (add_spec (o.small i) (c.small i)).2

end Multiflow.Algorithm.ArithmeticDivision.DyadicCache

import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Order

/-! A sparse exact Hessian multiplication, measured at the field-operation
instructions. Rows have signed entries with explicit dense coordinate indices.
Repeated entries, including those on a loop, need no preprocessing. -/
namespace Multiflow.AlgorithmArithmeticSparse

structure Work (α : Type) where
  value : α
  ops : Nat
  deriving Repr

def Work.bind (r : Work α) (f : α → Work β) : Work β :=
  let out := f r.value
  ⟨out.value,r.ops + out.ops⟩

def plus (a b : ℚ) : Work ℚ := ⟨a+b,1⟩
def minus (a b : ℚ) : Work ℚ := ⟨a-b,1⟩
def times (a b : ℚ) : Work ℚ := ⟨a*b,1⟩
def quotient (a b : ℚ) : Work ℚ := ⟨a/b,1⟩

def op (sign : Bool) (a b : ℚ) : Work ℚ := if sign then plus a b else minus a b
def scalar (sign : Bool) : ℚ := if sign then 1 else -1

private theorem op_value (s : Bool) (a b : ℚ) : (op s a b).value=a+scalar s*b := by
  cases s <;> simp [op,scalar,plus,minus,sub_eq_add_neg]
@[simp] private theorem op_cost (s : Bool) (a b : ℚ) : (op s a b).ops=1 := by cases s <;> rfl

abbrev Entry (d : Nat) := Fin d × Bool
abbrev Terms (d : Nat) := List (Entry d)
abbrev Vec (d : Nat) := Vector ℚ d

def coefficient (row : Terms d) (i : Fin d) : ℚ :=
  (row.map fun e => if e.1=i then scalar e.2 else 0).sum
def rowDot (row : Terms d) (x : Vec d) : ℚ := (row.map fun e => scalar e.2*x[e.1.val]).sum

theorem rowDot_eq (row : Terms d) (x : Vec d) :
    rowDot row x = ∑ i : Fin d,coefficient row i*x[i.val] := by
  induction row with
  | nil => simp [rowDot,coefficient]
  | cons a as ih =>
    simp only [rowDot, List.map_cons,List.sum_cons]
    rw [show (List.map (fun e : Entry d=>scalar e.2*x[e.1.val]) as).sum=rowDot as x from rfl,ih]
    simp only [coefficient,List.map_cons,List.sum_cons,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,
      Finset.sum_ite_eq,Finset.mem_univ,if_true]

def gather (x : Vec d) (row : Terms d) (acc : ℚ) : Work ℚ :=
  match row with
  | [] => ⟨acc,0⟩
  | e::es => (op e.2 acc x[e.1.val]).bind (gather x es)

theorem gather_spec (x : Vec d) (row : Terms d) (acc : ℚ) :
    (gather x row acc).value=acc+rowDot row x ∧ (gather x row acc).ops=row.length := by
  induction row generalizing acc with
  | nil => simp [gather,rowDot]
  | cons e es ih =>
    have h := ih (op e.2 acc x[e.1.val]).value
    simp only [gather,Work.bind,op_cost,List.length_cons]
    exact ⟨h.1.trans (by simp [op_value,rowDot,add_assoc]),by rw [h.2,Nat.add_comm]⟩

def scatter (q : ℚ) (row : Terms d) (y : Vec d) : Work (Vec d) :=
  match row with
  | [] => ⟨y,0⟩
  | e::es => (op e.2 y[e.1.val] q).bind fun updated => scatter q es (y.set e.1.val updated)

theorem scatter_spec (q : ℚ) (row : Terms d) (y : Vec d) :
    (∀ i : Fin d,(scatter q row y).value[i.val]=y[i.val]+coefficient row i*q) ∧
      (scatter q row y).ops=row.length := by
  induction row generalizing y with
  | nil => simp [scatter,coefficient]
  | cons e es ih =>
    have h := ih (y.set e.1.val (op e.2 y[e.1.val] q).value)
    constructor
    · intro i
      change (scatter q es _).value[i.val]=_
      rw [h.1]
      by_cases same : e.1=i
      · subst i; simp [coefficient,op_value,add_mul,add_assoc]
      · have ne : e.1.val ≠ i.val := fun eq=>same (Fin.ext eq)
        simp [coefficient,same,ne]
    · simp only [scatter,Work.bind,op_cost,h.2,List.length_cons,Nat.add_comm]

structure WeightedRow (d : Nat) where
  terms : Terms d
  slack : ℚ
  deriving Repr

/-- Rank-one update by a signed sparse row; exactly two scalar operations
between gather and scatter. The caller has already supplied the slack. -/
def update (x : Vec d) (r : WeightedRow d) (y : Vec d) : Work (Vec d) :=
  (gather x r.terms 0).bind fun t =>
    (times r.slack r.slack).bind fun sq =>
      (quotient t sq).bind fun q => scatter q r.terms y

def action (r : WeightedRow d) (x : Vec d) (i : Fin d) :=
  coefficient r.terms i * (rowDot r.terms x / (r.slack*r.slack))

theorem update_spec (x : Vec d) (r : WeightedRow d) (y : Vec d) :
    (∀ i : Fin d,(update x r y).value[i.val]=y[i.val]+action r x i) ∧
    (update x r y).ops=2*r.terms.length+2 := by
  have g := gather_spec x r.terms 0
  simp only [zero_add] at g
  have h := scatter_spec (rowDot r.terms x /(r.slack*r.slack)) r.terms y
  simp only [update,Work.bind,times,quotient,g.1,g.2,h.2]
  exact ⟨h.1,by omega⟩

def evaluate (x : Vec d) (rows : List (WeightedRow d)) (y : Vec d) : Work (Vec d) :=
  match rows with
  | [] => ⟨y,0⟩
  | r::rs => (update x r y).bind (evaluate x rs)

def entries (rows : List (WeightedRow d)) : Nat := (rows.map fun r=>r.terms.length).sum

theorem evaluate_spec (x : Vec d) (rows : List (WeightedRow d)) (y : Vec d) :
    (∀ i : Fin d,(evaluate x rows y).value[i.val]=y[i.val]+(rows.map fun r=>action r x i).sum) ∧
      (evaluate x rows y).ops=2*entries rows+2*rows.length := by
  induction rows generalizing y with
  | nil => simp [evaluate,entries]
  | cons r rs ih =>
    have st := update_spec x r y
    have hs := ih (update x r y).value
    constructor
    · intro i
      change (evaluate x rs _).value[i.val]=_
      rw [hs.1,st.1]
      simp [add_assoc]
    · simp only [evaluate,Work.bind,hs.2,st.2,entries,List.map_cons,List.sum_cons,List.length_cons]
      omega

def product (rows : List (WeightedRow d)) (x : Vec d) : Work (Vec d) :=
  evaluate x rows (Vector.replicate d 0)

theorem product_value (rows : List (WeightedRow d)) (x : Vec d) (i : Fin d) :
    (product rows x).value[i.val]=(rows.map fun r=>action r x i).sum := by
  simpa [product] using (evaluate_spec x rows (Vector.replicate d 0)).1 i

theorem product_ops (rows : List (WeightedRow d)) (x : Vec d) :
    (product rows x).ops=2*entries rows+2*rows.length :=
  (evaluate_spec x rows (Vector.replicate d 0)).2

/-- Dense entry obtained only as a mathematical specification. -/
def hessian (rows : List (WeightedRow d)) (i j : Fin d) : ℚ :=
  (rows.map fun r=>coefficient r.terms i * coefficient r.terms j / (r.slack*r.slack)).sum

theorem product_eq_hessian (rows : List (WeightedRow d)) (x : Vec d) (i : Fin d) :
    (product rows x).value[i.val] = ∑ j : Fin d,hessian rows i j*x[j.val] := by
  rw [product_value]
  induction rows with
  | nil => simp [hessian]
  | cons r rs ih =>
    simp only [hessian,List.map_cons,List.sum_cons,add_mul,Finset.sum_add_distrib] at ih ⊢
    rw [ih]
    congr 1
    unfold action
    rw [rowDot_eq,div_eq_mul_inv,←mul_assoc,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring

end Multiflow.AlgorithmArithmeticSparse

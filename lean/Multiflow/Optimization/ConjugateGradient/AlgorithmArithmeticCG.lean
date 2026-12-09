import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Rat.Defs
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Exact conjugate-gradient iterations on stored rational vectors. A product
with the system matrix is supplied along with its arithmetic cost. The bill
counts rational additions, subtractions, multiplications, divisions and
comparisons; indexing and loop control over finite graph indices are free. -/
namespace Multiflow.AlgorithmArithmeticCG

abbrev Vec (d : Nat) := Vector ℚ d
abbrev Space (d : Nat) := Fin d → ℚ
def coordinates {d} (v : Vec d) : Space d := fun i => v[i]

structure Work (α : Type) where
  value : α
  ops : Nat

/-- A computed result and its operation count, with a certified budget. -/
structure BoundedWork (α : Type u) (cap : Nat) where
  value : α
  ops : Nat
  ops_le : ops ≤ cap

/-- Each visited coordinate multiplies one pair and adds to the dot product. -/
def dotList {d} (x y : Vec d) : List (Fin d) → Work ℚ
  | [] => ⟨0,0⟩
  | i::is => let z := dotList x y is; ⟨x[i]*y[i]+z.value,2+z.ops⟩

def dot {d} (x y : Vec d) : Work ℚ := dotList x y (List.finRange d)

private theorem dotList_spec {d} (x y : Vec d) (l : List (Fin d)) :
    (dotList x y l).value=(l.map fun i=>x[i]*y[i]).sum ∧
    (dotList x y l).ops=2*l.length := by
  induction l with
  | nil => simp [dotList]
  | cons i l h =>
    simp only [dotList,List.map_cons,List.sum_cons,List.length_cons,h.1,h.2]
    exact ⟨trivial,by omega⟩

@[simp] theorem dot_value {d} (x y : Vec d) :
    (dot x y).value=dotProduct (coordinates x) (coordinates y) := by
  rw [dot,(dotList_spec ..).1]
  unfold dotProduct
  rw [←List.toFinset_finRange d,List.sum_toFinset _ (List.nodup_finRange _)]
  rfl

@[simp] theorem dot_ops {d} (x y : Vec d) : (dot x y).ops=2*d := by
  simp only [dot,(dotList_spec ..).2,List.length_finRange]

/-- Map one multiply and one addition (or subtraction) over the stored coordinates. -/
def axpy {d} (x y : Vec d) (t : ℚ) (subtract : Bool) : Work (Vec d) :=
  if subtract then ⟨Vector.ofFn (fun i => x[i]-t*y[i]),2*d⟩
  else ⟨Vector.ofFn (fun i => x[i]+t*y[i]),2*d⟩

@[simp] theorem axpy_add {d} (x y : Vec d) (t : ℚ) :
    coordinates (axpy x y t false).value=coordinates x + t • coordinates y := by
  funext i; simp [coordinates,axpy]
@[simp] theorem axpy_sub {d} (x y : Vec d) (t : ℚ) :
    coordinates (axpy x y t true).value=coordinates x - t • coordinates y := by
  funext i; simp [coordinates,axpy]

structure State (d : Nat) where
  x : Vec d
  r : Vec d
  p : Vec d
  rho : ℚ

abbrev Product (d : Nat) := Vec d → Work (Vec d)

def initial {d} (u : Vec d) : Work (State d) :=
  let norm := dot u u
  ⟨⟨Vector.replicate d 0,u,u,norm.value⟩,norm.ops⟩

/-- One active step: just one matrix-vector product, two inner products, two
divisions, and three scaled vector updates. The outer loop pays the zero test. -/
def step {d} (h : Product d) (s : State d) : Work (State d) :=
  let ap := h s.p
  let denom := dot s.p ap.value
  let a := s.rho / denom.value
  let x := axpy s.x s.p a false
  let r := axpy s.r ap.value a true
  let norm := dot r.value r.value
  let b := norm.value / s.rho
  let p := axpy r.value s.p b false
  ⟨⟨x.value,r.value,p.value,norm.value⟩,
    ap.ops + denom.ops + 1 + x.ops + r.ops + norm.ops + 1 + p.ops⟩

@[simp] theorem step_ops {d} (h : Product d) (s : State d) :
    (step h s).ops=(h s.p).ops+10*d+2 := by
  simp [step,axpy]
  omega

def iterate {d} (h : Product d) : Nat → State d → Work (State d)
  | 0,s => ⟨s,0⟩
  | k+1,s =>
    if s.rho=0 then ⟨s,1⟩
    else
      let t := step h s
      let rest := iterate h k t.value
      ⟨rest.value,1+t.ops+rest.ops⟩

def solve {d} (h : Product d) (u : Vec d) : Work (Vec d) :=
  let s := initial u
  let answer := iterate h d s.value
  ⟨answer.value.x,s.ops+answer.ops⟩

theorem iterate_within {d C} (h : Product d) (cost : ∀ v,(h v).ops≤C)
    (k : Nat) (s : State d) : (iterate h k s).ops ≤ k*(C+10*d+3) := by
  induction k generalizing s with
  | zero => simp [iterate]
  | succ k ih =>
    simp only [iterate]
    split
    · change 1 ≤ _; rw [Nat.succ_mul];omega
    · have rest := ih (step h s).value
      have bound := cost s.p
      change 1 + (step h s).ops + (iterate h k (step h s).value).ops ≤ _
      rw [show (k+1)*(C+10*d+3)=k*(C+10*d+3)+(C+10*d+3) from Nat.succ_mul ..,step_ops]
      omega

theorem solve_within {d C} (h : Product d) (cost : ∀ v,(h v).ops≤C) (u : Vec d) :
    (solve h u).ops ≤ 2*d + d*(C+10*d+3) :=
  Nat.add_le_add (dot_ops u u).le (iterate_within h cost _ _)

end Multiflow.AlgorithmArithmeticCG

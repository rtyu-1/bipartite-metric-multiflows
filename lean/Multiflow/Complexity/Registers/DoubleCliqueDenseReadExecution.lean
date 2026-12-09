import Multiflow.Complexity.Rounding.DoubleCliqueSignedAnchorInput
import Multiflow.Complexity.Pricing.DoubleCliqueCGWrites

/-! Scalar operations in dense Gram formation, the right-hand side, and
the early-terminating CG solve used by the independent-column reader. -/
namespace Multiflow.DoubleClique.DenseReadExecution

open Multiflow.AlgorithmArithmeticCG
open Multiflow.AlgorithmArithmetic.InitialBox.Projection
open private Multiflow.AlgorithmArithmetic.InitialBox.Projection.gram from Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialProjection
open private CGWrites.dotWrites CGWrites.stepWrites CGWrites.allWrites CGWrites.updates CGWrites.loop
  CGWrites.reads CGWrites.all_length from Multiflow.Complexity.Pricing.DoubleCliqueCGWrites
open private RecursiveInputRegisters.dot_fit RecursiveInputRegisters.step_fit from Multiflow.Complexity.Registers.DoubleCliqueRecursiveInputRegisters
open private InputPolynomial.fits_length from Multiflow.Complexity.Registers.DoubleCliqueInputPolynomial
open SignedAnchorInput (basis)
open InputPolynomial (numdenWidth)
variable {E r d : ℕ}

structure Output (α : Type) where
  value : α
  writes : List ℚ

/-- Form one dot product, writing the product and new accumulator at each
index. The finite enumeration is the same one used by CG's dotList. -/
def sum (term : Fin d → ℚ) : List (Fin d) → Output ℚ
  | [] => ⟨0,[]⟩
  | j::js =>
    let tail := sum term js
    let p := term j
    let total := p+tail.value
    ⟨total,tail.writes++[p,total]⟩

theorem sum_value (term : Fin d→ℚ) (js : List (Fin d)) : (sum term js).value=(js.map term).sum := by
  induction js with
  | nil => rfl
  | cons j js ih => simp [sum,ih]

theorem sum_all (term : Fin d→ℚ) : (sum term (List.finRange d)).value=∑ i,term i :=
  (sum_value ..).trans (Fin.sum_univ_def term).symm

theorem sum_registers (term : Fin d→ℚ) (P : ℚ→Prop)
    (single : ∀ i,P (term i)) (subtotals : ∀ xs : List (Fin d),xs.length≤d → P ((xs.map term).sum))
    (js : List (Fin d)) (room : js.length≤d) : ∀ v∈(sum term js).writes,P v := by
  induction js with
  | nil => simp [sum]
  | cons j js ih =>
    intro v hit
    rcases List.mem_append.mp hit with tail|last
    · exact ih (by simp at room;omega) _ tail
    · rcases List.mem_cons.mp last with e|e
      · exact e ▸ single j
      · rw [List.mem_singleton] at e
        rw [e,←show (sum term (j::js)).value=term j+(sum term js).value from rfl,sum_value]
        exact subtotals _ room

def vector (f : Fin d → Output α) : Output (Vector α d) :=
  let all := Vector.ofFn f
  ⟨all.map Output.value,all.toList.flatMap Output.writes⟩

theorem vector_value (f : Fin d→Output α) : (vector f).value=Vector.ofFn (fun i => (f i).value) := by
  apply Vector.ext
  intro i h₁
  simp [vector]

theorem vector_registers (f : Fin d→Output α) (P : ℚ→Prop)
    (each : ∀ i v, v∈(f i).writes → P v) : ∀ v∈(vector f).writes,P v := by
  intro v hit
  change v∈(Vector.ofFn f).toList.flatMap Output.writes at hit
  obtain ⟨o,member,write⟩ := List.mem_flatMap.mp hit
  have inside : o∈List.ofFn f := by simpa using member
  obtain ⟨i,eq⟩ := List.mem_ofFn.mp inside
  exact each i v (eq.symm ▸ write)

def gramRun (U : Matrix (Fin E) (Fin r) ℚ) : Output (Table r) :=
  vector fun i => vector fun j => sum (fun e => U e i*U e j) (List.finRange E)

def rhsRun (U : Matrix (Fin E) (Fin r) ℚ) (y : Fin E→ℚ) : Output (Vector ℚ r) :=
  vector fun i => sum (fun e => U e i*y e) (List.finRange E)

def mulRun (T : Table r) (x : Vec r) : Output (Vec r) :=
  vector fun i : Fin r => sum (fun j : Fin r => T[i.val][j.val]*x[j.val]) (List.finRange r)

theorem gram_value (U : Matrix (Fin E) (Fin r) ℚ) : (gramRun U).value=gramTable U := by
  simp only [gramRun,vector_value,sum_all]
  rfl

theorem rhs_value (U : Matrix (Fin E) (Fin r) ℚ) (y : Fin E→ℚ) :
    (rhsRun U y).value=Vector.ofFn (U.transpose.mulVec y) := by
  simp only [rhsRun,vector_value,sum_all]
  rfl

theorem mul_value (T : Table r) (x : Vec r) : (mulRun T x).value=(tableProduct T x).value := by
  simp only [mulRun,vector_value,sum_all]
  rfl

def dotRun (x y : Vec r) (is : List (Fin r)) := sum (fun j : Fin r => x[j]*y[j]) is

private theorem dot_same (x y : Vec r) (is : List (Fin r)) :
    (dotRun x y is).value=(dotList x y is).value ∧ (dotRun x y is).writes=CGWrites.dotWrites x y is := by
  induction is with
  | nil => exact ⟨rfl,rfl⟩
  | cons i is ih =>
    simp only [dotRun,sum,dotList,CGWrites.dotWrites] at ih ⊢
    rw [ih.1,ih.2]
    exact ⟨rfl,rfl⟩

def axpyRun (x y : Vec r) (a : ℚ) (sub : Bool) : Output (Vec r) :=
  vector fun i : Fin r =>
    let p := a*y[i]
    let s := if sub then x[i]-p else x[i]+p
    ⟨s,[p,s]⟩

private theorem axpy_same (x y : Vec r) (a : ℚ) (sub : Bool) :
    (axpyRun x y a sub).value=(axpy x y a sub).value ∧
      (axpyRun x y a sub).writes=CGWrites.updates r (fun j => a*y[j]) (coordinates (axpy x y a sub).value) := by
  constructor
  · cases sub <;> simp [axpyRun,vector_value,axpy]
  · cases sub <;> simp [axpyRun,vector,CGWrites.updates,coordinates,axpy,List.ofFn_eq_map,List.flatMap_map,Function.comp_def]

def stepRun (T : Table r) (s : State r) : Output (State r) :=
  let ap := mulRun T s.p
  let den := dotRun s.p ap.value (List.finRange r)
  let a := s.rho/den.value
  let x := axpyRun s.x s.p a false
  let res := axpyRun s.r ap.value a true
  let norm := dotRun res.value res.value (List.finRange r)
  let b := norm.value/s.rho
  let p := axpyRun res.value s.p b false
  ⟨⟨x.value,res.value,p.value,norm.value⟩,
    ap.writes++den.writes++[a]++x.writes++res.writes++norm.writes++[b]++p.writes⟩

private theorem step_same (T : Table r) (s : State r) :
    (stepRun T s).value=(step (tableProduct T) s).value ∧
    (stepRun T s).writes=CGWrites.stepWrites (tableProduct T) (fun v => (mulRun T v).writes) s := by
  simp only [stepRun,CGWrites.stepWrites,step,mul_value, (dot_same ..).1,
    (dot_same ..).2,(axpy_same ..).1,(axpy_same ..).2,dot]
  constructor <;> trivial

def loopRun (T : Table r) : ℕ → State r → Output (State r)
  | 0,s => ⟨s,[]⟩
  | k+1,s =>
    if s.rho=0 then ⟨s,[s.rho]⟩ else
      let moved := stepRun T s
      let rest := loopRun T k moved.value
      ⟨rest.value,s.rho :: (moved.writes++rest.writes)⟩

private theorem loop_same (T : Table r) (k : ℕ) (s : State r) :
    (loopRun T k s).value=(iterate (tableProduct T) k s).value ∧
    (loopRun T k s).writes=CGWrites.loop (tableProduct T) (fun v => (mulRun T v).writes) k s := by
  induction k generalizing s with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    by_cases zero : s.rho=0
    · simp [loopRun,iterate,CGWrites.loop,zero]
    · simp only [loopRun,iterate,CGWrites.loop,if_neg zero,(step_same T s).1,(step_same T s).2,
        (ih _).1,(ih _).2]; constructor <;> trivial

def solveRun (T : Table r) (v : Vec r) : Output (Vec r) :=
  let norm := dotRun v v (List.finRange r)
  let rest := loopRun T r ⟨Vector.replicate r 0,v,v,norm.value⟩
  ⟨rest.value.x,norm.writes++rest.writes⟩

theorem solve_same (T : Table r) (v : Vec r) :
    (solveRun T v).value=(solve (tableProduct T) v).value ∧
    (solveRun T v).writes=CGWrites.allWrites (tableProduct T) (fun x => (mulRun T x).writes) v := by
  simp only [solveRun,CGWrites.allWrites,solve,initial,dot,(dot_same ..).1,(dot_same ..).2,
    (loop_same ..).1,(loop_same ..).2]
  constructor <;> trivial

def coefficientsRun (U : Matrix (Fin E) (Fin r) ℚ) (y : Fin E→ℚ) : Output (Vec r) :=
  let table := gramRun U
  let rhs := rhsRun U y
  let solved := solveRun table.value rhs.value
  ⟨solved.value,table.writes++rhs.writes++solved.writes⟩

theorem coefficients_value (U : Matrix (Fin E) (Fin r) ℚ) (y : Fin E→ℚ) :
    (coefficientsRun U y).value=(coefficients U y).value := by
  simp only [coefficientsRun,gram_value,rhs_value,(solve_same ..).1]
  rfl

/-- The scalar writes of every entered CG step use the actual search
vector in the dense multiplication. The same pointwise bound also covers
Gram/RHS formation before the residual guard is first tested. -/
theorem coefficients_registers (C : KernelSnap.ZMatrix E d) (y : Fin E→ℚ) (L W : ℕ)
    (reg : SignedAnchorInput.Solve C y L W) :
    ∀ q∈(coefficientsRun (basis C).directions y).writes,numdenWidth q≤W := by
  let U := (basis C).directions
  let r := (basis C).rank
  let T := gramTable U
  let b := Vector.ofFn (U.transpose.mulVec y)
  obtain ⟨_,_,_,grams,rhs,dotRoom,initialNorm,stepRoom,_,steps,mat,_,_⟩ := reg
  intro q hit
  change q∈(gramRun U).writes ++ (rhsRun U y).writes ++ (solveRun (gramRun U).value (rhsRun U y).value).writes at hit
  rcases List.mem_append.mp hit with setup|solveHit
  · rcases List.mem_append.mp setup with g|right
    · apply vector_registers _ _ _ q g
      intro i
      refine vector_registers _ _ ?_
      intro j
      exact sum_registers _ _ ((grams i j [] (by simp)).1) (fun xs len => (grams i j xs len).2) _ (List.length_finRange.le)
    · apply vector_registers _ _ _ q right
      intro i
      exact sum_registers _ _ ((rhs i [] (by simp)).1) (fun xs len => (rhs i xs len).2) _ (List.length_finRange.le)
  · rw [gram_value,rhs_value,(solve_same _ _).2] at solveHit
    apply CGWrites.reads (fun z => numdenWidth z≤W) (tableProduct T) (fun x => (mulRun T x).writes) b _ _ q solveHit
    · intro z read
      exact (InputPolynomial.fits_length (RecursiveInputRegisters.dot_fit initialNorm read)).trans dotRoom
    · intro k hk
      dsimp only
      intro live z read
      rcases read with product|scalar
      · apply vector_registers _ _ _ z product
        intro i
        exact sum_registers _ _ ((mat k (by omega) i [] (by simp)).1)
          (fun xs len => (mat k (by omega) i xs len).2) _ (List.length_finRange.le)
      · exact (InputPolynomial.fits_length (RecursiveInputRegisters.step_fit (steps k hk live) scalar)).trans stepRoom

end Multiflow.DoubleClique.DenseReadExecution

import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedRunBounds

/-! The scale used to read the final row multipliers. After two integer
searches the program forms a rate, adds one, takes the initial reciprocal
and repeatedly multiplies the accumulator by the same factor. Record the
two operands of each of these field operations along with its opcode. -/
namespace Multiflow.DoubleClique.MultiplierScaleExecution

open OptimizedPricing SparseNewton Barrier RecursiveRoundedPriceBits
open Multiflow.AlgorithmArithmeticSparse
open RoundedSchedule (pricingSteps)
open ProjectionIntermediateReads (scaleTrace)
open private rootFrom logCost rootFrom_spec logCost_value step_nat hot_ratio
  from Multiflow.Optimization.Pricing.DoubleCliqueSparseSetup
open private powerLoop multiplyScale from Multiflow.Optimization.Pricing.DoubleCliqueBoundedMultipliers

variable {n m : ℕ} {G : Network n m}

inductive Op where
  | add | mul | div

structure Instruction where
  op : Op
  lhs : ℚ
  rhs : ℚ

def Instruction.result (i : Instruction) : ℚ :=
  match i.op with
  | .add => i.lhs + i.rhs
  | .mul => i.lhs * i.rhs
  | .div => i.lhs / i.rhs

private def products (f : ℚ) : ℕ → ℚ → ℚ × List Instruction
  | 0, t => (t, [])
  | k+1, t =>
    let i : Instruction := ⟨.mul, f, t⟩
    let rest := products f k i.result
    (rest.1, i :: rest.2)

private theorem products_value (f : ℚ) (k : ℕ) (t : ℚ) :
    (products f k t).1 = powerLoop f k t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih => exact ih (f*t)

private theorem products_length (f : ℚ) (k : ℕ) (t : ℚ) :
    (products f k t).2.length = k := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ (ih (f*t))

private theorem products_registers (f : ℚ) (k : ℕ) (t : ℚ)
    (i : Instruction) (atStep : i ∈ (products f k t).2) :
    i.lhs = f ∧ i.rhs ∈ (scaleTrace f k t).2 ∧ i.result ∈ (scaleTrace f k t).2 := by
  induction k generalizing t with
  | zero => simp [products] at atStep
  | succ k ih =>
    change i ∈ (⟨.mul,f,t⟩ : Instruction) :: (products f k (f*t)).2 at atStep
    change _ ∧ _ ∈ t :: (scaleTrace f k (f*t)).2 ∧ _ ∈ t :: (scaleTrace f k (f*t)).2
    rcases List.mem_cons.mp atStep with rfl | rest
    · refine ⟨rfl, List.mem_cons_self, List.mem_cons_of_mem _ ?_⟩
      cases k <;> exact List.mem_cons_self
    · obtain ⟨left,right,value⟩ := ih (f*t) rest
      exact ⟨left, List.mem_cons_of_mem _ right, List.mem_cons_of_mem _ value⟩

/-- Replay the three scalar initializations before entering the product loop. -/
def run (G : Network n m) (b : Fin G.nE → ℕ) : ℚ × List Instruction :=
  let r := (rows G).length
  let B := ratio b
  let rate : Instruction := ⟨.div, 1, Newton.Schedule.block r⟩
  let growth : Instruction := ⟨.add, 1, rate.result⟩
  let start : Instruction := ⟨.div, 1, B⟩
  let rest := products growth.result (pricingSteps G B) start.result
  (rest.1, rate :: growth :: start :: rest.2)

def writes (G : Network n m) (b : Fin G.nE → ℕ) :=
  (run G b).2.map Instruction.result

/-- The original meter also charges the integer searches and nine setup
operations in addition to the three field operations above. -/
def otherOps (G : Network n m) (b : Fin G.nE → ℕ) : ℕ :=
  let r := (rows G).length
  (rootFrom r r).ops + (logCost (4*(r+1)*ratio b)).ops + 9

theorem value (G : Network n m) (b : Fin G.nE → ℕ) :
    (run G b).1 = (BoundedMultipliers.scaleWork (rows G).length (ratio b)).value := by
  simp only [run, products_value, BoundedMultipliers.scaleWork, multiplyScale, (rootFrom_spec _ _).1,
    min_eq_left (Nat.sqrt_le_self _),logCost_value,pricingSteps,hot_ratio,step_nat] <;> rfl

theorem charge (G : Network n m) (b : Fin G.nE → ℕ) :
    (BoundedMultipliers.scaleWork (rows G).length (ratio b)).ops =
      (writes G b).length + otherOps G b := by
  simp only [writes, List.length_map, run, List.length_cons, products_length, otherOps,
    BoundedMultipliers.scaleWork, multiplyScale, (rootFrom_spec _ _).1,
    min_eq_left (Nat.sqrt_le_self _), logCost_value, pricingSteps, hot_ratio, step_nat,
    Newton.Schedule.block] <;> omega

/-- Read and write bounds on every instruction in this invocation. -/
theorem operands {hn : 0<n} {hm : 0<m} {c : Fin G.nE → ℕ} {W : ℕ}
    (stages : RoundedRunBounds.Stages hn hm G c W) (d : Fin G.nE → ℕ)
    (mode : d=c ∨ d=StrongSparseSpectrum.doubledTable (G:=G) c)
    (a : ProjectionExecution.Visit G) (ha : a ∈ ProjectionSearchBits.sites hn hm d)
    (i : Instruction) (hit : i ∈ (run G (ProjectionQueryBits.queryAt d a.rays)).2) :
    InputPolynomial.numdenWidth i.lhs ≤ W ∧ InputPolynomial.numdenWidth i.rhs ≤ W ∧
      InputPolynomial.numdenWidth i.result ≤ W := by
  let b := ProjectionQueryBits.queryAt d a.rays
  let r := (rows G).length
  let B := ratio b
  let f := Newton.Schedule.factor .grow r
  obtain ⟨s,hs,schedule⟩ := stages.schedule
  obtain ⟨w,hw,scales⟩ := stages.scalesAndSlacks
  have scalar {v : ℚ} (mem : v ∈ RecursiveScalarInput.scheduleScalars G b) :
      InputPolynomial.numdenWidth v ≤ W := ((schedule.1 d mode a ha).scalar v mem).trans hs
  have one : InputPolynomial.numdenWidth 1 ≤ W := scalar (by simp [RecursiveScalarInput.scheduleScalars])
  have block : InputPolynomial.numdenWidth (Newton.Schedule.block r : ℚ) ≤ W :=
    scalar (by simp [RecursiveScalarInput.scheduleScalars,r])
  have budget : InputPolynomial.numdenWidth (B : ℚ) ≤ W :=
    scalar (by simp [RecursiveScalarInput.scheduleScalars,B,ratio])
  have inv : InputPolynomial.numdenWidth (1/(B:ℚ)) ≤ W :=
    scalar (by simp [RecursiveScalarInput.scheduleScalars,B,ratio])
  have rate : InputPolynomial.numdenWidth (Newton.Schedule.rate r) ≤ W :=
    scalar (by simp [RecursiveScalarInput.scheduleScalars,r])
  have factor : InputPolynomial.numdenWidth f ≤ W :=
    scalar (by simp [RecursiveScalarInput.scheduleScalars,f,r])
  have accum : ∀ z ∈ (scaleTrace f (pricingSteps G B) (1/(B:ℚ))).2,
      InputPolynomial.numdenWidth z ≤ W := by
    obtain ⟨_,_,_,_,_,all⟩ := (scales d mode a ha).1
    exact fun z hz => (all z hz).trans hw
  change i ∈ (⟨.div,1,Newton.Schedule.block r⟩ : Instruction) ::
    ⟨.add,1,Newton.Schedule.rate r⟩ :: ⟨.div,1,B⟩ ::
    (products f (pricingSteps G B) (1/(B:ℚ))).2 at hit
  simp only [List.mem_cons] at hit
  rcases hit with rfl | rfl | rfl | rest
  · exact ⟨one, block, rate⟩
  · exact ⟨one, rate, factor⟩
  · exact ⟨one, budget, inv⟩
  · obtain ⟨left,right,result⟩ := products_registers _ _ _ i rest
    exact ⟨by simpa only [left] using factor, accum _ right, accum _ result⟩

theorem outer {hn : 0<n} {hm : 0<m} {c : Fin G.nE → ℕ} {W : ℕ}
    (stages : RoundedRunBounds.Stages hn hm G c W) (d : Fin G.nE → ℕ)
    (mode : d=c ∨ d=StrongSparseSpectrum.doubledTable (G:=G) c)
    (a : ProjectionExecution.Visit G) (ha : a ∈ ProjectionSearchBits.sites hn hm d)
    (z : ℚ) (hz : z ∈ writes G (ProjectionQueryBits.queryAt d a.rays)) :
    InputPolynomial.numdenWidth z ≤ W := by
  obtain ⟨i,hit,rfl⟩ := List.mem_map.mp hz
  exact (operands stages d mode a ha i hit).2.2

end Multiflow.DoubleClique.MultiplierScaleExecution

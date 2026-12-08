import Multiflow.Complexity.Pricing.DoubleCliquePricingRunWrites

/-! After computing the rounded pricing point, the certificate computes one
more Newton direction and uses it to recover every stationary row mass.
The two dot products in each row first form signed terms and then sum the
list from the right. The final division is the mass stored in the answer. -/
namespace Multiflow.DoubleClique.MultiplierExecutionWrites

open Multiflow.AlgorithmArithmeticSparse
open Multiflow.AlgorithmArithmeticCG (Fits)
open OptimizedPricing SparseNewton Barrier
open private BoundedMultipliers.finalScale BoundedMultipliers.weightsWork_value
  BoundedMultipliers.weights_get BoundedMultipliers.scaleWork_value from Multiflow.Optimization.Pricing.DoubleCliqueBoundedMultipliers
open private BoundedQuery.objective_budget from Multiflow.Optimization.Pricing.DoubleCliqueBoundedQuery
open private SparseNewton.lower_mem from Multiflow.Optimization.Pricing.DoubleCliqueSparseNewton
open private SparseNewton.rhsFits SparseNewton.offsetFits from Multiflow.Complexity.Pricing.DoubleCliqueLinearBitSize
open private fits_length from Multiflow.Complexity.Registers.DoubleCliqueInputPolynomial

variable {n m : ℕ} {G : Network n m}

private def partials (x : Vec d) : Terms d → List ℚ
  | [] => []
  | e :: es => partials x es ++ [rowDot (e :: es) x]

private def dotWrites (ts : Terms d) (x : Vec d) : List ℚ :=
  ts.map (fun e => scalar e.2*x[e.1.val]) ++ partials x ts

private theorem partials_length (x : Vec d) (ts : Terms d) :
    (partials x ts).length = ts.length := by
  induction ts with
  | nil => rfl
  | cons e es ih => simp [partials, ih]

private theorem dot_length (ts : Terms d) (x : Vec d) :
    (dotWrites ts x).length = 2*ts.length := by
  simp only [dotWrites,List.length_append,List.length_map,partials_length]
  omega

private theorem partials_all (P : ℚ → Prop) (x : Vec d) (ts : Terms d)
    (sub : ∀ ys, ys.Sublist ts → P (rowDot ys x)) : ∀ z ∈ partials x ts, P z := by
  induction ts with
  | nil => simp [partials]
  | cons e es ih =>
    intro z hz
    rcases List.mem_append.mp hz with earlier | last
    · exact ih (fun ys h => sub ys (h.cons e)) z earlier
    · obtain rfl := List.mem_singleton.mp last
      exact sub _ (List.Sublist.refl _)

private theorem dot_all (P : ℚ → Prop) (ts : Terms d) (x : Vec d)
    (term : ∀ e ∈ ts, P (scalar e.2*x[e.1.val]))
    (sub : ∀ ys, ys.Sublist ts → P (rowDot ys x)) : ∀ z ∈ dotWrites ts x, P z := by
  intro z hz
  rcases List.mem_append.mp hz with products | sums
  · obtain ⟨e,mem,rfl⟩ := List.mem_map.mp products
    exact term e mem
  · exact partials_all P x ts sub z sums

private def massValue (x v : Vec d) (den : ℚ) (r : Constraint d) :=
  let s := slack r x
  (1-rowDot r.terms v/s)/s/den

private def rowWrites (x v : Vec d) (den : ℚ) (r : Constraint d) : List ℚ :=
  let s := slack r x
  let a := rowDot r.terms v/s
  dotWrites r.terms x ++ (s :: (dotWrites r.terms v ++
    [a,1-a,(1-a)/s,massValue x v den r]))

private theorem row_length (x v : Vec d) (den : ℚ) (r : Constraint d) :
    (rowWrites x v den r).length = 4*r.terms.length+5 := by
  simp only [rowWrites,List.length_append,List.length_cons,List.length_nil,dot_length]
  omega

private theorem table_length (x v : Vec d) (den : ℚ) (rs : List (Constraint d)) :
    (rs.flatMap (rowWrites x v den)).length = (rs.map fun r => 4*r.terms.length+5).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.flatMap_cons,List.length_append,row_length,ih,List.map_cons,List.sum_cons]

/-- Solver-side row setup stores a rational right-hand side for every
compiled constraint. For a geometric row it subtracts two endpoint offsets. -/
theorem compilation_registers (G : Network n m) :
    (∀ r ∈ (Prepared.compile G).value, InputPolynomial.numdenWidth r.rhs ≤ 6) ∧
    (∀ (i : Coordinate n m) (v : Fin G.nV), InputPolynomial.numdenWidth (offset G i v) ≤ 3) := by
  rw [Prepared.compile_rows]
  exact ⟨fun r hr => fits_length (SparseNewton.rhsFits G r hr),
    fun i v => fits_length (SparseNewton.offsetFits G i v)⟩

/-- All rational operations after compiling the sparse rows, including the
extra direction at the rounded endpoint and one normalization per row. -/
def events (G : Network n m) (x q : Vec (dim G)) (t : ℚ) : List ℚ :=
  DirectionWrites.events G x q ++ ((2*t) ::
    (rows G).flatMap (rowWrites x (direction G x q).value (2*t)))

theorem events_length (G : Network n m) (x q : Vec (dim G)) (t : ℚ) :
    (Prepared.compile G).ops + (events G x q t).length =
      (BoundedMultipliers.weightsWork G x q t).ops := by
  rw [BoundedMultipliers.weightsWork_ops]
  simp only [events,List.length_append,List.length_cons,DirectionWrites.events_length,table_length]
  omega

/-- The last field operation for a given occurrence of a sparse row writes
precisely the entry of the measured multiplier table at that occurrence. -/
theorem row_output (G : Network n m) (x q : Vec (dim G)) (t : ℚ) (j : RowIndex G) :
    (rowWrites x (direction G x q).value (2*t) (row G j)).getLast? =
      some (BoundedMultipliers.weightsWork G x q t).value[j] := by
  rw [BoundedMultipliers.weightsWork_value,BoundedMultipliers.weights_get]
  simp [rowWrites,List.getLast?_cons,massValue,multiplier,relative]

private abbrev budget (G : Network n m) (b : Fin G.nE → ℕ) :=
  BoundedQuery.ratio G (BoundedQuery.upper b)

private abbrev endpoint (G : Network n m) (b : Fin G.nE → ℕ) :=
  RoundedSchedule.pricePoint G (SparseValue.objectiveVector G b) (budget G b)

private abbrev scale (G : Network n m) (b : Fin G.nE → ℕ) :=
  BoundedMultipliers.finalScale (rows G).length (budget G b)

private abbrev objective (G : Network n m) (b : Fin G.nE → ℕ) :=
  Newton.scale (scale G b) (SparseValue.objectiveVector G b)

/-- Trace of the extra direction and the construction of every mass in
the opening oracle's actual certificate. -/
def atQuery (G : Network n m) (b : Fin G.nE → ℕ) : List ℚ :=
  events G (endpoint G b) (objective G b) (scale G b)

theorem atQuery_length (G : Network n m) (b : Fin G.nE → ℕ) :
    (Prepared.compile G).ops + (atQuery G b).length =
      (BoundedMultipliers.weightsWork G (RoundedSchedule.pricePoint G
        (SparseValue.objectiveVector G b) (BoundedQuery.ratio G (BoundedQuery.upper b)))
        (Newton.scale (BoundedMultipliers.finalScale (rows G).length
          (BoundedQuery.ratio G (BoundedQuery.upper b))) (SparseValue.objectiveVector G b))
        (BoundedMultipliers.finalScale (rows G).length
          (BoundedQuery.ratio G (BoundedQuery.upper b)))).ops :=
  events_length _ _ _ _

/-- The same count on the exact endpoint and scale used in measuredSolve. -/
theorem atMeasuredQuery_length (G : Network n m) (b : Fin G.nE → ℕ) :
    let p := SparseValue.objectiveVector G b
    let B := BoundedQuery.ratio G (BoundedQuery.upper b)
    let x := (RoundedWork.pricePoint G p B).value
    let t := (BoundedMultipliers.scaleWork (rows G).length B).value
    (Prepared.compile G).ops + (atQuery G b).length =
      (BoundedMultipliers.weightsWork G x (Newton.scale t p) t).ops := by
  dsimp only
  rw [RoundedWork.pricePoint_value _ _ _ (BoundedQuery.objective_budget b _ (BoundedQuery.le_upper b)),
    BoundedMultipliers.scaleWork_value]
  exact atQuery_length G b

private theorem row_all {hn : 0<n} {hm : 0<m} {b : Fin G.nE → ℕ} {w : ℕ}
    (j : RowIndex G) (h : ProjectionInputBits.MultiplierRegisters hn hm b j w) :
    Fits w (2*scale G b) ∧ ∀ z ∈ rowWrites (endpoint G b)
      (direction G (endpoint G b) (objective G b)).value (2*scale G b) (row G j), Fits w z := by
  obtain ⟨terms,sums,_,slackBound,a,subtract,divide,_,twice,output,_⟩ := h
  refine ⟨twice,?_⟩
  intro z hz
  simp only [rowWrites,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with hx | rfl | hv | rfl | rfl | rfl | rfl
  · exact dot_all _ _ _ (fun e mem => (terms e mem).1) (fun ys sub => (sums ys sub).1) z hx
  · exact slackBound
  · exact dot_all _ _ _ (fun e mem => (terms e mem).2) (fun ys sub => (sums ys sub).2) z hv
  · exact a
  · exact subtract
  · exact divide
  · exact output

theorem outer {hn : 0<n} {hm : 0<m} {c : Fin G.nE → ℕ} {W : ℕ}
    (stages : RoundedRunBounds.Stages hn hm G c W) (d : Fin G.nE → ℕ)
    (mode : d=c ∨ d=StrongSparseSpectrum.doubledTable (G:=G) c)
    (a : ProjectionExecution.Visit G) (ha : a ∈ ProjectionSearchBits.sites hn hm d) :
    ∀ z ∈ atQuery G (ProjectionQueryBits.queryAt d a.rays), InputPolynomial.numdenWidth z ≤ W+1 := by
  let b := ProjectionQueryBits.queryAt d a.rays
  obtain ⟨w,hw,h⟩ := stages.outer
  have regs := (h d mode a ha).query
  have call : ProjectionQueryBits.NewtonCall b (endpoint G b) (objective G b) := .readout
  intro z hz
  rcases List.mem_append.mp hz with hd | rowsHit
  · exact fits_length (DirectionWrites.outer stages d mode a ha call z hd)
  · apply fits_length
    suffices bound : Fits w z from bound.widen hw
    rcases List.mem_cons.mp rowsHit with den | inRows
    · subst z
      let i := index G (.inr (.inl (), G.terminal (.inl ⟨0,hn⟩)))
      let j : RowIndex G := ⟨0,List.length_pos_of_mem (SparseNewton.lower_mem G i)⟩
      exact (row_all j (regs.multipliers j)).1
    · obtain ⟨r,mem,hit⟩ := List.mem_flatMap.mp inRows
      obtain ⟨i,hi,eqn⟩ := List.getElem_of_mem mem
      let j : RowIndex G := ⟨i,hi⟩
      have same : row G j = r := eqn
      rw [←same] at hit
      exact (row_all j (regs.multipliers j)).2 z hit

end Multiflow.DoubleClique.MultiplierExecutionWrites

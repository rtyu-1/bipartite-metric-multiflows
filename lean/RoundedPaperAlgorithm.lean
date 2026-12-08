import RoundedExecution
import RoundedSharpLarge
import RoundedSharpBounds
import Multiflow.Complexity.Registers.DoubleCliqueRatPrimitiveBits
import Multiflow.Complexity.Pricing.DoubleCliquePricePrimitiveExecution

/-! The constructive theorem for two nonempty terminal groups. The primal
table and dual vector are results of one sharp-grid program. Its number of
arithmetic operations depends on the graph alone. Its register-width
polynomial is chosen before reading the graph, capacities or arities. -/
namespace Multiflow.DoubleClique.RoundedPaperAlgorithm
open Island GeneratorAssembly InputPolynomial RatPrimitiveBits
variable {n m : ℕ} {G : Network n m}

private abbrev classification : MixedSharp.Classification := fun a b => AlgorithmFinal.classified a b

/-- Width of the actual integer numerator, denominator and temporary
cross-products within one rational operation on bounded operands. -/
structure PrimitiveBound (W : ℕ) : Prop where
  sum : ∀ (a b : ℚ), numdenWidth a≤W → numdenWidth b≤W → ∀ s, (RatPrimitiveBits.sum s a b).Small (2*W+1)
  product : ∀ (a b : ℚ), numdenWidth a≤W → numdenWidth b≤W → (RatPrimitiveBits.product a b).Small (2*W)
  division : ∀ (a b : ℚ), numdenWidth a≤W → numdenWidth b≤W → (inverse b).Small W ∧ (RatPrimitiveBits.product a b.inv).Small (2*W)
  negate : ∀ (a : ℚ), numdenWidth a≤W → (RatPrimitiveBits.negate a).Small W
  comparison : ∀ (a b : ℚ), numdenWidth a≤W → numdenWidth b≤W → ∀ z∈(less a b).2, z.size≤2*W

structure Verified (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE→ℕ) (W : ℕ) : Prop where
  sharp : RoundedSharpBounds.AtInput hn hm G c W
  primitive : PrimitiveBound W
  original : RoundedExecutionBounds.Input hn hm G c (@classification) W ∧ PricePrimitiveExecution.AtInput hn hm G c W
  twoPole : ∀ small : min n m≤2,
    let s := SharpArityWork.selected hn hm small G c
    RoundedExecutionBounds.Input (by decide : 0<2) s.positive s.graph s.capacity (@classification) W ∧
      PricePrimitiveExecution.AtInput (by decide : 0<2) s.positive s.graph s.capacity W
  mixed : ¬min n m≤2 →
    RoundedWholePricing.AtInput hn hm G c W ∧
    RoundedSharpLarge.SameRun hn hm c (RoundedSharpWork.general hn hm G c)
      (RoundedSolveWork.general hn hm (RoundedBitSolver.unit hn hm) c) ∧
    ∀ even : InnerEuler G c, RoundedSharpLarge.SameRun hn hm c (RoundedSharpWork.euler hn hm G c even)
      (RoundedSolveWork.euler hn hm (RoundedBitSolver.unit hn hm) c even)

/-- One polynomial in original graph size and maximum capacity bit length
for both capacity conventions and all terminal arities. -/
theorem both : ∃ A k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE→ℕ),
    Verified hn hm G c (A*(input G c)^k) := by
  obtain ⟨A,i,mixed⟩ := RoundedExecution.both
  obtain ⟨B,j,sharp⟩ := RoundedSharpBounds.both
  obtain ⟨D,l,extra⟩ := PricePrimitiveExecution.original
  let k := i+j+l
  refine ⟨(A+B+D)*2^k,k,?_⟩
  intro n m hn hm G c
  let S := input G c
  let W := (A+B+D)*2^k*S^k
  have pos : 0<S := by dsimp [S,input]; omega
  have room {d e x : ℕ} (dsmall : d≤A+B+D) (degree : e≤k) (xp : 0<x) (fit : x≤2*S) : d*x^e≤W :=
    calc
      _ ≤ (A+B+D)*x^k := Nat.mul_le_mul dsmall (Nat.pow_le_pow_right xp degree)
      _ ≤ (A+B+D)*(2*S)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fit k)
      _ = W := by dsimp [W]; rw [mul_pow,mul_assoc]
  have a : A*S^i≤W := room (by omega) (by dsimp [k]; omega) pos (by omega)
  have b : B*S^j≤W := room (by omega) (by dsimp [k]; omega) pos (by omega)
  obtain ⟨bound,visits,_,_⟩ := mixed hn hm G c
  refine ⟨(sharp hn hm G c).mono b,⟨fun x y hx hy s => sum_small s x y hx hy, fun x y hx hy => product_small x y hx hy,
      fun x y hx hy => division_small x y hx hy, fun x hx => negate_small x hx, fun x y hx hy => less_small x y hx hy⟩,
      ⟨bound.mono a,(extra hn hm G c).mono (room (by omega) (by dsimp [k]; omega) pos (by omega))⟩,?_,?_⟩
  · intro small
    let s := SharpArityWork.selected hn hm small G c
    have view := SharpArityWork.selected_view hn hm small G c
    have size := RoundedSharpInput.input_size view (Or.inl (rfl : c=c))
    have xp : 0 < input s.graph s.capacity := by unfold input; omega
    exact ⟨(mixed (by decide : 0<2) s.positive s.graph s.capacity).1.mono
      (room (by omega) (by dsimp [k]; omega) xp size),
      (extra (by decide : 0<2) s.positive s.graph s.capacity).mono
      (room (by omega) (by dsimp [k]; omega) xp size)⟩
  · intro large
    exact ⟨visits.mono a,RoundedSharpLarge.both hn hm large c⟩

open Lean Elab Command in
run_cmd do
  let deps ← collectAxioms ``both
  unless deps.all (#[``propext, ``Classical.choice, ``Quot.sound].contains) do
    throwError "Unexpected axioms in the rounded algorithm theorem: {deps}"

end Multiflow.DoubleClique.RoundedPaperAlgorithm

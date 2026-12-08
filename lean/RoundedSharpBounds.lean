import RoundedSharpWork
import Multiflow.Complexity.Arithmetic.DoubleCliqueSharpArityVisits
import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedSharpRankFee
import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedSharpPairInput
import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedTwoPoleOutput

/-! Bit bounds for the primal and dual returned on the sharp denominator.
The single two-pole input is selected by the same arity test as the solver.
The integral generator marks its own seed and every attempted pairing; its
sparse cone and its writer keep their original input capacity bounds. -/
namespace Multiflow.DoubleClique.RoundedSharpBounds
open Island GeneratorChannels SharpArityWork RoundedSharpInput
open private RoundedSharpWork.eulerReq RoundedSharpWork.anyReq RoundedSharpWork.pairEuler RoundedSharpWork.pairGeneral
  from RoundedSharpWork
variable {n m : ℕ} {G : Network n m}

def markedHalf (hn : 0<n) (hm : 0<m) (small : min n m≤2) (G : Network n m)
    (c : Fin G.nE→ℕ) (pick : PairCall→Bool) :=
  solveSmall (@RoundedSharpWork.anyReq) (fun _ _ _ => trivial) (observe (@RoundedSharpWork.pairGeneral) pick)
    (by decide) hn hm small G c trivial

def markedEuler (hn : 0<n) (hm : 0<m) (small : min n m≤2) (G : Network n m)
    (c : Fin G.nE→ℕ) (even : InnerEuler G c) (pick : PairCall→Bool) :=
  solveSmall (@RoundedSharpWork.eulerReq) (fun D b h => D.innerEuler b h) (observe (@RoundedSharpWork.pairEuler) pick)
    (by decide) hn hm small G c even

def PairRuns (hn : 0<n) (hm : 0<m) (small : min n m≤2) (G : Network n m) (c : Fin G.nE→ℕ) : Prop :=
  ∀ pick : PairCall→Bool,
    let tick := if pick (selected hn hm small G c) then 1 else 0
    let h := (RoundedSharpWork.smallHalf hn hm small G c).val
    let h' := (markedHalf hn hm small G c pick).val
    (h'.value=h.value ∧ h'.ops=h.ops+tick) ∧ ∀ even : InnerEuler G c,
      let e := (RoundedSharpWork.smallEuler hn hm small G c even).val
      let e' := (markedEuler hn hm small G c even pick).val
      e'.value=e.value ∧ e'.ops=e.ops+tick

private theorem pair_runs (hn : 0<n) (hm : 0<m) (small : min n m≤2) (G : Network n m) (c : Fin G.nE→ℕ) :
    PairRuns hn hm small G c := by
  intro pick
  exact ⟨solveSmall_tick _ _ _ pick _ hn hm small G c trivial,
    fun even => solveSmall_tick _ _ _ pick _ hn hm small G c even⟩

/-- Inputs of the actual sparse prepared cone, including both operands and the
product at every path multiplication before zero filtering. -/
structure Prepared {r : ℕ} [NeZero r] (H : Network 2 r) (c d : Fin H.nE→ℕ) (even : InnerEuler H d)
    (W : ℕ) : Prop where
  cone : RoundedFallbackExecution.Checked (by decide : 0<2) (NeZero.pos r) d even W
  products : ∀ v∈RoundedTwoPole.programOperands H d even, (∃e,v.1≤2*c e) ∧
    ∃e,v.2.1.uses e ∧ v.2.2≤v.1*v.2.2 ∧ v.1*v.2.2≤2*c e

structure PairRegisters {r : ℕ} [NeZero r] (H : Network 2 r) (c : Fin H.nE→ℕ) (W : ℕ) : Prop where
  backend : ∀ d : Fin H.nE→ℕ, d=c ∨ d=StrongSparseSpectrum.doubledTable (G:=H) c →
    TwoPole H d W ∧ ∀ even : InnerEuler H d, Prepared H c d even W
  eulerRows : ∀ even : InnerEuler H c, (RoundedTwoPole.euler H c even).value.val=RawPaths.positiveCounts
    ((RoundedTwoPole.programOperands H c even).map fun v => (v.2.1,v.1*v.2.2))
  generalRows : let d := StrongSparseSpectrum.doubledTable (G:=H) c
    let eq : d=doubleCapacity (G:=H) c := StrongSparseSpectrum.doubledTable_eq c
    let even : InnerEuler H d := eq.symm ▸ innerEuler_doubleCapacity c
    (RoundedTwoPole.general H c).value.val=RawPaths.positiveCounts
      ((RoundedTwoPole.programOperands H d even).map fun v => (v.2.1,v.1*v.2.2))

def OnLine (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE→ℕ) : Prop :=
  ∀ line : n+m≤3,
    let h := (RoundedSharpWork.smallHalf hn hm (by omega) G c).val.value
    let out := LineFlow.roundCountsWithWork hn hm line h.val c h.property.1.1
    (RoundedSharpWork.general hn hm G c).value.rows=out.value.val ∧
      LineFlow.LineRegisters h.val out.value.val c h.property.1.1

private theorem cast_rows {c : Fin G.nE→ℕ} {k j A N : ℕ} (h : k=j)
    (types : Paid G c k A N=Paid G c j A N) (x : Paid G c j A N) :
    ((types.mpr x).val.value.val)=x.val.value.val := by
  subst j
  rfl

private theorem line_run (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE→ℕ) :
    OnLine hn hm G c := by
  intro line
  refine ⟨?_,LineFlow.roundCountsWithWork_registers ..⟩
  have small : min n m≤2 := by omega
  unfold RoundedSharpWork.general
  change ((RoundedSharpWork.generalRows hn hm G c).val.value.val)=_
  unfold RoundedSharpWork.generalRows
  simp only [dif_pos small,dif_pos line]
  rw [cast_rows (by simp [denominators,small,line]),cast_rows (if_pos line)]
  rfl

/-- Both public entries, the original price used to write their common dual,
the sole selected two-pole call (if present), and the actual line output. -/
structure AtInput (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE→ℕ) (W : ℕ) : Prop where
  dual : RawRegisters hn hm c W
  general : RoundedSharpWork.Certified c (RoundedSharpWork.general hn hm G c)
  euler : ∀ even : InnerEuler G c, RoundedSharpWork.Certified c (RoundedSharpWork.euler hn hm G c even)
  small : ∀ h : min n m≤2,
    let s := selected hn hm h G c
    letI : NeZero s.right := ⟨s.positive.ne'⟩
    PairRuns hn hm h G c ∧ PairRegisters s.graph s.capacity W
  line : OnLine hn hm G c

theorem AtInput.mono {hn : 0<n} {hm : 0<m} {c : Fin G.nE→ℕ} {W U : ℕ}
    (x : AtInput hn hm G c W) (fit : W≤U) : AtInput hn hm G c U := by
  refine ⟨x.dual.mono fit,x.general,x.euler,?_,x.line⟩
  intro h
  let s := selected hn hm h G c
  letI : NeZero s.right := ⟨s.positive.ne'⟩
  obtain ⟨runs,reg⟩ := x.small h
  refine ⟨runs,?_,reg.eulerRows,reg.generalRows⟩
  intro d mode
  obtain ⟨unit,prepared⟩ := reg.backend d mode
  exact ⟨unit.mono fit,fun even => ⟨RoundedFallbackExecution.Checked.mono fit (prepared even).cone,
    (prepared even).products⟩⟩

theorem both : ∃ C k : ℕ, ∀ {n m : ℕ} (hn : 0<n) (hm : 0<m) (G : Network n m) (c : Fin G.nE→ℕ),
    AtInput hn hm G c (C*(InputPolynomial.input G c)^k) := by
  obtain ⟨A,i,raw⟩ := raw_original
  obtain ⟨B,j,unit⟩ := twoPole_original
  obtain ⟨D,t,cone⟩ := RoundedTwoPole.original_registers
  let k := i+j+t
  refine ⟨(A+B+D)*2^k,k,?_⟩
  intro n m hn hm G c
  let L := InputPolynomial.input G c
  let W := ((A+B+D)*2^k)*L^k
  have positive (H : Network n m) (d : Fin H.nE→ℕ) : 1≤InputPolynomial.input H d := by
    unfold InputPolynomial.input; omega
  have pos := positive G c
  have widen (coef e x : ℕ) (coeff : coef≤A+B+D) (deg : e≤k) (xp : 1≤x) (fits : x≤2*L) :
      coef*x^e≤W := by
    calc
      _ ≤ (A+B+D)*x^k := Nat.mul_le_mul coeff (Nat.pow_le_pow_right xp deg)
      _ ≤ (A+B+D)*(2*L)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fits k)
      _ = _ := by dsimp [W]; rw [mul_pow,mul_assoc]
  obtain ⟨gen,eu⟩ := RoundedSharpWork.both hn hm G c
  refine ⟨(raw G c c (.inl rfl) G c .direct hn hm).mono
    (widen A i L (by omega) (by dsimp [k]; omega) pos (by omega)),gen,eu,?_,line_run hn hm G c⟩
  intro h
  let s := selected hn hm h G c
  letI : NeZero s.right := ⟨s.positive.ne'⟩
  have source : View G c s.graph s.capacity := selected_view hn hm h G c
  have sized := input_size source (Or.inl (rfl : c=c))
  have sp : 1≤InputPolynomial.input s.graph s.capacity := by unfold InputPolynomial.input; omega
  refine ⟨pair_runs hn hm h G c,?_,RoundedTwoPole.euler_writes _ _,RoundedTwoPole.general_writes _ _⟩
  intro d mode
  have uq : TwoPole s.graph d (B*L^j) := by
    rcases mode with rfl|rfl
    · exact unit G c c (.inl rfl) s.graph s.capacity source
    · rw [StrongSparseSpectrum.doubledTable_eq]
      exact unit G c _ (.inr rfl) s.graph _ source.doubled
  refine ⟨uq.mono (widen B j L (by omega) (by dsimp [k]; omega) pos (by omega)),?_⟩
  intro even
  obtain ⟨check,writes⟩ := cone s.graph s.capacity d mode even
  exact ⟨RoundedFallbackExecution.Checked.mono (widen D t _ (by omega) (by dsimp [k]; omega) sp sized) check,writes⟩

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``both, ``AtInput.mono, ``TwoPole.quiet, ``solveSmall_tick, ``RawRegisters.rank_quiet, ``rank_fee] do
    let ax ← collectAxioms decl
    unless ax.all allowed.contains do
      throwError "Unexpected axioms in {decl}: {ax}"

end Multiflow.DoubleClique.RoundedSharpBounds

import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenUnitBudget
import Multiflow.Algorithm.UnitReduction.DoubleCliqueForkTagPhases

/-! Return the measured road histories of the accepted square. The scalar
and path-construction counters come from one invocation. -/
namespace Multiflow.DoubleClique.Island.MidpointRoadGrid
open AlgorithmArithmeticSparse OptimizedPricing GeneratorAssembly ForkGridPhase TwoSide.SmallPartDriver
open private scalar squareSmall from Multiflow.Algorithm.TerminalCuts.DoubleCliqueMidpointGridLeaf
variable {r : ℕ} [NeZero r]

private theorem some_rows (Q : Network 2 r) (c : Fin Q.nE→ℕ) (u : ∀e,c e≤1) (eu : InnerEuler Q c)
    (four : MidpointGridLeaf.Four Q c) (base : ℕ) (eq : scalar Q c=base) :
    (MidpointSquareWork.measured Q c base).value=some (squareSmall Q c u eu four base eq).value.val := by
  rw [MidpointSquareWork.measured_value]
  unfold squareSmall
  dsimp only
  split <;> first | contradiction | assumption

private def small (Q : Network 2 r) (c : Fin Q.nE→ℕ) (u : ∀e,c e≤1) (eu : InnerEuler Q c)
    (four : MidpointGridLeaf.Four Q c) (base : ℕ) (eq : scalar Q c=base) : Work (Answer Q c 1) := by
  let out := MidpointSquareWork.measured Q c base
  have hit := some_rows Q c u eu four base eq
  let answer := out.value.get (by rw [show out.value=_ from hit];rfl)
  have same : answer=(squareSmall Q c u eu four base eq).value.val := Option.some.inj ((Option.some_get _).trans hit)
  exact ⟨⟨answer,same.symm ▸ (squareSmall Q c u eu four base eq).value.property⟩,out.ops⟩

private theorem small_value (Q : Network 2 r) (c : Fin Q.nE→ℕ) (u : ∀e,c e≤1) (eu : InnerEuler Q c)
    (four : MidpointGridLeaf.Four Q c) (base : ℕ) (eq : scalar Q c=base) :
    (small Q c u eu four base eq).value=(squareSmall Q c u eu four base eq).value := by
  apply Subtype.ext
  exact Option.some.inj ((Option.some_get _).trans (some_rows Q c u eu four base eq))

def square (Q : Network 2 r) (d : Fin Q.nE→ℕ) (u : ∀e,d e≤1) (eu : InnerEuler Q d)
    (base : ℕ) (same : scalar Q d=base) : Work (Answer Q d 1) :=
  if h : MidpointGridLeaf.Four Q d then small Q d u eu h base same
  else
    let H := BoundedReduction.child d eu
    let b := BoundedReduction.capacity d eu
    let normal := BoundedReduction.child_normal eu
    let price := BoundedQuery.scalarReport (G:=H) (by decide) (Nat.pos_of_ne_zero (NeZero.ne r)) b
    let out := small H b normal.1 (fun v o => by rw [normal.2 v o];decide)
      (fun v o => (normal.2 v o).le) price.value rfl
    ⟨⟨BoundedReduction.project eu out.value.val,BoundedReduction.project_opt eu out.value.val out.value.property⟩,
      price.ops+out.ops⟩

theorem square_value (Q : Network 2 r) (c : Fin Q.nE→ℕ) (u : ∀e,c e≤1) (eu : InnerEuler Q c)
    (base : ℕ) (eq : scalar Q c=base) :
    (square Q c u eu base eq).value=(MidpointGridLeaf.square Q c u eu base eq).value := by
  unfold square MidpointGridLeaf.square
  split <;> simp only [small_value]

theorem four_work (Q : Network 2 r) (c : Fin Q.nE→ℕ) (u : ∀e,c e≤1) (eu : InnerEuler Q c)
    (four : MidpointGridLeaf.Four Q c) (base : ℕ) (same : scalar Q c=base) :
    (square Q c u eu base same).ops≤(MidpointGridLeaf.square Q c u eu base same).ops+256*(Q.nV+Q.nE+1)^2 := by
  simp only [square,MidpointGridLeaf.square,dif_pos four]
  exact MidpointSquareWork.measured_ops Q c u base

theorem square_work (Q : Network 2 r) (c : Fin Q.nE→ℕ) (u : ∀e,c e≤1) (eu : InnerEuler Q c)
    (eight : Frozen.LocalReports.DegreeEight Q c) (base : ℕ) (eq : scalar Q c=base)
    (S : ℕ) (room : 1+3*Q.nV+88*Q.nE≤S) :
    (square Q c u eu base eq).ops≤(MidpointGridLeaf.square Q c u eu base eq).ops+256*S^2 := by
  by_cases four : MidpointGridLeaf.Four Q c
  · exact (four_work Q c u eu four base eq).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left (by omega : Q.nV+Q.nE+1≤S) 2)) _)
  · let H := BoundedReduction.child c eu
    let b := BoundedReduction.capacity c eu
    let normal := BoundedReduction.child_normal eu
    let price := BoundedQuery.scalarReport (G:=H) (by decide) (Nat.pos_of_ne_zero (NeZero.ne r)) b
    have mass : ∑e,c e≤Q.nE :=
      (Finset.sum_le_sum (s:=Finset.univ) (fun e _ => u e)).trans_eq (by simp)
    have size := BoundedReduction.child_size_of_ordinary_degree (G:=Q) c eu 8 eight
    change H.nV+H.nE≤3*Q.nV+(10*8+8)*∑e,c e at size
    have len : H.nV+H.nE+1≤S := by omega
    have h := MidpointSquareWork.measured_ops H b normal.1 price.value
    have big := Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left len 2)
    simp only [square,MidpointGridLeaf.square,dif_neg four]
    change price.ops+(MidpointSquareWork.measured H b price.value).ops≤price.ops+
      (MidpointSquareWork.solve H b price.value).ops+256*S^2
    omega

theorem reserve_le (S : ℕ) : 256*S^2≤ForkTagPhases.rate S := by
  have h : 256≤ForkPhaseSchedule.multiplier S := by
    unfold ForkPhaseSchedule.multiplier
    have p : 0<(1+Nat.clog 2 S)^4 := by positivity
    omega
  have q : S^2≤PersistentCost.query S := Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)
  exact (Nat.mul_le_mul h q).trans_eq (Nat.mul_comm _ _)

end Multiflow.DoubleClique.Island.MidpointRoadGrid

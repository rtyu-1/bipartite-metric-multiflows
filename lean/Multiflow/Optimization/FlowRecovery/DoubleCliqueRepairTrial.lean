import Multiflow.Optimization.Rounding.DoubleCliqueRepairMesh
import Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialPhaseOne

/-! A concrete graph-bounded Phase I call for sign repair. The affine image
consists of unit-box slacks, rounded sign slacks, and both signs of each
equation residual. Its identity block keeps the direction map injective even
when the equation matrix has redundant or zero rows. -/
namespace Multiflow.DoubleClique.RepairTrial
open Matrix Finset
open Multiflow.AlgorithmArithmetic
open InitialBox (AuxiliaryAnswer mass l1)
open Multiflow.AlgorithmArithmetic.InitialCentral
variable {d E : ℕ}

private abbrev Row (E d : ℕ) := Fin 1 ⊕ (Fin d ⊕ (Fin d ⊕ (Fin d ⊕ (Fin E ⊕ Fin E))))
def count (E d : ℕ) := 1+(d+(d+(d+(E+E))))
private def join {X Y : Type} {x y : ℕ} (a : X ≃ Fin x) (b : Y ≃ Fin y) :
    X ⊕ Y ≃ Fin (x+y) := (Equiv.sumCongr a b).trans finSumFinEquiv
private def ord (E d : ℕ) : Row E d ≃ Fin (count E d) :=
  join (.refl _) (join (.refl _) (join (.refl _) (join (.refl _) (join (.refl _) (.refl _)))))

private def base (q : Fin d → ℚ) : Row E d → ℚ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1)
    (Sum.elim q (fun _ => 0))))

private def entry (C : Matrix (Fin E) (Fin d) ℚ) (r : Row E d) (i : Fin d) : ℚ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun j => if i=j then 1 else 0)
    (Sum.elim (fun j => if i=j then -1 else 0) (Sum.elim (fun j => if i=j then 1 else 0)
      (Sum.elim (fun e => C e i) (fun e => -C e i))))) r

private def slack (C : Matrix (Fin E) (Fin d) ℚ) (q z : Fin d → ℚ) : Row E d → ℚ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun i => 1+z i) (Sum.elim (fun i => 1-z i)
    (Sum.elim (fun i => q i+z i) (Sum.elim (C.mulVec z) (fun e => -C.mulVec z e)))))

private def A (C : Matrix (Fin E) (Fin d) ℚ) : Matrix (Fin (count E d)) (Fin d) ℚ :=
  fun i => entry C ((ord E d).symm i)

private def b (q : Fin d → ℚ) : Fin (count E d) → ℚ := fun i => base q ((ord E d).symm i)

private theorem eval_row (C : Matrix (Fin E) (Fin d) ℚ) (q z : Fin d → ℚ) (r : Row E d) :
    (b (E:=E) q+(A C).mulVec z) (ord E d r) = slack C q z r := by
  rcases r with i | i | i | i | e | e <;>
    simp [b,A,entry,base,slack,Matrix.mulVec,dotProduct,ite_mul,neg_mul,sum_neg_distrib,sub_eq_add_neg]

private theorem independent (C : Matrix (Fin E) (Fin d) ℚ) : InitialBox.Projection.independent (A C) := by
  intro z ker
  funext i
  have h := eval_row C (fun _ => 0) z (.inr (.inl i))
  rw [ker,add_zero] at h
  simpa [b,base,slack] using h.symm

private theorem abs_base (q : Fin d → ℚ) (hr : ∀ i, |q i| ≤ 1) (r : Row E d) :
    |base q r| ≤ 1 := by
  rcases r with i | i | i | i | e | e <;> simp [base,hr]

private theorem base_l1 (q : Fin d → ℚ) (hr : ∀ i, |q i| ≤ 1) :
    1 ≤ l1 (b (E:=E) q) ∧ l1 (b (E:=E) q) ≤ count E d := by
  constructor
  · have h := single_le_sum (s:=univ) (f:=fun i => |b (E:=E) q i|) (fun j _ => abs_nonneg _)
      (mem_univ (ord E d (.inl 0)))
    simpa [b,base,InitialBox.l1] using h
  · exact (sum_le_sum (s:=univ) (fun i _ => abs_base q hr ((ord E d).symm i))).trans_eq (by simp)

structure Trial (C : Matrix (Fin E) (Fin d) ℚ) (q : Fin d → ℚ) (Q : ℕ) where
  point : Vector ℚ d
  box : ∀ i : Fin d, |point[i]| ≤ 1
  sign : ∀ i : Fin d, -point[i] ≤ q i + 1/(Q:ℚ)
  residual : ∀ e, |C.mulVec (fun i : Fin d => point[i]) e| ≤ 1/(Q:ℚ)
  ops : ℕ

private def tol (E d Q : ℕ) : ℚ := 1/(2*(Q:ℚ)*(count E d+1))
def budget (E d Q : ℕ) :=
  let n := count E d
  let k := InitialCentral.symDim n
  Multiflow.AlgorithmArithmeticSparse.Newton.Schedule.steps k ((4/9)/PhaseOne.tolerance n 16 (tol E d Q))
    * (24*(k+1)^3) + PhaseOne.setupBudget n d + 8+d*6+n*(d+3)

/-- Read a rounded, bounded-affine trial from any realized Phase I kernel
that computes the specified central-path point. -/
@[inline] def trialUsing (C : Matrix (Fin E) (Fin d) ℚ) (q : Fin d → ℚ) (Q : ℕ) (pos : 0<Q)
    (hr : ∀ i, |q i| ≤ 1)
    (feasible : ∃ v, C.mulVec v=0 ∧ (∀ i, |v i|≤1) ∧ ∀ i, -v i≤q i)
    (kernel : Unit → Multiflow.AlgorithmArithmeticCG.Work (Point (symDim (count E d))))
    (agrees : (kernel ()).value = (PhaseOne.iterate (A C) (b (E:=E) q) 16 (tol E d Q)).value)
    (cap : ℕ) (cost : (kernel ()).ops ≤ cap) :
    {t : Trial C q Q // t.ops ≤ cap + PhaseOne.setupBudget (count E d) d + 8+d*6+(count E d)*(d+3)} := by
  let n := count E d
  let η := 1/(2*(Q:ℚ))
  have half : 0 < η := by dsimp [η]; positivity
  have twice : 2*η = 1/(Q:ℚ) := by dsimp [η]; ring
  have size := base_l1 (E:=E) q hr
  have bounded : ∃ v, ∀ i, 0 ≤ (b (E:=E) q+(A C).mulVec v) i ∧ (b (E:=E) q+(A C).mulVec v) i ≤ 2*16*l1 (b (E:=E) q) := by
    obtain ⟨v,ker,box,low⟩ := feasible
    refine ⟨v,fun i => ?_⟩
    obtain ⟨r,rfl⟩ := (ord E d).surjective i
    rw [eval_row]
    have lo := size.1
    rcases r with j | j | j | j | e | e
    · change 0 ≤ (1:ℚ) ∧ 1 ≤ _; constructor <;> linarith
    · change 0 ≤ 1+v j ∧ 1+v j ≤ _; have h := abs_le.mp (box j); constructor <;> linarith
    · change 0 ≤ 1-v j ∧ 1-v j ≤ _; have h := abs_le.mp (box j); constructor <;> linarith
    · change 0 ≤ q j+v j ∧ q j+v j ≤ _; have h := abs_le.mp (box j); have y := abs_le.mp (hr j)
      constructor <;> linarith [low j]
    · simp [slack,ker]; linarith
    · simp [slack,ker]; linarith
  have ep : 0<tol E d Q := by unfold tol; positivity
  let run := PhaseOne.solveMeasuredUsing (A C) (independent C) (b (E:=E) q) 16 (tol E d Q) (by norm_num)
    ep (fun _ => bounded) kernel agrees cap cost
  match run.value with
  | .infeasible no => exact False.elim (no (by obtain ⟨z,h⟩ := bounded; exact ⟨z,fun i => (h i).1⟩))
  | .point y aff err =>
    let z (i : Fin d) := y (ord E d (.inr (.inl i)))-1
    have aligned (r : Row E d) : y (ord E d r) = slack C q z r := by
      obtain ⟨v,hv⟩ := aff
      have eq (s : Row E d) := (congrFun hv (ord E d s)).trans (eval_row C q v s)
      have same : z=v := by
        funext i
        change y _-1=v i
        rw [eq (.inr (.inl i))]
        change 1+v i-1=v i
        ring
      rw [same]; exact eq r
    have mass_small : mass y ≤ η := by
      apply err.trans
      change (1/(2*(Q:ℚ)*(n+1)))*l1 (b (E:=E) q) ≤ 1/(2*(Q:ℚ))
      have den : (0:ℚ)<2*(Q:ℚ) := by positivity
      have dn : 0<(n:ℚ)+1 := by positivity
      have room : l1 (b (E:=E) q) ≤ (n:ℚ)+1 := size.2.trans (by linarith)
      calc
        _ ≤ (1/(2*(Q:ℚ)*(n+1)))*((n:ℚ)+1) := mul_le_mul_of_nonneg_left room (by positivity)
        _ = _ := by field_simp [den.ne',dn.ne']; ring
    have per (r : Row E d) : -η ≤ slack C q z r := by
      rw [←aligned]
      exact (neg_le_neg mass_small).trans (InitialBox.coord_ge ..)
    let u := Vector.ofFn fun j => z j/(1+η)
    have pp : 0 < 1+η := by linarith
    have get (i : Fin d) : u[i]=z i/(1+η) := Vector.getElem_ofFn i.isLt
    refine ⟨⟨u,?_,?_,?_,run.ops+run.setupOps+8+d*6+n*(d+3)⟩,?_⟩
    · intro i; rw [get,abs_div,abs_of_pos pp,div_le_one pp,abs_le]
      have lo := per (.inr (.inl i))
      have hi := per (.inr (.inr (.inl i)))
      change -η ≤ 1+z i at lo
      change -η ≤ 1-z i at hi
      constructor <;> linarith
    · intro i; rw [get,←neg_div,div_le_iff₀ pp,←twice]
      have low := per (.inr (.inr (.inr (.inl i))))
      change -η ≤ q i+z i at low
      nlinarith [mul_nonneg (show 0≤q i+1 by linarith [(abs_le.mp (hr i)).1]) half.le,sq_nonneg η]
    · intro e
      have lo := per (.inr (.inr (.inr (.inr (.inl e)))))
      have hi := per (.inr (.inr (.inr (.inr (.inr e)))))
      change -η ≤ C.mulVec z e at lo
      change -η ≤ -C.mulVec z e at hi
      have eq : C.mulVec (fun i : Fin d => u[i]) e = C.mulVec z e/(1+η) := by
        simp only [get,Matrix.mulVec,dotProduct,mul_div_assoc,Finset.sum_div]
      rw [eq,abs_div,abs_of_pos pp,div_le_iff₀ pp,←twice]
      have h : |C.mulVec z e| ≤ η := abs_le.mpr ⟨lo,by linarith⟩
      nlinarith [sq_nonneg η]
    · exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add run.ops_le run.setupOps_le) _) _) _

/-- No coordinate of the unrounded physical capacity enters the iteration
budget. The implementation here uses the existing dense Phase I kernel. -/
def trial (C : Matrix (Fin E) (Fin d) ℚ) (q : Fin d → ℚ) (Q : ℕ) (pos : 0<Q)
    (hr : ∀ i, |q i| ≤ 1)
    (feasible : ∃ v, C.mulVec v=0 ∧ (∀ i, |v i|≤1) ∧ ∀ i, -v i≤q i) :
    {t : Trial C q Q // t.ops ≤ budget E d Q} :=
  trialUsing C q Q pos hr feasible (fun _ => PhaseOne.iterate (A C) (b (E:=E) q) 16 (tol E d Q))
    rfl _ (PhaseOne.iterate_ops _ (independent C) _ _ _)

end Multiflow.DoubleClique.RepairTrial

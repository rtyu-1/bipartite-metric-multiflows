import Multiflow.Optimization.FlowRecovery.DoubleCliqueRepairTrial
import Multiflow.Optimization.Initialization.AlgorithmArithmeticInitialSparsePhaseOne

/-! Sparse Phase I for the actual rounded sign and equality constraints.
Each original nonzero appears twice, and each column supplies three box
or sign coefficients. All Newton steps reuse this one list of entries. -/
namespace Multiflow.DoubleClique.RepairTrial
open Matrix Finset Multiflow.AlgorithmArithmetic Multiflow.AlgorithmArithmetic.InitialCentral
open private Row ord A b base entry tol from Multiflow.Optimization.FlowRecovery.DoubleCliqueRepairTrial
variable {E d : ℕ}

private def diag (r : Fin d → Fin (count E d)) (a : ℚ) : SparseNewton.Entries (count E d) d :=
  List.ofFn fun j => (r j,j,a)

private def up (e : Fin E) : Row E d := .inr (.inr (.inr (.inr (.inl e))))
private def down (e : Fin E) : Row E d := .inr (.inr (.inr (.inr (.inr e))))

def inequalities (C : SparseNewton.Entries E d) : SparseNewton.Entries (count E d) d :=
  let idx := ord E d
  diag (fun j => idx (.inr (.inl j))) 1 ++
  diag (fun j => idx (.inr (.inr (.inl j)))) (-1) ++
  diag (fun j => idx (.inr (.inr (.inr (.inl j))))) 1 ++
  C.map (fun x => (idx (up x.1),x.2)) ++
  C.map (fun x => (idx (down x.1),x.2.1,-x.2.2))

theorem inequalities_length (C : SparseNewton.Entries E d) :
    (inequalities C).length = 3*d+2*C.length := by simp [inequalities,diag]; omega

private theorem residual_rows (C : SparseNewton.Entries E d) (r : Row E d) (i : Fin d) :
    SparseNewton.matrix (C.map fun x => (ord E d (up x.1),x.2)) (ord E d r) i +
    SparseNewton.matrix (C.map fun x => (ord E d (down x.1),x.2.1,-x.2.2)) (ord E d r) i =
    r.elim (fun _ => 0) (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0)
      (Sum.elim (fun _ => 0) (Sum.elim (fun e => SparseNewton.matrix C e i)
        (fun e => -SparseNewton.matrix C e i))))) := by
  induction C with
  | nil => rcases r with x|x|x|x|x|x <;> simp [SparseNewton.matrix]
  | cons x xs ih =>
    rcases r with j|j|j|j|j|j <;>
      simp [SparseNewton.matrix,up,down,List.map_map,Function.comp_def,
        ite_neg,← List.sum_neg] at ih ⊢ <;> split_ifs <;> linarith

private theorem diag_value (r : Fin d → Fin (count E d)) (a : ℚ) (x : Fin (count E d)) (i : Fin d) :
    SparseNewton.matrix (diag r a) x i = if r i = x then a else 0 := by
  simp only [SparseNewton.matrix,diag,List.map_ofFn,Fin.sum_ofFn,Function.comp_apply]
  calc
    _ = ∑ j : Fin d, if j=i then (if r j=x then a else 0) else 0 := by
      apply sum_congr rfl; intro j _
      dsimp only
      split_ifs <;> simp_all
    _ = _ := by simp

private theorem app (xs ys : SparseNewton.Entries E d) (i : Fin E) (j : Fin d) :
    SparseNewton.matrix (xs++ys) i j = SparseNewton.matrix xs i j+SparseNewton.matrix ys i j := by
  simp [SparseNewton.matrix]

theorem inequalities_matrix (C : SparseNewton.Entries E d) :
    SparseNewton.matrix (inequalities C) = A (SparseNewton.matrix C) := by
  funext x i
  obtain ⟨r,rfl⟩ := (ord E d).surjective x
  simp only [inequalities,app,diag_value,A,Equiv.symm_apply_apply,Equiv.apply_eq_iff_eq]
  rw [add_assoc _ (SparseNewton.matrix _ _ _) (SparseNewton.matrix _ _ _),residual_rows]
  rcases r with j|j|j|j|j|j <;> simp [entry]

def sparseBudget (E d nz Q : ℕ) :=
  let n := count E d
  let r := (4/9)/PhaseOne.tolerance n 16 (tol E d Q)
  let l := 3*d+2*nz
  let k := Multiflow.AlgorithmArithmeticSparse.Newton.Schedule.steps (symDim n) r
  k*(1800*(1+n+d+l)^2)+(l+35*n+20+2*Nat.clog 2 ⌈r⌉₊+1) +
    PhaseOne.setupBudget n d + 8+d*6+n*(d+3) + nz

/-- Run the sparse Newton loop and read the same signed trial. The input
is a list of nonzero coefficients, with duplicate entries allowed. -/
def sparse (C : SparseNewton.Entries E d) (q : Fin d → ℚ) (Q : ℕ) (pos : 0<Q)
    (hr : ∀ i, |q i| ≤ 1)
    (feasible : ∃ v, (SparseNewton.matrix C).mulVec v=0 ∧ (∀ i, |v i|≤1) ∧ ∀ i, -v i≤q i) :
    {t : Trial (SparseNewton.matrix C) q Q // t.ops ≤ sparseBudget E d C.length Q} := by
  let cells := inequalities C
  let n := count E d
  let p := b (E:=E) q
  let δ := tol E d Q
  let run := fun (_ : Unit) => SparseNewton.iterate cells p 16 δ
  have eq : (run ()).value = (PhaseOne.iterate (A (SparseNewton.matrix C)) p 16 δ).value := by
    rw [← inequalities_matrix C]
    exact SparseNewton.iterate_value cells p 16 δ
  let t := trialUsing (SparseNewton.matrix C) q Q pos hr feasible run eq _
    (SparseNewton.iterate_ops cells p 16 δ)
  refine ⟨{t.val with ops := t.val.ops+C.length},?_⟩
  have charged := Nat.add_le_add_right t.property C.length
  simpa only [cells,SparseNewton.setup,inequalities_length,sparseBudget,n,p,δ] using charged

end Multiflow.DoubleClique.RepairTrial

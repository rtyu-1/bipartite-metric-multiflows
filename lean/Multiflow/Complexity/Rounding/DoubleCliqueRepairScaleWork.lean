import Multiflow.Optimization.Rounding.DoubleCliqueRepairSchedule

/-! Shared arithmetic for the integer scale used throughout sign repair. -/
namespace Multiflow.DoubleClique.RepairSchedule
open Multiflow.AlgorithmArithmeticSparse (Work)
open private cofactorBound from Multiflow.Optimization.SupportReduction.DoubleCliqueKernelSnap

private structure Products where
  factorial : ℕ
  first : ℕ
  second : ℕ

/-- Advance both powers and the factorial in the same loop. -/
private def products (a b : ℕ) : ℕ → Work Products
  | 0 => ⟨⟨1,1,1⟩,0⟩
  | j+1 =>
    let w := products a b j
    ⟨⟨(j+1)*w.value.factorial,w.value.first*a,w.value.second*b⟩,w.ops+4⟩

private theorem products_spec (a b j : ℕ) :
    let w := products a b j
    w.value.factorial = j.factorial ∧ w.value.first = a^j ∧
      w.value.second = b^j ∧ w.ops = 4*j := by
  induction j with
  | zero => simp [products]
  | succ j ih =>
    obtain ⟨f,p,q,c⟩ := ih
    simp [products,Nat.factorial_succ,pow_succ,f,p,q,c,Nat.mul_succ]

/-- Compute the shared coefficient bound once. The rectangular dimensions
and the input coefficient bound may include zero. -/
def scaleWork (E d M : ℕ) : Work ℕ :=
  let e1 := E+1
  let m2 := M*M
  let a := E*m2+1
  let b := e1*m2+1
  let w := products a b E
  let C := w.value.factorial*w.value.first
  let F := E*(C*(E*M))
  let J := (e1*w.value.factorial)*(w.value.second*b)
  let FM := F*M
  let H := FM + F*(M+d*(M*FM))
  ⟨1+d*H+d*J+F,w.ops+24⟩

theorem scaleWork_value (E d M : ℕ) : (scaleWork E d M).value = scale E d M := by
  obtain ⟨f,p,q,_⟩ := products_spec (E*(M*M)+1) ((E+1)*(M*M)+1) E
  simp only [scaleWork,f,p,q,scale,Nat.factorial_succ,pow_succ,pow_two,
    SignReader.height,KernelSnap.factor,cofactorBound,pow_zero,one_mul]

theorem scaleWork_ops (E d M : ℕ) : (scaleWork E d M).ops = 4*E+24 := by
  exact congrArg (·+24) (products_spec (E*(M*M)+1) ((E+1)*(M*M)+1) E).2.2.2

end Multiflow.DoubleClique.RepairSchedule

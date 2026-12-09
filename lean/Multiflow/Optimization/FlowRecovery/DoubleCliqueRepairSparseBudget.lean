import Multiflow.Optimization.Rounding.DoubleCliqueRepairSchedule
import Multiflow.Optimization.Rounding.DoubleCliqueRepairSparseTrial
import Multiflow.Optimization.Rounding.DoubleCliqueRepairRound

/-! Bounds on the actual sparse repair call and one entire repair round,
in terms of the row, column, and nonzero counts of the equation matrix. -/
namespace Multiflow.DoubleClique.RepairSchedule
open Multiflow.AlgorithmArithmetic
open Multiflow.AlgorithmArithmeticSparse.Newton
open InitialCentral
open private tol from Multiflow.Optimization.FlowRecovery.DoubleCliqueRepairTrial

def width (E d nz : ℕ) := size E d+nz

def weight (E d nz M : ℕ) :=
  let S := width E d nz
  S^3*(S.sqrt+1)*logarithm E d M

private theorem absorb (E d nz M : ℕ) :
    let S := width E d nz
    let L := logarithm E d M
    let T := weight E d nz M
    S^3 ≤ T ∧ S^2*L ≤ T ∧ S ≤ T ∧ S*L ≤ T ∧ 1 ≤ T := by
  let S := width E d nz
  let L := logarithm E d M
  have h : 0<S := by dsimp [S,width,size];omega
  have l : 0<L := by dsimp [L,logarithm];omega
  have a : S≤S^2 := Nat.le_self_pow (by decide) _
  have b : S^2≤S^3 := Nat.pow_le_pow_right h (by decide)
  have c : S^3 ≤ S^3*(S.sqrt+1) := Nat.le_mul_of_pos_right _ (by omega)
  have f : S^3*(S.sqrt+1) ≤ S^3*(S.sqrt+1)*L := Nat.le_mul_of_pos_right _ l
  refine ⟨c.trans f,Nat.mul_le_mul_right _ (b.trans c),a.trans (b.trans (c.trans f)),
    Nat.mul_le_mul_right _ (a.trans (b.trans c)),(show 1≤S from h).trans (a.trans (b.trans (c.trans f)))⟩

/-- Sparse Phase I work, with each nonzero in the equation matrix counted
once in the size parameter, including repeated physical entries. -/
theorem sparse_budget (E d nz M : ℕ) :
    RepairTrial.sparseBudget E d nz (precision E d M) ≤ 15000000000*weight E d nz M := by
  let s := size E d
  let S := width E d nz
  let L := logarithm E d M
  let T := weight E d nz M
  let n := RepairTrial.count E d
  let k := symDim n
  let Q := precision E d M
  let ratio := (4/9)/PhaseOne.tolerance n 16 (tol E d Q)
  let cells := 3*d+2*nz
  have ss : s≤S := by dsimp [S,s,width];omega
  have ds : d≤S := by dsimp [S,s,width,size];omega
  have ns : n≤3*S := by dsimp [n,S,RepairTrial.count,width,size];omega
  have ks : k≤9*S := by dsimp [k,n,S,RepairTrial.count,width,size,symDim];omega
  have zs : nz≤S := by dsimp [S,width];omega
  have cs : cells≤3*S := by dsimp [cells,S,width,size];omega
  have sz : 1≤S := by dsimp [S,width,size];omega
  have sc : 1+n+d+cells≤8*S := by omega
  have st := steps_bound E d M
  change Schedule.steps k ratio ≤ 126000*s*(s.sqrt+1)*L at st
  have lift := Nat.mul_le_mul_right L (Nat.mul_le_mul
    (Nat.mul_le_mul_left 126000 ss) (Nat.add_le_add_right (Nat.sqrt_le_sqrt ss) 1))
  have main := Nat.mul_le_mul (st.trans lift)
    (Nat.mul_le_mul_left 1800 (Nat.pow_le_pow_left sc 2))
  have loop : Schedule.steps k ratio*(1800*(1+n+d+cells)^2) ≤ 14515200000*T := by
    apply main.trans_eq
    change _ = 14515200000*(S^3*(S.sqrt+1)*L)
    ring
  have short := schedule_log E d M
  change Nat.clog 2 ⌈ratio⌉₊ ≤ 420*s*L at short
  have lg : Nat.clog 2 ⌈ratio⌉₊ ≤ 420*(S*L) := short.trans (by
    rw [← Nat.mul_assoc];exact Nat.mul_le_mul_right L (Nat.mul_le_mul_left 420 ss))
  have rect := Nat.mul_le_mul (Nat.mul_le_mul_left 2 ks) (show d+n≤4*S by omega)
  have dx := Nat.mul_le_mul ns (show d+3≤4*S by omega)
  have area : 2*k*(d+n) ≤ 72*S^2 := rect.trans_eq (by ring)
  have ar : n*(d+3) ≤ 12*S^2 := dx.trans_eq (by ring)
  have absor := absorb E d nz M
  change S^3 ≤ T ∧ S^2*L ≤ T ∧ S ≤ T ∧ S*L ≤ T ∧ 1 ≤ T at absor
  obtain ⟨cube,_,single,sl,one⟩ := absor
  have sqr : S^2≤T := (Nat.pow_le_pow_right sz (by decide : 2≤3)).trans cube
  change Schedule.steps k ratio*(1800*(1+n+d+cells)^2)+(cells+35*n+20+2*Nat.clog 2 ⌈ratio⌉₊+1)+
    ((6*n+2)+(2*k*(d+n)+35*n+20))+8+d*6+n*(d+3)+nz ≤ 15000000000*T
  omega

/-- Entire numerical repair round. This includes the mesh preparation,
the sparse trial, and the exact snap back to the original affine fiber. -/
theorem sparse_round (E d nz M : ℕ) :
    RepairRound.budgetWith E d (scale E d M) (RepairTrial.sparseBudget E d nz) ≤
      15000010000*weight E d nz M := by
  let s := size E d
  let S := width E d nz
  let L := logarithm E d M
  let T := weight E d nz M
  let Q := precision E d M
  let w := Nat.clog 2 (2*Q+1)
  have ss : s≤S := by dsimp [s,S,width];omega
  have ds : d≤S := by dsimp [S,width,size];omega
  have d1 : d+1≤S := by dsimp [S,width,size];omega
  have es : 1+E+d≤S := by dsimp [S,width,size];omega
  have lpos : 0<L := by dsimp [L,logarithm];omega
  have sp : 0<S := by dsimp [S,width,size];omega
  have wbound := (mesh_log E d M).trans (Nat.mul_le_mul_right L (Nat.mul_le_mul_left 402 ss))
  change w ≤ 402*S*L at wbound
  have one : 1≤S*L := Nat.mul_pos sp lpos
  have scans : 3*w+7 ≤ 1213*(S*L) := by
    rw [Nat.mul_assoc] at wbound
    omega
  have p := Nat.mul_le_mul ds scans
  have passes : d*(3*w+7) ≤ 1213*(S^2*L) := p.trans_eq (by ring)
  have e3 := Nat.pow_le_pow_left es 3
  have d2 := Nat.pow_le_pow_left d1 2
  obtain ⟨cube,square,single,sl,tw⟩ := absorb E d nz M
  change S^3≤T at cube
  change S^2*L≤T at square
  change S*L≤T at sl
  change 1≤T at tw
  have sqr : S^2≤T := (Nat.pow_le_pow_right sp (by decide : 2≤3)).trans cube
  have trial := sparse_budget E d nz M
  change RepairTrial.sparseBudget E d nz Q ≤ 15000000000*T at trial
  change (7+4*w+d*(3*w+7)) + RepairTrial.sparseBudget E d nz Q + 40*(1+E+d)^3 + 8*(d+1)^2+18 ≤
    15000010000*T
  rw [Nat.mul_assoc] at wbound
  omega

end Multiflow.DoubleClique.RepairSchedule

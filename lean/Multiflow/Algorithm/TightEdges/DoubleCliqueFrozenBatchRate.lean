import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenBatchSelector
import Multiflow.Complexity.Arithmetic.DoubleCliqueConeFirstForkWork

/-! Amortized frozen-batch selection, fork probes and physical scan overhead
across the short, positive cone in the original arithmetic input size. -/
namespace Multiflow.DoubleClique.FrozenBatchRate
open Island Island.FrozenBatchSelector Island.PositiveSweepWork GeneratorChannels
open private allowance_mono from Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveSweepWork
open private dims from Multiflow.Complexity.Arithmetic.DoubleCliqueConeFirstForkWork
variable {n m : ℕ}

def selectorBudget (S : ℕ) :=
  (2*S+1)*visitBudget S+(S+1)*(12*(S+1)^2+S*S)

def driverBudget (S : ℕ) := 9*S*ForkTagPhases.rate S+selectorBudget S

theorem visitBudget_mono {S T : ℕ} (h : S≤T) : visitBudget S≤visitBudget T := by
  unfold visitBudget
  gcongr
  exact allowance_mono (by omega)

theorem selectorBudget_mono {S T : ℕ} (h : S≤T) : selectorBudget S≤selectorBudget T := by
  unfold selectorBudget
  gcongr
  exact visitBudget_mono h

theorem driverBudget_mono {S T : ℕ} (h : S≤T) : driverBudget S≤driverBudget T := by
  unfold driverBudget ForkTagPhases.rate PersistentCost.query ForkPhaseSchedule.multiplier
  gcongr
  · exact Nat.sqrt_le_sqrt h
  · exact Nat.clog_mono_right 2 h
  · exact selectorBudget_mono h

/-- A linear number of batch visits at a graph of size S has exponent 7/2. -/
theorem budget_growth {S x : ℕ} (fit : S+4≤x) :
    driverBudget S≤28000000000*x^3*(x.sqrt+1)*(1+Nat.clog 2 x)^4 := by
  let M := x^2*(x.sqrt+1)*(1+Nat.clog 2 x)^4
  have le : S≤x := by omega
  have pos : 1≤x := by omega
  have sq : x^2≤M := by
    have root : x^2≤x^2*(x.sqrt+1) := Nat.le_mul_of_pos_right _ (by omega)
    exact root.trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega)))
  have pow2 : x≤x^2 := by simpa using Nat.pow_le_pow_right pos (by decide : 1≤2)
  have full := pow2.trans sq
  have one : 1≤M := pos.trans full
  have short : (S+1)^2≤M := (Nat.pow_le_pow_left (by omega : S+1≤x) 2).trans sq
  have m := allowance_mono fit
  have ap : allowance x=1280000000*M := by unfold allowance;dsimp only [M]; ring
  rw [ap] at m
  have vb : visitBudget S≤5120000056*M := by unfold visitBudget; omega
  have s2 : S*S≤M := (Nat.mul_le_mul le le).trans (by simpa [pow_two] using sq)
  have init : selectorBudget S ≤ (3*x)*(5120000056*M)+x*(13*M) := by
    unfold selectorBudget
    exact Nat.add_le_add (Nat.mul_le_mul (by omega) vb) (Nat.mul_le_mul (by omega) (by omega))
  have fbound : ForkTagPhases.rate S ≤ 1280000000*M := by
    have h := allowance_mono le
    rw [ap] at h
    exact (show ForkTagPhases.rate S=allowance S by
      unfold ForkTagPhases.rate PositiveSweepWork.allowance PersistentCost.query ForkPhaseSchedule.multiplier
      ring).le.trans h
  have all := Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left 9 le) fbound) init
  apply all.trans
  calc
    _ = 26880000181*(x*M) := by ring
    _ ≤ 28000000000*(x*M) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by dsimp only [M]; ring

def coefficient := 28000000000*53312^3*246*20^4

/-- Sum over all positive generators. This also covers the optional
initial scalar in each generator's complete fork phase. -/
theorem cone_budget (G : Network n m) :
    let N := inputSize G
    let L := 1+Nat.clog 2 N
    G.nE*driverBudget (6*(2*childDimension G)) ≤ coefficient*N^4*(N.sqrt+1)*L^11 := by
  let N := inputSize G
  let L := 1+Nat.clog 2 N
  let D := 2*childDimension G
  obtain ⟨sz,rt,lg⟩ := dims G
  change D≤6664*N*L^2 at sz
  change D.sqrt+1≤82*(N.sqrt+1)*L at rt
  change 1+Nat.clog 2 D≤17*L at lg
  have dp : 2≤D := by
    have dpos : 0<childDimension G := by unfold childDimension inputSize; positivity
    dsimp only [D]; omega
  have size : 8*D ≤ 53312*N*L^2 := (Nat.mul_le_mul_left 8 sz).trans_eq (by ring)
  have root : (8*D).sqrt+1≤246*(N.sqrt+1)*L := by
    have small : (8*D).sqrt+1≤3*(D.sqrt+1) := by
      apply Nat.succ_le_of_lt
      apply Nat.sqrt_lt'.2
      calc 8*D ≤ 9*D := by omega
           _ < 9*(D.sqrt+1)^2 := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_sqrt' D) (by decide)
           _ = _ := by ring
    exact small.trans ((Nat.mul_le_mul_left 3 rt).trans_eq (by ring))
  have logs : 1+Nat.clog 2 (8*D)≤20*L := by
    have a : Nat.clog 2 (8*D) ≤ 3+Nat.clog 2 D := by
      apply (Nat.le_pow_iff_clog_le (by decide : 1<2)).mp
      rw [pow_add]
      exact Nat.mul_le_mul (by decide) (Nat.le_pow_clog (by decide) D)
    have : 0<L := by dsimp [L]; omega
    omega
  have per := (budget_growth (S:=6*D) (x:=8*D) (by omega)).trans
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 28000000000 (Nat.pow_le_pow_left size 3)) root)
      (Nat.pow_le_pow_left logs 4))
  have edges : G.nE≤N := by dsimp [N,inputSize];omega
  exact (Nat.mul_le_mul edges per).trans_eq (by unfold coefficient; ring)

end Multiflow.DoubleClique.FrozenBatchRate

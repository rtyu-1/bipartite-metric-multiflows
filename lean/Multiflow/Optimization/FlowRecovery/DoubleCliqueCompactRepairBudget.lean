import Multiflow.Optimization.SupportReduction.DoubleCliqueCompactTightSystem
import Multiflow.Optimization.Rounding.DoubleCliqueGridPricingWork
import Multiflow.Optimization.FlowRecovery.DoubleCliqueRepairSparseBudget
import Multiflow.Algorithm.Certificates.DoubleCliqueStrongSparseFeasibility

/-! Convert all dimensions of sign repair on the tight physical system to
the original vertex and edge counts. -/
namespace Multiflow.DoubleClique.CompactRepairBudget
open CompactTightSystem OptimizedPricing OptimizedPricing.SparseNewton
open private lanes from Multiflow.Optimization.Rounding.DoubleCliqueGridPricingWork
open private log_monomial from Multiflow.Optimization.Pricing.DoubleCliqueSparseQueryBudget
variable {n m : ℕ}

theorem shape (G : Network n m) (nz M : ℕ) (card : nz≤3*colCount G) (small : M≤2) :
    let s := 1+G.nV+G.nE
    let L := 1+Nat.clog 2 s
    let S := RepairSchedule.width (rowCount G) (colCount G) nz
    S ≤ 100*s*L ∧ S.sqrt+1 ≤ 10*(s.sqrt+1)*L ∧
      RepairSchedule.logarithm (rowCount G) (colCount G) M ≤ 10*L := by
  let s := 1+G.nV+G.nE
  let L := 1+Nat.clog 2 s
  let u := LaneClass.count n m
  let E := rowCount G
  let d := colCount G
  let S := RepairSchedule.width E d nz
  have sp : 1≤s := by dsimp [s];omega
  have lp : 1≤L := by dsimp [L];omega
  have leL : L≤s*L := Nat.le_mul_of_pos_left _ sp
  have les : s≤s*L := Nat.le_mul_of_pos_right _ lp
  have bound := (lanes G).1
  have cls : u ≤ 8*L := by
    change 1+k n m ≤ 4*L at bound
    dsimp [u,LaneClass.count]
    omega
  have vs : G.nV≤s := by dsimp [s];omega
  have es : G.nE≤s := by dsimp [s];omega
  have rv := Nat.mul_le_mul cls vs
  have ce := Nat.mul_le_mul cls (Nat.add_le_add es es)
  have rows : E≤9*(s*L) := by
    change G.nE+u*G.nV ≤ _
    nlinarith only [rv,es,les]
  have cols : d≤17*(s*L) := by
    change G.nE+u*(G.nE+G.nE) ≤ _
    nlinarith only [ce,es,les]
  change nz≤3*d at card
  have width : S ≤ 100*s*L := by
    change 2+E+d+nz ≤ _
    rw [Nat.mul_assoc];omega
  have root : S.sqrt+1 ≤ 10*(s.sqrt+1)*L := by
    apply Nat.succ_le_of_lt
    apply Nat.sqrt_lt'.2
    have h := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_sqrt' s) lp
    have l2 := Nat.le_self_pow (by decide : 2≠0) L
    have z := Nat.mul_le_mul_left ((s.sqrt+1)^2) l2
    nlinarith only [h,width,z]
  have range : RepairSchedule.size E d+M ≤ 2^7*s^1*L^1 := by
    have s0 : RepairSchedule.size E d ≤ S := by dsimp [S,RepairSchedule.width];omega
    norm_num
    rw [Nat.mul_assoc] at width ⊢;omega
  have log := log_monomial _ s L 7 1 1 range
  have llog : Nat.clog 2 L ≤ L :=
    (Nat.le_pow_iff_clog_le (by decide : 1<2)).mp (Nat.lt_two_pow_self : L<2^L).le
  have smalllog : RepairSchedule.logarithm E d M ≤ 10*L := by
    unfold RepairSchedule.logarithm
    dsimp only [L] at log ⊢
    dsimp only [L] at llog
    omega
  exact ⟨width,root,smalllog⟩

/-- The dense support encoding after sign repair is quartic in the
row and column counts of the compact system. -/
theorem encoding (G : Network n m) :
    let s := 1+G.nV+G.nE
    let L := 1+Nat.clog 2 s
    64*(1+rowCount G+colCount G)^4 ≤ 6400000000*s^4*L^4 := by
  let s := 1+G.nV+G.nE
  let L := 1+Nat.clog 2 s
  have raw := (shape G 0 0 (by omega) (by decide)).1
  have le : 1+rowCount G+colCount G ≤ 100*s*L := (by
      dsimp [RepairSchedule.width,RepairSchedule.size] at raw
      dsimp [s,L];omega)
  exact (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left le 4)).trans_eq (by ring)

/-- Multiplying the sparse single-round envelope by every possible
protected coordinate gives the original graph's four-and-a-half power.
The six logarithms include the signed bit classes. -/
theorem all_rounds (G : Network n m) (nz M : ℕ) (card : nz≤3*colCount G) (small : M≤2) :
    let s := 1+G.nV+G.nE
    let L := 1+Nat.clog 2 s
    let S := RepairSchedule.width (rowCount G) (colCount G) nz
    S*RepairSchedule.weight (rowCount G) (colCount G) nz M ≤
      10000000000*s^4*(s.sqrt+1)*L^6 := by
  let s := 1+G.nV+G.nE
  let L := 1+Nat.clog 2 s
  let S := RepairSchedule.width (rowCount G) (colCount G) nz
  obtain ⟨w,r,l⟩ := shape G nz M card small
  have total := Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left w 4) r) l
  change S*(S^3*(S.sqrt+1)*RepairSchedule.logarithm _ _ M) ≤ _
  calc _ = S^4*(S.sqrt+1)*RepairSchedule.logarithm _ _ M := by ring
       _ ≤ _ := total
       _ = 10000000000*s^4*(s.sqrt+1)*L^6 := by ring

/-- Setup, signed anchor, and every actual branch of the sign driver
fit in the same envelope as the sparse correction rounds. -/
theorem rhs_budget (E d nz M : ℕ) :
    let S := RepairSchedule.width E d nz
    let T := RepairSchedule.weight E d nz (M+1)
    StrongFeasibility.sparseRhsBudget E d nz M ≤ 16000000000*(S*T) := by
  let S := RepairSchedule.width E d nz
  let L := RepairSchedule.logarithm E d (M+1)
  apply (StrongFeasibility.sparseRhsBudget_le E d nz M).trans
  change 15000010500*S^4*(S.sqrt+1)*L ≤ 16000000000*(S*(S^3*(S.sqrt+1)*L))
  calc _ = 15000010500*(S*(S^3*(S.sqrt+1)*L)) := by ring
       _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

/-- The complete sparse feasibility budget on the compact double-clique
system, with entries bounded by one, in physical graph units. -/
theorem compact_rhs (G : Network n m) (nz : ℕ) (card : nz≤3*colCount G) :
    let s := 1+G.nV+G.nE
    let L := 1+Nat.clog 2 s
    StrongFeasibility.sparseRhsBudget (rowCount G) (colCount G) nz 1 ≤
      160000000000000000000*s^4*(s.sqrt+1)*L^6 := by
  have h := rhs_budget (rowCount G) (colCount G) nz 1
  have graph := all_rounds G nz 2 card (by decide)
  apply h.trans
  exact (Nat.mul_le_mul_left 16000000000 graph).trans_eq (by ring)

end Multiflow.DoubleClique.CompactRepairBudget

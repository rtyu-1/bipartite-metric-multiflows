import Multiflow.Algorithm.TerminalCuts.DoubleCliqueConstantCover
import Multiflow.Optimization.Pricing.DoubleCliqueSparseQueryBudget

/-! Scalar work after the capped solve. Both passes use the same star table.
The second pass includes the score test on every threshold and enough work
to materialize every vertex label, even for the rejected thresholds. -/
namespace Multiflow.DoubleClique.ConstantCover
open Threshold CoordinateDistances OptimizedPricing
variable {n m : ℕ} {G : Network n m}

def sweepOps (p : SparseWitness.Prices G) (hn : 0<n) (hm : 0<m) : ℕ :=
  let table := sparseTable G p.coordinates
  let points := p.points hn hm
  let P := fun v : Fin G.nV => points[v]
  let record := fun t => scoreOps G P t + 1 + ∑ v, (P v).roundOps t
  (∑ t : Terminal n m, ∑ v, (table.entry t v).2) + G.nV * (n+m+4) +
    searchOps G P + 6*G.nV + ((1 :: candidates P).map record).sum

theorem sweepOps_le_cubic (p : SparseWitness.Prices G) (hn : 0<n) (hm : 0<m) :
    sweepOps p hn hm ≤ 180 * (1 + G.nV + G.nE)^3 := by
  let S := 1 + G.nV + G.nE
  let P := fun v : Fin G.nV => (p.points hn hm)[v]
  have hS : 1 ≤ S := by dsimp [S]; omega
  have hV : G.nV ≤ S := by dsimp [S]; omega
  have hE : G.nE ≤ S := by dsimp [S]; omega
  have roots : n + m ≤ G.nV := by simpa [Terminal] using Fintype.card_le_of_injective G.terminal G.terminal_injective
  have axis : 4 * (1 + (n.log2+1) + (m.log2+1)) ≤ 16*S := by
    have := Nat.log2_le_self n; have := Nat.log2_le_self m; omega
  have first := (sparseTable_work G p.coordinates).trans
    (Nat.mul_le_mul (Nat.mul_le_mul (roots.trans hV) hV) axis)
  have pre : G.nV * (n+m+4) ≤ S*(5*S) := Nat.mul_le_mul hV (by omega)
  have count : 2*G.nV+1 ≤ 3*S := by omega
  have charge : 16*G.nE+1 ≤ 17*S := by omega
  have search := (searchOps_le G P).trans (Nat.add_le_add (Nat.mul_le_mul_left 6 hV) (Nat.mul_le_mul count charge))
  let record := fun t => scoreOps G P t + 1 + ∑ v, (P v).roundOps t
  have item (t : ℚ) : record t ≤ 23*S := by
    have labels : ∑ v, (P v).roundOps t ≤ G.nV * 6 := by
      simpa using Finset.sum_le_sum (s:=Finset.univ) (fun v _ => RatPoint.roundOps_le (P v) t)
    have score := scoreOps_le G P t
    dsimp only [record]; omega
  have add (ts : List ℚ) : (ts.map record).sum ≤ ts.length * (23*S) := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      rw [Nat.succ_mul,add_comm (record t)]
      exact Nat.add_le_add ih (item t)
  have second := (add (1 :: candidates P)).trans (Nat.mul_le_mul_right _
    (show (1 :: candidates P).length ≤ 3*S by
      have := candidates_length P; simp only [List.length_cons]; omega))
  have all := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add first pre) search)
    (Nat.mul_le_mul_left 6 hV)) second
  change sweepOps p hn hm ≤ 180*S^3
  apply all.trans
  have sq := Nat.pow_le_pow_right hS (show 2≤3 by decide)
  have lin := Nat.pow_le_pow_right hS (show 1≤3 by decide)
  nlinarith only [sq,lin]

end Multiflow.DoubleClique.ConstantCover

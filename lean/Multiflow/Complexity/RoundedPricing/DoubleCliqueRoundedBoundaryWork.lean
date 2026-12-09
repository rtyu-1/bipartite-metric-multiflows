import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedLiveCore
import Multiflow.Complexity.Recursion.DoubleCliqueLiveCoreRates

/-! The final scan of ordinary edges prices the successive sets left
after each batch. The measured bill uses the number of probes actually run. -/
namespace Multiflow.DoubleClique.Island.RoundedLiveCore
open OptimizedPricing AlgorithmArithmeticSparse BatchPriceQuery LiveCore
open private label aux boundary from Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedLiveCore
open private tab_eq from Multiflow.Complexity.Arithmetic.DoubleCliqueBoundaryPriceWork
open private allowance_mono from Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedPositiveCalls
open private ordinaryList from Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveSweepWork
open private sizes from Multiflow.Complexity.Recursion.DoubleCliqueLiveCoreRates
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE→ℕ}

private theorem label_le (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (unit : ∀ i,c i≤1)
    (U : Finset (Fin G.nE)) {S : ℕ} (room : 1+G.nV+G.nE≤S) :
    (label hn hm c U).ops+12*(G.nE+1)^2≤RoundedPositiveCalls.visitBudget n m S := by
  have card := (Finset.card_le_univ U).trans_eq (Fintype.card_fin _)
  have scaleMax : BatchPriceQuery.scale U≤4*G.nE+1 := by unfold BatchPriceQuery.scale;omega
  have bounds (j) : probe c U j≤4*G.nE+1 := by
    have le := (Nat.mul_le_mul_left (BatchPriceQuery.scale U) (unit j)).trans_eq (Nat.mul_one _)
    unfold probe
    split <;> omega
  unfold label
  dsimp only
  rw [tab_eq]
  have price := (RoundedPositiveCalls.labels_cost (G:=G) hn hm _ bounds).trans
    (allowance_mono (show 1+G.nV+G.nE≤S+4 by omega))
  have raw := Nat.add_le_add price
    (Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left (by omega : G.nE+1≤S+1) 2))
  unfold RoundedPositiveCalls.visitBudget
  omega

private theorem aux_le (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (unit : ∀ i,c i≤1)
    {S : ℕ} (room : 1+G.nV+G.nE≤S) (fuel : ℕ) (U : Finset (Fin G.nE)) :
    (aux hn hm c fuel U).ops≤(aux hn hm c fuel U).value.2*RoundedPositiveCalls.visitBudget n m S := by
  induction fuel generalizing U with
  | zero => simp [aux]
  | succ fuel ih =>
    unfold aux
    split
    · simp
    · dsimp only
      split
      · simpa only [Nat.one_mul] using label_le hn hm c unit U room
      · dsimp only
        exact (Nat.add_le_add (label_le hn hm c unit U room) (ih _)).trans_eq (by ring)

theorem boundaryCost_at {S : ℕ} (T : View G c) (hn : 0<n) (hm : 0<m) (unit : ∀ e,c e≤1)
    (room : 1+G.nV+G.nE≤S) :
    (boundary T hn hm).ops≤15*(S+1)^2+(boundary T hn hm).value.2*RoundedPositiveCalls.visitBudget n m S := by
  let owners := SparseNewton.Prepared.ownerTable T.graph
  let U := (ordinaryList T.graph owners.value).toFinset.filter (fun e => 0<T.capacity e)
  let run := aux hn hm T.capacity U.card U
  obtain ⟨v,e⟩ := sizes T
  have E : T.graph.nE≤S := by omega
  have V : T.graph.nV≤S := by omega
  have terms := (SparseNewton.QueryBudget.terminal_count T.graph).trans V
  have tax : owners.ops≤S*S := (SparseNewton.Prepared.owner_table_ops _).trans (Nat.mul_le_mul V terms)
  have fees : run.ops≤run.value.2*RoundedPositiveCalls.visitBudget n m S :=
    aux_le hn hm T.capacity (fun j => unit (T.edge j)) (by omega) U.card U
  have shown := Nat.add_le_add tax (Nat.mul_le_mul_left 14 (Nat.pow_le_pow_left (Nat.add_le_add_right E 1) 2))
  change owners.ops+14*(T.graph.nE+1)^2+run.ops≤15*(S+1)^2+run.value.2*RoundedPositiveCalls.visitBudget n m S
  exact Nat.add_le_add (shown.trans (by nlinarith)) fees

end Multiflow.DoubleClique.Island.RoundedLiveCore

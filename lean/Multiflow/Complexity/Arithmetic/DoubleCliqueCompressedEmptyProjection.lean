import Multiflow.Complexity.Arithmetic.DoubleCliqueCompressedEmptyRates

/-! The active-arity projection may read the terminal names of the whole
parent. Its two index tables and the output restoration together cost one
parent-scale allowance, independently of how many terminals this bin uses. -/
namespace Multiflow.DoubleClique.Island.CompressedEmpty
open BridgeTreeCredit BridgeMassOrder LiveCore NoSleeves
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE→ℕ}

theorem projection_rate (G : Network n m) (p C : ℕ) (room : 1+G.nV+G.nE≤C*(p+1)) :
    ActiveEmptySolve.overhead G≤1300*C^2*localPrice p := by
  let S := 1+G.nV+G.nE
  have terms : n+m≤G.nV := by simpa [Terminal] using Fintype.card_le_of_injective G.terminal G.terminal_injective
  have edges : G.nE+1≤S := by dsimp [S];omega
  have names : n+m≤S := by dsimp [S];omega
  have paid := ActiveEmptySolve.overhead_le G S edges names
  have size := Nat.mul_le_mul (edges.trans room) room
  have shape : (p+1)^2≤localPrice p := Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)
  calc ActiveEmptySolve.overhead G ≤ 1300*(G.nE+1)*S := paid
       _ = 1300*((G.nE+1)*S) := Nat.mul_assoc .. 
       _ ≤ 1300*(C*(p+1)*(C*(p+1))) := Nat.mul_le_mul_left _ size
       _ = 1300*C^2*(p+1)^2 := by ring
       _ ≤ _ := Nat.mul_le_mul_left _ shape

theorem active_work (hn : 3≤n) (hm : 3≤m) (price : ℕ) (data : FrozenInput G c price)
    (nd : NoDirect c) (connected : ActiveEmptySolve.Reach G c) (empty : data.cut=[])
    (p C K A : ℕ) (small : score G c≤p) (room : 1+G.nV+G.nE≤C*(p+1))
    (solver : ActiveEmptySolve.Solver (score G c) (K*score G c*localPrice (score G c)+A*localPrice (score G c))) :
    (ActiveEmptySolve.measured hn hm price data nd connected empty _ solver).val.ops≤
      K*score G c*localPrice (score G c)+(1300*C^2+A)*localPrice p := by
  have fee := (ActiveEmptySolve.measured hn hm price data nd connected empty _ solver).property
  have init := projection_rate G p C room
  have mono : localPrice (score G c)≤localPrice p := Nat.mul_le_mul
    (Nat.pow_le_pow_left (Nat.succ_le_succ small) 2)
    (Nat.add_le_add_right (Nat.sqrt_le_sqrt (Nat.succ_le_succ small)) 1)
  have lower := Nat.mul_le_mul_left A mono
  nlinarith only [fee,init,lower]

end Multiflow.DoubleClique.Island.CompressedEmpty

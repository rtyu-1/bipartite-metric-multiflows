import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueCompressedPiece
import Mathlib.Data.Nat.Log

/-! The size of each actual sparse recursive child in the original input
scale, with both logarithmic factors written explicitly. -/
namespace Multiflow.DoubleClique.GeneratorChannels

variable {n m : ℕ} {G : Network n m}

def inputSize (G : Network n m) := 2+G.nV+G.nE

theorem classCount_le_log :
    LaneClass.count n m ≤ 6 * ((inputSize G).log2+1) := by
  have terms : n+m ≤ G.nV := by
    simpa [Terminal] using Fintype.card_le_of_injective G.terminal G.terminal_injective
  have mono (x : ℕ) (h : x ≤ inputSize G) : x.log2 ≤ (inputSize G).log2 := by
    rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
    exact Nat.log_mono_right h
  have := mono n (by unfold inputSize; omega)
  have := mono m (by unfold inputSize; omega)
  unfold LaneClass.count OptimizedPricing.SparseNewton.k
  omega

def childDimension (G : Network n m) := 3332 * inputSize G * ((inputSize G).log2+1)^2

theorem piece_child_dimension {l : Fin G.nE → ℝ} (g : GeneratorCore.Piece G l) (adm : Admissible G l) :
    inputSize (FourGraph G g (unitRows g)) ≤ childDimension G := by
  let N := inputSize G
  let L := N.log2+1
  let k := LaneClass.count n m
  have one : 1 ≤ L := by dsimp [L]; omega
  have kbound : k ≤ 6*L := classCount_le_log
  have B : (20*k+8)*(4*k+2) ≤ 3328*L^2 := calc
    _ ≤ (128*L)*(26*L) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring
  have oneSq : 1 ≤ L^2 := one_le_pow₀ one
  have base : 2+3*G.nV ≤ 4*N := by dsimp [N,inputSize]; omega
  have be : G.nE ≤ N := by dsimp [N,inputSize]; omega
  have size := (piece_four_spec g adm).2
  change (FourGraph G g (unitRows g)).nV + (FourGraph G g (unitRows g)).nE ≤ 3*G.nV+(20*k+8)*((4*k+2)*G.nE) at size
  change 2+(FourGraph G g (unitRows g)).nV + (FourGraph G g (unitRows g)).nE ≤ 3332*N*L^2
  calc
    _ ≤ 2+3*G.nV + ((20*k+8)*(4*k+2))*G.nE := by rw [Nat.mul_assoc]; omega
    _ ≤ 4*N*L^2+(3328*L^2)*N := Nat.add_le_add (base.trans (Nat.le_mul_of_pos_right _ oneSq)) (Nat.mul_le_mul B be)
    _ = _ := by ring

end Multiflow.DoubleClique.GeneratorChannels

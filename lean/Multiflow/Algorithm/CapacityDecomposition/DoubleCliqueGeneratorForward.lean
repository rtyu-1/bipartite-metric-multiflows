import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueCompressedForward
import Multiflow.Existence.Reassembly.DoubleCliqueSharedSlotFlow

/-! The physical forward map from a generator's tails onto the compressed
unit graph, including packing of the shared slots. -/
namespace Multiflow.DoubleClique.GeneratorChannels
open GeneratorAssembly
variable {n m : ℕ} (G : Network n m) (D : ℕ) (ps : Counts G) (parity : Fin G.nE → Fin 2) (pos : 0<D)

def forwardCounts : Counts (compressed G D ps parity) :=
  forwardRows G D ps parity (slotFlow G D pos ps parity) (slot_total G D pos ps parity)

theorem forwardCounts_spec :
    let F := interpret D (forwardCounts G D ps parity pos)
    Feasible (compressed G D ps parity) (fun _ => 1) F ∧ OnGrid D F ∧
      value (interpret D (ReserveCore.tails D ps)) ≤ value F :=
  forwardRows_spec G D ps parity (slotFlow G D pos ps parity) (slot_total G D pos ps parity) pos
    (slot_capacity G D pos ps parity)

end Multiflow.DoubleClique.GeneratorChannels

import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeMassOrder
import Multiflow.Existence.Splitting.DoubleCliqueSleeveRigidity

/-! A bridge call can change the numbers of terminals. Keep the graph and its
capacities together as the driver recurses, with the score decrease and size
inequality supplied by the caller on each edge of the recursion. -/
namespace Multiflow.DoubleClique.GeneratorRootBits
open Island

structure RootCall where
  red : ℕ
  blue : ℕ
  largeRed : 3 ≤ red
  largeBlue : 3 ≤ blue
  graph : Network red blue
  capacity : Fin graph.nE → ℕ
  normal : UnitFour graph capacity

end Multiflow.DoubleClique.GeneratorRootBits

namespace Multiflow.DoubleClique.RecursiveInputRegisters
open GeneratorRootBits Island

inductive FrameHistory (x : RootCall) : RootCall → Prop where
  | root : FrameHistory x x
  | bridge {parent child : RootCall} (seen : FrameHistory x parent)
      (smaller : BridgeMassOrder.score child.graph child.capacity < BridgeMassOrder.score parent.graph parent.capacity)
      (width : 1+child.graph.nV+11*child.graph.nE ≤ 20*(BridgeMassOrder.score child.graph child.capacity+1)) :
      FrameHistory x child

end Multiflow.DoubleClique.RecursiveInputRegisters

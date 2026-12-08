import Multiflow.Complexity.Registers.DoubleCliqueRecursiveInputRegisters
import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedCanonicalLeaf

/-! When a connected component reaches the canonical case, the solver pools
its terminals twice. Each run prices a materialized copy of one color bank.
Identify both copies, including the capacity tables computed from the component,
before applying the recursive price bounds. -/
namespace Karzanov.DoubleClique.RecursiveInputRegisters

open Island GeneratorRootBits
open private redTag blueTag from Multiflow.Results.Unweighted.DoubleCliqueColorPartition
open private fit from Multiflow.Algorithm.TerminalCuts.DoubleCliqueCanonicalGridLeaf

variable {x : RootCall} {J : Network x.red x.blue} {z : Fin J.nE → ℕ} {base : ℕ}

/-- Subqueries of an indexed canonical bank inherit the frame of the
connected component from which its two capacity budgets were read. -/
def CanonicalQueries (x : RootCall) {r : ℕ} (Q : Network 2 r) : Prop :=
  ∀ (eu : InnerEuler Q (fun _ => 1)) {H d}, SquareProbe Q (fun _ => 1) eu H d → RootProbe x H d

theorem canonical_bank_queries (data : LiveCore.FrozenInput J z base)
    (cheaper : BridgeMassOrder.score J z ≤ BridgeMassOrder.score x.graph x.capacity) :
    let T := (ActiveTerminals.prepare J 3 3).value
    let d := (CanonicalCuts.ColorTable.prepare T.graph).value.capacity
    let red := UnitCopyRead.graph (Pooling.network T.graph redTag) (d false)
    let blue := UnitCopyRead.graph (Pooling.network T.graph blueTag) (d true)
    CanonicalQueries x (RoundedCanonicalLeaf.indexedInput red) ∧
      CanonicalQueries x (RoundedCanonicalLeaf.indexedInput blue) := by
  let T := (ActiveTerminals.prepare J 3 3).value
  let d := (CanonicalCuts.ColorTable.prepare T.graph).value.capacity
  have shared (e) : d false e+d true e≤2*z e := by
    unfold d
    rw [(CanonicalCuts.ColorTable.prepare T.graph).value.same]
    exact fit (G:=T.graph) z data.one e
  have size := T.arities.2.2
  have lo := ActiveTerminals.part_bounds J 3 3
  have loR := x.largeRed
  have loB := x.largeBlue
  rw [Nat.min_eq_left loR,Nat.min_eq_left loB] at lo
  change 3≤T.red ∧ 3≤T.blue at lo
  dsimp only
  rw [RoundedCanonicalLeaf.indexedInput_eq,RoundedCanonicalLeaf.indexedInput_eq]
  constructor
  · intro eu H cap seen
    have labels : 2+T.red≤(shoreGraph J).nV+4 := by change 2+T.red≤T.size+4; omega
    exact .square data cheaper (SquareInput.canonical (data:=data) d shared false redTag labels) (by omega : 0<T.red)
      (fun _ => le_rfl) eu seen
  · intro eu H cap seen
    have labels : 2+T.blue≤(shoreGraph J).nV+4 := by change 2+T.blue≤T.size+4; omega
    exact .square data cheaper (SquareInput.canonical (data:=data) d shared true blueTag labels) (by omega : 0<T.blue)
      (fun _ => le_rfl) eu seen

end Karzanov.DoubleClique.RecursiveInputRegisters

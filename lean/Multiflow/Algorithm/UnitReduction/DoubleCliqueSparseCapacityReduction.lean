import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueGeneratorConeSolve
import Multiflow.Algorithm.CapacityDecomposition.DoubleCliqueCompressedPiece
import Multiflow.Algorithm.UnitReduction.DoubleCliqueCapacityReduction

/-! Apply the sparse four-valent generator reduction to the actual frame
computed from a checked primal/dual input. All path outputs use the original
physical edge IDs, including on the doubled-capacity branch. -/
namespace Multiflow.DoubleClique.SparseCapacityReduction

open GeneratorAssembly GeneratorCore CapacityRays CapacityReduction GeneratorChannels
open private frame price_eq from Multiflow.Algorithm.UnitReduction.DoubleCliqueCapacityReduction

variable {n m k : ℕ} {G : Network n m}

private theorem admissible {c : Fin G.nE → ℕ} (a : Fractional G) (ok : a.check c = true) :
    Admissible G a.price := by
  obtain ⟨_,_,_,_,adm,_⟩ := OutputCheck.check_primal_dual G c _ _ _ _ ok
  simpa only [price_eq] using adm

/-- Parsing, frame setup and the list of positive generators share one descent. -/
structure PreparedCone (G : Network n m) (c : Fin G.nE → ℕ) (l : Fin G.nE → ℝ) where
  setup : FrameReport (Start G c l G.nE)
  generators : ConeRun setup.value

def PreparedCone.ops {c : Fin G.nE → ℕ} {l : Fin G.nE → ℝ} (P : PreparedCone G c l) :=
  P.setup.ops + P.generators.descentOps + P.generators.readOps

def prepareCone (c : Fin G.nE → ℕ) (even : InnerEuler G c) (a : Fractional G) (checked : a.check c = true) :
    PreparedCone G c a.price :=
  let setup := frameReport c even a checked
  ⟨setup,coneRun setup.value⟩

/-- Keep the start frame and its generators as projections of the same argument.
The start indexes the dependent generator list in the assembly call. -/
@[noinline] private def assemblePrepared {c : Fin G.nE → ℕ} {l : Fin G.nE → ℝ}
    (P : PreparedCone G c l) (method : FrameSolver.PieceMethod G l k) (adm : Admissible G l) (hk : 0<k) :
    {rows : Counts G // Optimal G c (interpret k rows) ∧ OnGrid k (interpret k rows)} :=
  let raw := ConeRun.solve (S := P.setup.value) P.generators method
  ⟨RawPaths.positiveCounts raw, RawPaths.positiveCounts_optimal
    (P.generators.solve_correct method adm hk).1, grid_interpret _ hk _⟩

/-- Frame columns retain their generator support all the way to the recursive
unit-four call, giving each child the bound of `piece_four_spec`. -/
def solveEuler (c : Fin G.nE → ℕ) (euler : InnerEuler G c) (hk : 0<k)
    (a : Fractional G) (ok : a.check c = true) (solve : BoundedReduction.UnitSolver n m k) :
    {rows : Counts G // Optimal G c (interpret k rows) ∧ OnGrid k (interpret k rows)} :=
  let prepared := prepareCone c euler a ok
  let method : FrameSolver.PieceMethod G a.price k := fun g => solvePiece g (admissible a ok) k hk solve
  assemblePrepared prepared method (admissible a ok) hk

/-- General integral capacities require only the initial fractional answer at
twice the capacities. Numerators are returned on the original graph. -/
def solveGeneral (c : Fin G.nE → ℕ) (hk : 0<k) (a : Fractional G)
    (ok : a.check (doubleCapacity (G:=G) c) = true) (solve : BoundedReduction.UnitSolver n m k) :
    {rows : Counts G // Optimal G c (interpret (2*k) rows) ∧ OnGrid (2*k) (interpret (2*k) rows)} :=
  let answer := solveEuler (doubleCapacity (G:=G) c) (innerEuler_doubleCapacity c) hk a ok solve
  ⟨answer.val, from_doubled k hk c answer.val answer.property.1⟩

/-- Every live column of the frame built by this reduction has the same
capacity-independent bound on its actual four-valent child. -/
theorem frame_children (c : Fin G.nE → ℕ) (euler : InnerEuler G c) (a : Fractional G)
    (ok : a.check c = true) :
    let S := frame c euler a ok
    ∀ (i : Fin G.nE) (live : 0 < S.run.b i),
      let g := FrameSolver.piece S i live
      let H := FourGraph G g (unitRows g)
      Island.UnitFour H (FourCap G g (unitRows g)) ∧
        H.nV+H.nE ≤ 3*G.nV+(20*LaneClass.count n m+8)*((4*LaneClass.count n m+2)*G.nE) := by
  intro S i live
  exact piece_four_spec (FrameSolver.piece S i live) (admissible a ok)

theorem general_roundtrip (c : Fin G.nE → ℕ) (hk : 0<k) (a : Fractional G)
    (ok : a.check (doubleCapacity (G:=G) c) = true) (solve : BoundedReduction.UnitSolver n m k) :
    let rows := (solveGeneral c hk a ok solve).val
    RawPaths.parse G (rows.map RawPaths.render) = some rows := RawPaths.parse_positiveCounts _

end Multiflow.DoubleClique.SparseCapacityReduction

import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeClassifiedLeaf
import Multiflow.Algorithm.TerminalCuts.DoubleCliqueMidpointLeafWork
import Multiflow.Algorithm.UnitReduction.DoubleCliqueUnitCleanup

/-! The midpoint solve visits every emitted row before filtering.
Filtering therefore costs at most one additional pass over the rows. -/
namespace Multiflow.DoubleClique.Island.CompressedEmpty
open AlgorithmArithmeticSparse ForkGridPhase LiveCore UnitCleanup GeneratorAssembly NoSleeves CutParity OptimizedPricing
open private finish square_price atTable from Multiflow.Algorithm.TerminalCuts.DoubleCliqueMidpointLeafWork
open private snapshot snapshot_eq from Multiflow.Optimization.Pricing.DoubleCliqueIndexedSquare
open private squareTag from Multiflow.Algorithm.TerminalCuts.DoubleCliqueMidpointSquare
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE→ℕ}

def positiveRows (r : Work (Answer G c 2)) : Work (Rows G c 2) :=
  ⟨⟨RawPaths.positiveCounts r.value.val,RawPaths.positiveCounts_optimal r.value.property,
    fun _ h => of_decide_eq_true (List.mem_filter.mp h).2⟩,r.ops+r.value.val.length⟩

private theorem read_length {a b : ℕ} (G : Network n m) (tag : Terminal n m→Terminal a b) (k : ℕ)
    (rs : Counts (Pooling.network G tag)) :
    (Pooling.readCountsWithWork G tag k rs).value.length≤(Pooling.readCountsWithWork G tag k rs).ops := by
  induction rs with
  | nil => rfl
  | cons x xs ih =>
    change _+1≤(Pooling.readRouteWithWork G tag x.1).ops+2+(Pooling.readCountsWithWork G tag k xs).ops
    omega

theorem midpoint_rows (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (u : ∀e,c e≤1)
    (eu : InnerEuler G c) (base : ℕ) (cost : ∀F,Optimal G c F → (base:ℝ)=2*value F)
    (nd : NoSleeves.NoDirect c) (p : MidpointLeafWork.Selection G c ⟨0,hn⟩ ⟨0,hm⟩ base) (hit : p.hit=true) :
    let r := MidpointLeafWork.solveHit hn hm c u eu base cost nd p hit
    r.value.val.length≤r.ops := by
  let tag := squareTag p.red p.blue
  let P := Pooling.network G tag
  let even := Pooling.innerEuler G tag c eu
  let price := square_price hn hm c base cost nd p hit
  let a := atTable (snapshot P) P (snapshot_eq P) c u even base price
  let w := Pooling.readCountsWithWork G tag 2 a.value.val
  have h : w.value.length≤w.ops := read_length .. 
  change w.value.length≤a.ops+w.ops+16*(G.nV+G.nE+5)^2
  omega

end Multiflow.DoubleClique.Island.CompressedEmpty

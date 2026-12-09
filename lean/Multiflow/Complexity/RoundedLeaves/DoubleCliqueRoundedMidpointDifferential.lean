import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedSquareVisits

namespace Multiflow.DoubleClique.Island.RoundedMidpointLeaf
open AlgorithmArithmeticSparse OptimizedPricing GeneratorAssembly ForkGridPhase NoSleeves
open private atTable finish scalar from Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedMidpointLeaf
open private square_price from Multiflow.Algorithm.TerminalCuts.DoubleCliqueMidpointLeafWork
open private squareTag from Multiflow.Algorithm.TerminalCuts.DoubleCliqueMidpointSquare
open private snapshot snapshot_eq from Multiflow.Optimization.Pricing.DoubleCliqueIndexedSquare
variable {n m : ℕ} {G : Network n m}

private theorem table_fee (P Q : Network 2 2) (eq : P=Q) (d : Fin Q.nE→ℕ) (u : ∀e,d e≤1)
    (eu : InnerEuler Q d) (base : ℕ) (same : scalar Q d=base) (fee : SquareFee 2) :
    (atTable P Q eq d u eu base same fee).value=(atTable P Q eq d u eu base same).value ∧
    (atTable P Q eq d u eu base same fee).ops=(atTable P Q eq d u eu base same).ops+
      ((Visits.square Q d eu base).map (fun q => fee q.1 q.2)).sum := by
  subst P
  exact Visits.square_differential Q d u eu base same fee

/-- At a hit, the midpoint uses its chosen root indices, materializes the
pooled square, and restores precisely the same rows for every fee. -/
theorem hit_fee (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (u : ∀e,c e≤1)
    (eu : InnerEuler G c) (base : ℕ) (cost : ∀F,Optimal G c F → (base:ℝ)=2*value F) (nd : NoDirect c)
    (p : MidpointLeafWork.Selection G c ⟨0,hn⟩ ⟨0,hm⟩ base) (ok : p.hit=true) (fee : SquareFee 2) :
    let tag := squareTag p.red p.blue
    let Q := Pooling.network G tag
    let real := solveHit hn hm c u eu base cost nd p ok
    let marked := solveHit hn hm c u eu base cost nd p ok fee
    marked.value=real.value ∧ marked.ops=real.ops+
      ((Visits.square Q c (Pooling.innerEuler G tag c eu) base).map (fun q => fee q.1 q.2)).sum := by
  let tag := squareTag p.red p.blue
  let Q := Pooling.network G tag
  let half := Pooling.innerEuler G tag c eu
  have packed := table_fee (snapshot Q) Q (snapshot_eq Q) c u half base (square_price hn hm c base cost nd p ok) fee
  refine ⟨Subtype.ext (congrArg (fun ans : Answer Q c 1 => (Pooling.readCountsWithWork G tag 2 ans.val).value) packed.1),?_⟩
  dsimp only [solveHit,finish]
  rw [packed.1,packed.2]
  ac_rfl

end Multiflow.DoubleClique.Island.RoundedMidpointLeaf

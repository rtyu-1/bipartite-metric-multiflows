import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeClassifiedLeaf
import Multiflow.Algorithm.TerminalCuts.DoubleCliqueMidpointLeafWork
import Multiflow.Algorithm.UnitReduction.DoubleCliqueUnitCleanup

/-! The midpoint and canonical leaves return their actual positive path
rows. Filtering is charged once per emitted row; both underlying reads
already visit every emitted row. -/
namespace Karzanov.DoubleClique.Island.CompressedEmpty
open AlgorithmArithmeticSparse ForkGridPhase LiveCore UnitCleanup GeneratorAssembly NoSleeves CutParity OptimizedPricing
open private finish square_price atTable from Multiflow.Algorithm.TerminalCuts.DoubleCliqueMidpointLeafWork
open private snapshot snapshot_eq from Multiflow.Optimization.Pricing.DoubleCliqueIndexedSquare
open private squareTag from Multiflow.Algorithm.TerminalCuts.DoubleCliqueMidpointSquare
open private upper fit from Multiflow.Algorithm.TerminalCuts.DoubleCliqueCanonicalGridLeaf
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

private theorem candidate_rows (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (d : Bool→Fin G.nE→ℕ)
    (f : ∀e,d false e+d true e≤2*c e) (eu : ∀b,InnerEuler G (d b)) :
    let r := CanonicalBankSolve.candidate hn hm c d f eu
    r.value.rows.length≤r.ops := by
  unfold CanonicalBankSolve.candidate
  dsimp only
  omega

private theorem accepted_rows (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (u : ∀e,c e=1)
    (base : ℕ) (cost : ∀F,Optimal G c F → (base:ℝ)=2*value F)
    (input : CanonicalCuts.ColorTable.Prepared G) (setup : ℕ)
    (ok : (CanonicalGridLeaf.evaluate hn hm c u base cost input setup).value.isSome) :
    ((CanonicalGridLeaf.evaluate hn hm c u base cost input setup).value.get ok).val.length≤
      (CanonicalGridLeaf.evaluate hn hm c u base cost input setup).ops := by
  by_cases parity : input.parity=true
  · have f (e) : input.capacity false e+input.capacity true e≤2*c e := by rw [input.same];exact fit c u e
    have eu := (CanonicalCuts.ColorTable.evenTest_iff input.capacity).mp (input.tested ▸ parity)
    let r := CanonicalBankSolve.candidate hn hm c input.capacity f eu
    have len : r.value.rows.length≤r.ops := candidate_rows ..
    simp only [CanonicalGridLeaf.evaluate,dif_pos parity] at ok ⊢
    change (r.value.accept base (upper hn hm c base cost)).isSome at ok
    by_cases hit : r.value.reward=base
    · change ((r.value.accept base (upper hn hm c base cost)).get _).val.length≤setup+r.ops+2
      simp only [CanonicalBankSolve.Candidate.accept,dif_pos hit,Option.get_some]
      omega
    · simp [CanonicalBankSolve.Candidate.accept,hit] at ok
  · simp [CanonicalGridLeaf.evaluate,parity] at ok

theorem canonical_rows (hn : 2≤n) (hm : 2≤m) (classify : AlgorithmCorrect.Classified n m)
    (price : ℕ) (data : FrozenInput G c price) (nd : NoSleeves.NoDirect c)
    (reach : ∀u v,CutParity.Ordinary G u → CutParity.Ordinary G v → Relation.ReflTransGen (OrdinaryLink G c) u v)
    (empty : data.cut=[]) (mid : MidpointQuery.accepts G c ⟨0,by omega⟩ ⟨0,by omega⟩ price=false)
    (miss : BridgeSearch.scan G=none) :
    let r := BridgeArchiveLeaf.closedCanonical hn hm classify price data nd reach empty mid miss
    r.value.val.length≤r.ops := by
  apply accepted_rows

end Karzanov.DoubleClique.Island.CompressedEmpty

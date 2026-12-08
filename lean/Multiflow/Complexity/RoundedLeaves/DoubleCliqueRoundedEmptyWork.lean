import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedTreeWork
import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedLeafRates
import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedTerminalWork

/-! Pay an empty-cut component at its own score after the active-terminal
projection. Its terminal cases use the two rounded measured readers. -/
namespace Karzanov.DoubleClique.Island.RoundedMixed
open AlgorithmArithmeticSparse BridgeTreeCredit BridgeMassOrder LiveCore PersistentForkLoop
open CompressedEmpty (leafScope)
open private CompressedEmpty.widths from Multiflow.Complexity.Arithmetic.DoubleCliqueCompressedEmptyRates
open private emptyRows from Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedMixedDriver
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE→ℕ}

/-- The bound owed precisely at the bridge hit of an empty-cut reader. -/
abbrev CutPrice (B K A : ℕ) : Prop := ∀ {n m} {G : Network n m} (hn : 3≤n) (hm : 3≤m)
    (grid : EulerBound n m 2) (c : Fin G.nE→ℕ) (normal : UnitFour G c)
    (nd : NoSleeves.NoDirect c) (single : minimizers G c={SaturatedCenter.pin G})
    (one : ∀j,c j=1) (conn : NoSleeves.Connected c) (cut : BridgeBatchSearch.Cut G)
    (closed : Cached (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) G c [])
    (next : ∀ s,s<score G c → ∀q,RoundedBridge.Solver s q),
    (∀s (smaller : s<score G c) q,SolverPaid K A s q (@next s smaller q)) →
    score G c+1≤B → 1+G.nV+G.nE≤20*(score G c+1) →
    (RoundedBridge.cutRowsWithCalls hn hm grid c normal nd single one conn cut closed next).actual.ops ≤
      K*score G c*localPrice (score G c)

private theorem localRows_work (centers : MixedSharp.Classification) (hn : 3≤n) (hm : 3≤m)
    (price : ℕ) (data : FrozenInput G c price) (nd : NoSleeves.NoDirect c)
    (reach : ActiveEmptySolve.Reach G c) (empty : data.cut=[])
    (next : ∀s,s<score G c → ∀q,RoundedBridge.Solver s q)
    {B K A : ℕ} (nextPay : ∀s (smaller : s<score G c) q,SolverPaid K A s q (@next s smaller q))
    (bridge : CutPrice B K A) (width : 1+G.nV+11*G.nE≤20*(score G c+1))
    (fits : score G c+1≤B) (reserve : RoundedLeafWork.leafCoefficient*(1+Nat.clog 2 B)^6≤K) :
    (localRowsWithCalls (@centers) hn hm price data nd reach empty next).actual.ops≤
      K*score G c*localPrice (score G c)+(RoundedLeafWork.leafCoefficient*(1+Nat.clog 2 B)^6)*localPrice (score G c) := by
  let b := score G c
  let s := leafScope b
  let fee := RoundedLeafWork.leafCoefficient*(1+Nat.clog 2 B)^6
  let select := MidpointLeafWork.probe G c ⟨0,by omega⟩ ⟨0,by omega⟩ price
  let scan := BridgeBatchSearch.run G
  have probes : select.ops+scan.ops≤RoundedLeafWork.rate s :=
    (CompressedEmpty.search_rate c _ _ price width).trans (RoundedLeafWork.search_price s)
  have terminal {ops : ℕ} (h : ops≤(1+640*s)*RoundedLeafWork.rate s) :
      ops≤K*b*localPrice b+fee*localPrice b := by
    have paid := RoundedLeafWork.total_leaf (b:=b) fits h
    have room := Nat.mul_le_mul_right (localPrice b) (Nat.mul_le_mul_right b reserve)
    change ops≤fee*(b+1)*localPrice b at paid
    change fee*b*localPrice b≤K*b*localPrice b at room
    nlinarith only [paid,room]
  have widths := CompressedEmpty.widths width
  unfold localRowsWithCalls
  dsimp only
  split
  · rename_i hit
    apply terminal
    have cap := RoundedMidpointLeaf.solveHit_work (by omega : 0<n) (by omega : 0<m) c data.normal.1
      (by intro v hv; rw [data.normal.2 v hv]; decide) price data.attained nd select.value hit
      (fun v hv => (data.normal.2 v hv).le) s widths.2.1
    change select.ops+_≤_
    nlinarith only [probes,cap,Nat.zero_le scan.ops,Nat.zero_le (s*RoundedLeafWork.rate s)]
  · rename_i nohit
    let mid := select.value.same.symm.trans (Bool.eq_false_iff.mpr nohit)
    split
    · rename_i cut found
      have conn := BridgeArchiveLeaf.connected_of_reach reach
      have grid : EulerBound n m 2 := eulerBound_iff_unitFour.mpr
        (AlgorithmCorrect.fromClassifiedCenter (by omega) (by omega) StrongBackendDispatch.solve
          StrongBackendDispatch.checked (centers hn hm))
      have unique := BridgeArchiveLeaf.unique (by omega) (by omega) price data nd conn empty mid
      have work := bridge hn hm grid c data.normal nd unique data.one conn cut
        (BridgeGateQueue.frozen_cached (by omega) (by omega) data) next nextPay fits (by omega)
      have smaller : RoundedLeafWork.queryCoefficient≤RoundedLeafWork.leafCoefficient := by
        unfold RoundedLeafWork.leafCoefficient; omega
      have feeBound := (RoundedLeafWork.query_rate fits).trans (Nat.mul_le_mul_right (localPrice b)
        (Nat.mul_le_mul_right _ smaller))
      exact (Nat.add_le_add (probes.trans feeBound) work).trans_eq (Nat.add_comm ..)
    · rename_i found
      apply terminal
      have cap := RoundedCanonicalLeaf.positive_work (by omega : 2≤n) (by omega : 2≤m) (centers hn hm)
        price data nd reach empty mid (scan.miss found) s widths.1
      change select.ops+scan.ops+_≤_
      nlinarith only [probes,cap]

/-- The projected component's recursive score is independent of the parent's
inactive names. Projection and route restoration use the parent size. -/
theorem empty_work (centers : MixedSharp.Classification) (hn : 3≤n) (hm : 3≤m)
    (price : ℕ) (data : FrozenInput G c price) (nd : NoSleeves.NoDirect c)
    (reach : ActiveEmptySolve.Reach G c) (empty : data.cut=[])
    (next : ∀s,s<score G c → ∀q,RoundedBridge.Solver s q)
    {b B K A : ℕ} (nextPay : ∀s (smaller : s<score G c) q,SolverPaid K A s q (@next s smaller q))
    (bridge : CutPrice B K A) (width : 1+G.nV+G.nE≤20*(b+1)) (rank : score G c≤b)
    (fits : b+1≤B) (reserve : RoundedLeafWork.leafCoefficient*(1+Nat.clog 2 B)^6≤K)
    (leaf : 1300*20^2+RoundedLeafWork.leafCoefficient*(1+Nat.clog 2 B)^6≤A) :
    (emptyRows (@centers) hn hm price data nd reach empty next).ops≤
      K*score G c*localPrice (score G c)+A*localPrice b := by
  let r := score G c
  let fee := RoundedLeafWork.leafCoefficient*(1+Nat.clog 2 B)^6
  let certified : ActiveEmptySolve.Solver r (K*r*localPrice r+fee*localPrice r) := by
    intro a d ha hd J z base mark direct connected blank same room
    let resume := fun s (smaller : s<score J z) q => @next s (smaller.trans_eq same) q
    let out := (localRowsWithCalls (@centers) ha hd base mark direct connected blank resume).actual
    refine ⟨out,?_⟩
    have pay := localRows_work (@centers) ha hd base mark direct connected blank resume
      (fun s smaller q => nextPay s (smaller.trans_eq same) q) bridge (same.symm ▸ room) (by omega) reserve
    change out.ops≤_ at pay
    simpa only [same] using pay
  have h := CompressedEmpty.active_work hn hm price data nd reach empty b 20 K fee rank width (@certified)
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right (localPrice b) leaf) _)

end Karzanov.DoubleClique.Island.RoundedMixed

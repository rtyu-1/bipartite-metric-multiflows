import Multiflow.Algorithm.Recursion.DoubleCliqueGateBridgeDebit
import Multiflow.Algorithm.Recursion.DoubleCliqueMixedExecutionRate
import Multiflow.Complexity.Recursion.DoubleCliqueMixedScoreRead
import Multiflow.Algorithm.Recursion.DoubleCliqueStrongBackendDispatch

/-! Execute the connected empty-cut branch using its observed physical
score. The scalar, compressed terminal leaves, and recursive cut reader
share that rank and one parent-scale charge. -/
namespace Multiflow.DoubleClique.Island.MixedEmptyConnected
open AlgorithmArithmeticSparse LiveCore BridgeTreeCredit BridgeMassOrder MixedTreeCredit MixedExecutionRate
variable {n m : ℕ} {J : Network n m} {z : Fin J.nE→ℕ}

abbrev Centers := ∀ {a b : ℕ},3≤a → 3≤b → AlgorithmCorrect.Classified a b
abbrev Next (root r : ℕ) := ∀s,s<r → ∀q,BridgeGateQueue.Solver s q (potential (K (root+1)) (Q (root+1)) s q)
private abbrev fee (root : ℕ) := CompressedEmpty.leafCoefficient*rootLog (root+1)
private abbrev allowance (root r : ℕ) := K (root+1)*r*localPrice r+fee root*localPrice r

private def solve (centers : Centers) (root r : ℕ) (fits : r≤root) (next : Next root r) :
    ActiveEmptySolve.Solver r (allowance root r) := by
  intro a b ha hb G c price data nd reach empty same width
  let feeBound := fun (_ : Unit) => fee root
  let coefficient := fun (_ : Unit) => K (root+1)
  have reserve : feeBound ()≤coefficient () := by
    have part := MixedExecutionRate.empty (root+1)
    have all := four (root+1)
    change CompressedEmpty.leafCoefficient*rootLog (root+1)≤K (root+1)
    omega
  apply CompressedEmpty.solveDeferred ha hb (centers ha hb) price data nd reach empty r (root+1) coefficient feeBound
    width (by omega) le_rfl reserve
  intro miss cut
  have conn := BridgeArchiveLeaf.connected_of_reach reach
  have unique := BridgeArchiveLeaf.unique (by omega) (by omega) price data nd conn empty miss
  have grid : EulerBound a b 2 := eulerBound_iff_unitFour.mpr
    (AlgorithmCorrect.fromClassifiedCenter (by omega) (by omega) StrongBackendDispatch.solve
      StrongBackendDispatch.checked (centers ha hb))
  have within : score G c≤root := same.trans_le fits
  have dims : 1+G.nV+G.nE≤20*(score G c+1) := by omega
  have knobs := MixedExecutionRate.bridge within (le_refl (root+1))
  let out := solveCutRowsDeferred ha hb grid c data.normal nd unique data.one conn cut
    (BridgeGateQueue.frozen_cached (by omega) (by omega) data) coefficient (fun _ => Q (root+1)) root within dims knobs.1 knobs.2
    (fun s lt => next s (lt.trans_eq same))
  exact ⟨out.val,by simpa only [same] using out.property⟩

private def located (centers : Centers) (hn : 3≤n) (hm : 3≤m) (root r : ℕ) (fits : r≤root)
    (eq : r=score J z) (price : ℕ) (data : FrozenInput J z price) (nd : NoSleeves.NoDirect z)
    (reach : ActiveEmptySolve.Reach J z) (empty : data.cut=[]) (next : Next root (score J z)) :=
  let localSolve : ActiveEmptySolve.Solver r (allowance root r) := solve centers root r fits (fun s lt => next s (lt.trans_eq eq))
  let project : ActiveEmptySolve.Solver (score J z) (allowance root r) :=
    Eq.rec (motive:=fun x _ => ActiveEmptySolve.Solver x (allowance root r)) (@localSolve) eq
  (ActiveEmptySolve.measuredDeferred hn hm price data nd reach empty (fun _ => allowance root r) project).val

/-- The executable score is computed once on original physical edge IDs. -/
def read (centers : Centers) (hn : 3≤n) (hm : 3≤m) (root b : ℕ) (top : b≤root)
    (price : ℕ) (data : FrozenInput J z price) (nd : NoSleeves.NoDirect z)
    (reach : ActiveEmptySolve.Reach J z) (empty : data.cut=[]) (rank : score J z≤b)
    (next : Next root (score J z)) : Work (UnitCleanup.Rows J z 2) :=
  let scan := MixedScoreRead.run J
  have eq := MixedScoreRead.correct J z data.one
  let out := located centers hn hm root scan.value (eq.trans_le (rank.trans top)) eq price data nd reach empty next
  ⟨out.value,scan.ops+out.ops⟩

theorem read_work (centers : Centers) (hn : 3≤n) (hm : 3≤m) (root b : ℕ) (top : b≤root)
    (price : ℕ) (data : FrozenInput J z price) (nd : NoSleeves.NoDirect z)
    (reach : ActiveEmptySolve.Reach J z) (empty : data.cut=[]) (rank : score J z≤b)
    (next : Next root (score J z)) {S : ℕ} (dim : 1+J.nV+J.nE≤S) (size : S≤20*(b+1)) :
    (read centers hn hm root b top price data nd reach empty rank next).ops≤
      K (root+1)*score J z*localPrice (score J z)+Q (root+1)*localPrice b := by
  have room : 1+J.nV+J.nE≤40*(b+1) := by omega
  have observed (r : ℕ) (fits : r≤root) (eq : r=score J z) :
      (located centers hn hm root r fits eq price data nd reach empty next).ops≤
        K (root+1)*score J z*localPrice (score J z)+(1300*40^2+fee root)*localPrice b := by
    subst r
    unfold located
    dsimp only
    apply CompressedEmpty.active_work hn hm price data nd reach empty b 40 (K (root+1)) (fee root) rank room
  have paid := observed _ ((MixedScoreRead.correct J z data.one).trans_le (rank.trans top))
    (MixedScoreRead.correct J z data.one)
  have square : (b+1)^2≤localPrice b := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have audit := MixedScoreRead.bound J (40*(b+1)) room
  have scan : (MixedScoreRead.run J).ops≤12*40^2*localPrice b :=
    audit.trans ((by ring : 12*(40*(b+1))^2=12*40^2*(b+1)^2).trans_le
      (Nat.mul_le_mul_left _ square))
  have both := Nat.mul_le_mul_right (localPrice b) (MixedExecutionRate.empty (root+1))
  change (MixedScoreRead.run J).ops+_≤_
  dsimp only [fee] at paid
  nlinarith only [scan,paid,both]

end Multiflow.DoubleClique.Island.MixedEmptyConnected

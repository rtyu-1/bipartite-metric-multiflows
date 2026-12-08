import Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedSquareEntryFees

/-! Differential for the two measured indexed canonical banks, including
their copy restoration, objective check and output assembly. -/
namespace Karzanov.DoubleClique.Island.RoundedCanonicalLeaf
open AlgorithmArithmeticSparse GeneratorAssembly OptimizedPricing ForkGridPhase
open CanonicalBankSolve (Bank Candidate)
open CanonicalCuts.ColorTable LiveCore CutParity NoSleeves RoundedMidpointLeaf
open private bank candidate from Multiflow.Complexity.RoundedLeaves.DoubleCliqueRoundedCanonicalLeaf
open private redTag blueTag red_metric blue_metric from Multiflow.Results.Unweighted.DoubleCliqueColorPartition
open private fit upper from Multiflow.Algorithm.TerminalCuts.DoubleCliqueCanonicalGridLeaf
variable {n m r : ℕ} {G : Network n m}

def bankCharge (hr : 0<r) (d : Fin G.nE→ℕ) (eu : InnerEuler G d) (tag : Terminal n m→Terminal 2 r)
    (fee : AnySquareFee) :=
  letI : NeZero r := ⟨hr.ne'⟩
  let Q := UnitCopyRead.graph (Pooling.network G tag) d
  let e := UnitCopyRead.innerEuler (Pooling.network G tag) d (Pooling.innerEuler G tag d eu)
  ((Visits.bankReads Q e).map (fun q : SelectorPriceVisits.Query 2 r => fee q.1 q.2)).sum

private theorem bank_ext {d : Fin G.nE→ℕ} {tag : Terminal n m→Terminal 2 r} {a b : Bank G d tag}
    (rows : a.rows=b.rows) : a=b := by
  cases a; cases b; congr

private theorem bank_fee (hr : 0<r) (d : Fin G.nE→ℕ) (eu : InnerEuler G d) (tag : Terminal n m→Terminal 2 r)
    (metric : ∀s t,tag s≠tag t → dist (tag s) (tag t)=dist s t) (fee : AnySquareFee) :
    (bank hr d eu tag metric (@fee)).value=(bank hr d eu tag metric).value ∧
    (bank hr d eu tag metric (@fee)).ops=(bank hr d eu tag metric).ops+bankCharge hr d eu tag (@fee) := by
  letI : NeZero r := ⟨hr.ne'⟩
  let P := Pooling.network G tag
  let Q := UnitCopyRead.graph P d
  let e := UnitCopyRead.innerEuler P d (Pooling.innerEuler G tag d eu)
  have child := Visits.indexed_fee Q e fee
  have paths := congrArg (fun z : Answer Q (fun _ => 1) 1 =>
    (Pooling.readCountsWithWork G tag 1 (UnitCopyRead.mergeCopies P d z.val)).value) child.1
  refine ⟨bank_ext paths,?_⟩
  dsimp only [bank,bankCharge]
  rw [child.1,child.2]
  ac_rfl

private theorem candidate_ext {c : Fin G.nE→ℕ} {d : Bool → Fin G.nE→ℕ} {a b : Candidate G c d}
    (rows : a.rows=b.rows) : a=b := by
  have reward : a.reward=b.reward := a.score.trans ((congrArg RawPaths.rewardUnits rows).trans b.score.symm)
  cases a; cases b; congr

private theorem candidate_fee (hn : 0<n) (hm : 0<m) (c : Fin G.nE→ℕ) (d : Bool→Fin G.nE→ℕ)
    (fit : ∀e,d false e+d true e≤2*c e) (eu : ∀b,InnerEuler G (d b)) (fee : AnySquareFee) :
    (candidate hn hm c d fit eu (@fee)).value=(candidate hn hm c d fit eu).value ∧
    (candidate hn hm c d fit eu (@fee)).ops=(candidate hn hm c d fit eu).ops+
      (bankCharge hn (d false) (eu false) redTag (@fee)+bankCharge hm (d true) (eu true) blueTag (@fee)) := by
  have L := bank_fee hn (d false) (eu false) redTag red_metric (@fee)
  have R := bank_fee hm (d true) (eu true) blueTag blue_metric (@fee)
  refine ⟨candidate_ext (congrArg₂ List.append (congrArg Bank.rows L.1) (congrArg Bank.rows R.1)),?_⟩
  dsimp only [candidate]
  rw [L.1,R.1,L.2,R.2]
  ac_rfl

set_option maxHeartbeats 1200000 in
theorem closed_fee {c : Fin G.nE → ℕ} (hn : 2≤n) (hm : 2≤m) (classify : AlgorithmCorrect.Classified n m)
    (base : ℕ) (data : FrozenInput G c base) (nd : NoDirect c) (reach : ActiveEmptySolve.Reach G c)
    (empty : data.cut=[]) (mid : MidpointQuery.accepts G c ⟨0,by omega⟩ ⟨0,by omega⟩ base=false)
    (miss : BridgeSearch.scan G=none) (fee : AnySquareFee) :
    let d := (CanonicalCuts.ColorTable.prepare G).value.capacity
    let raw := closedCanonical hn hm classify base data nd reach empty mid miss
    let marked := closedCanonical hn hm classify base data nd reach empty mid miss (@fee)
    ∃ even : ∀s,InnerEuler G (d s), marked.value=raw.value ∧ marked.ops=raw.ops+
      (bankCharge (by omega) (d false) (even false) redTag (@fee)+
       bankCharge (by omega) (d true) (even true) blueTag (@fee)) := by
  let tables := (CanonicalCuts.ColorTable.prepare G).value
  let d := tables.capacity
  have layout := BridgeArchiveLeaf.layout_of_miss hn hm classify base data nd reach data.loopless
    (data.closed (by omega) (by omega)) empty mid miss
  have parity : tables.parity=true := tables.tested.trans (tables.same.symm ▸ evenTest_layout layout)
  have even := (evenTest_iff tables.capacity).mp (tables.tested ▸ parity)
  have shared (e) : d false e+d true e≤2*c e := by dsimp only [d]; rw [tables.same]; exact fit c data.one e
  have h := candidate_fee (by omega) (by omega) c d shared even (@fee)
  refine ⟨even,?_,?_⟩
  · apply Option.some.inj
    change some (((candidate _ _ c d shared even (@fee)).value.accept base _).get _) =
      some (((candidate _ _ c d shared even).value.accept base _).get _)
    rw [Option.some_get,Option.some_get,h.1]
  · dsimp only [closedCanonical]
    rw [h.2]
    ac_rfl

end Karzanov.DoubleClique.Island.RoundedCanonicalLeaf

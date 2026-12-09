import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedFrameFeeParts
import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedWarmFrameFees
import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedObservedFinish

/-! The scalar observer runs inside each real warm, boundary, open-bin and
physical leaf call. Smaller bridge frames receive the same observer through
the recursive continuation. -/
namespace Multiflow.DoubleClique.Island.RoundedMixed.FrameVisits

open AlgorithmArithmeticSparse OptimizedPricing GeneratorRootBits BridgeMassOrder ScopedFrozenBins
open ScopedFrozenBins.Rounded PersistentForkLoop FrozenEdgeArchive
open private continuation from Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedFrameVisits
variable {root : RootCall} {N f : ℕ}

noncomputable def pricedFrame (centers : MixedSharp.Classification) (fee : PriceFee) : FrameBody root N :=
  fun p next =>
    let hn := p.frame.largeRed
    let hm := p.frame.largeBlue
    let G := p.frame.graph
    let c := p.frame.capacity
    let out := RoundedRankedWarm.pricedSurveyed (by omega) (by omega) (1+G.nV+11*G.nE) G c p.seed.vs
      (Archive.empty G c) p.frame.normal p.seed.base p.seed.cost p.seed.cache
      (ForkTagPotential.unit_bound G c p.frame.normal.1)
      (finishObserved (centers:=@centers) p (@next) (@fee)) (fun H d => fee H d)
    ⟨out.1,out.2.ops⟩

set_option maxRecDepth 8192 in
theorem pricedFrame_exact (centers : MixedSharp.Classification) (fee : PriceFee) :
    FrameDifferential (root:=root) (N:=N) (@centers) (@fee) (@pricedFrame root N (@centers) (@fee)) := by
  intro f p
  let hn := p.frame.largeRed
  let hm := p.frame.largeBlue
  let G := p.frame.graph
  let c := p.frame.capacity
  let S := 1+G.nV+11*G.nE
  have room : ForkTagPotential.size G c≤S := ForkTagPotential.unit_bound G c p.frame.normal.1
  let leaves := frameLeaves (@centers) hn hm G c p.frame.normal p.short p.room p.history (@continuation root N f (@centers))
  let finish := finishObserved (centers:=@centers) p (@continuation root N f (@centers)) (@fee)
  let charged := RoundedRankedWarm.surveyedWith (by omega) (by omega) S G c p.seed.vs (Archive.empty G c)
    p.frame.normal p.seed.base p.seed.cost p.seed.cache room finish
  let real := survey (@centers) p
  let out := RoundedRankedWarm.pricedSurveyed (by omega) (by omega) S G c p.seed.vs (Archive.empty G c)
    p.frame.normal p.seed.base p.seed.cost p.seed.cache room finish (fun H d => fee H d)
  have scans := RoundedRankedWarm.pricedSurveyed_fee (by omega) (by omega) S G c p.seed.vs (Archive.empty G c)
    p.frame.normal p.seed.base p.seed.cost p.seed.cache room finish (fun H d => fee H d)
  have bins := RoundedRankedWarm.surveyed_transport (by omega) (by omega) S G c p.seed.vs (Archive.empty G c)
    p.frame.normal p.seed.base p.seed.cost p.seed.cache room leaves finish _
    (finishObserved_transport (centers:=@centers) p (@fee))
  let warmSum (tape : Erased (List (RoundedWarmBatchGrid.Site p.frame.red p.frame.blue S))) :=
    ((tape.out.flatMap RoundedRankedWarm.queries).map (fun q => fee q.1 q.2)).sum
  let boundSum (site : Erased (RoundedRankedWarm.FrozenSite p.frame.red p.frame.blue S G c)) :=
    ((RoundedLiveCore.endSets (by omega) (by omega) site.out.graph site.out.cap).map
      (fun U => fee site.out.graph (BatchPriceQuery.probe site.out.cap U))).sum
  have runCost : out.2.ops=charged.2.ops+warmSum charged.2.sites+boundSum charged.2.endpoint := scans.2.2.2
  have keepSites : warmSum charged.2.sites=warmSum real.2.sites := congrArg warmSum bins.2.1
  have keepEnd : boundSum charged.2.endpoint=boundSum real.2.endpoint := congrArg boundSum bins.2.2.1
  let e := endpoint (@centers) p
  have finishCost : charged.2.ops=real.2.ops+sharedCharge 2 e.graph e.cap (fun H d => fee H d)+
        componentFeeSum (@centers) p (@fee) := by
    have first := bins.2.2.2
    have second := finishFee_endpoint (centers:=@centers) p (@fee)
    exact first.trans ((congrArg (real.2.ops+·) second).trans (Nat.add_assoc ..).symm)
  have sum := listedFee_parts (@centers) p (@fee)
  change listedFee (@centers) p (@fee)=warmSum real.2.sites+boundSum real.2.endpoint+
    sharedCharge 2 e.graph e.cap (fun H d => fee H d)+componentFeeSum (@centers) p (@fee) at sum
  change out.1=(actual (@centers) p).value ∧ out.2.ops=(actual (@centers) p).ops+listedFee (@centers) p (@fee)
  rw [actual_survey]
  refine ⟨scans.1.trans bins.1,?_⟩
  change out.2.ops=real.2.ops+_
  rw [runCost,finishCost,keepSites,keepEnd,sum]
  omega

/-- In the measured public root no scalar call violates the common bit
bound of its original input, at any recursive depth. -/
theorem whole_price :
    ∃ C k : ℕ, ∀ {a b : ℕ} (ha : 0<a) (hb : 0<b) (G : Network a b) (c : Fin G.nE→ℕ) (r : RootCall),
      (r∈generalCalls ha hb G c ∨ ∃ h : InnerEuler G c,
        r∈finishCalls ha hb G c h (RoundedOriginalSolver.certificate ha hb c)) →
      ∀ centers : MixedSharp.Classification,
      let W := C*(InputPolynomial.input G c)^k
      solveFrames r (@badFee W) (@pricedFrame r (GeneratorChannels.inputSize r.graph) (@centers) (@badFee W))=
        solve (@centers) r.largeRed r.largeBlue r.graph r.capacity r.normal := by
  obtain ⟨C,k,all⟩ := original_scope
  refine ⟨C,k,?_⟩
  intro a b ha hb G c r used centers
  exact solve_bad_zero (@centers) r (all ha hb G c r used) _ (pricedFrame_exact (@centers) _)

end Multiflow.DoubleClique.Island.RoundedMixed.FrameVisits

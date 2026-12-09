import Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedRecursiveFee

/-! Decompose the independently listed prices of a recursive frame without
discarding duplicate queries or duplicate connected components. -/
namespace Multiflow.DoubleClique.Island.RoundedMixed.FrameVisits

open OptimizedPricing GeneratorRootBits ScopedFrozenBins ScopedFrozenBins.Rounded
open private warm boundary binLabel from Multiflow.Complexity.RoundedPricing.DoubleCliqueRoundedRecursiveVisits
variable {root : RootCall} {N f : ℕ}

private theorem flat_cost {α β : Type} (xs : List α) (ys : α→List β) (cost : β→ℕ) :
    ((xs.flatMap ys).map cost).sum=(xs.map (fun x => ((ys x).map cost).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]

noncomputable def componentFeeSum (centers : MixedSharp.Classification) (p : Invocation root N (f+1)) (fee : PriceFee) :=
  ((components (@centers) p).attach.map fun x =>
    ((pricesAt p (Classical.choose (component_exists (@centers) p x.val x.property))).map
      fun q => fee q.graph q.capacity).sum).sum

set_option maxHeartbeats 800000 in
theorem listedFee_parts (centers : MixedSharp.Classification) (p : Invocation root N (f+1)) (fee : PriceFee) :
    let pn : 0<p.frame.red := by have := p.frame.largeRed; omega
    let pm : 0<p.frame.blue := by have := p.frame.largeBlue; omega
    let sites := (survey (@centers) p).2.sites.out
    let e := endpoint (@centers) p
    listedFee (@centers) p (@fee)=
      ((sites.flatMap RoundedRankedWarm.queries).map (fun q => fee q.1 q.2)).sum+
      ((RoundedLiveCore.endSets pn pm e.graph e.cap).map
        (fun U => fee e.graph (BatchPriceQuery.probe e.cap U))).sum+
      sharedCharge 2 e.graph e.cap (fun H d => fee H d)+componentFeeSum (@centers) p (@fee) := by
  dsimp only
  let cost (q : PriceSite p.frame) := fee q.graph q.capacity
  let e := endpoint (@centers) p
  have warm_eq : ((warm (centers:=@centers) p).map cost).sum=
      (((survey (@centers) p).2.sites.out.flatMap RoundedRankedWarm.queries).map fun q => fee q.1 q.2).sum := by
    unfold warm
    rw [flat_cost,flat_cost]
    apply congrArg List.sum
    apply List.map_congr_left
    intro site _
    simp only [List.map_map,Function.comp_apply,cost]
    exact congrArg List.sum (List.attach_map_val (l:=RoundedRankedWarm.queries site) (f:=fun q => fee q.1 q.2))
  have bin_eq : ((binLabel (centers:=@centers) p).map cost).sum=
      sharedCharge 2 e.graph e.cap (fun H d => fee H d) := by
    dsimp only [sharedCharge,binLabel,e]
    split <;> simp_all [cost]
  change (((frameQueries (centers:=@centers) p).map cost).sum)=_
  unfold frameQueries
  simp only [List.map_append,List.sum_append,warm_eq,bin_eq]
  unfold boundary componentFeeSum
  simp only [flat_cost,List.map_map,Function.comp_def,cost,e]

end Multiflow.DoubleClique.Island.RoundedMixed.FrameVisits

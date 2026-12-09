import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeArchiveLeaf
import Multiflow.Algorithm.Recursion.DoubleCliqueAlgorithmCorrect
import Multiflow.Center.Configuration.DoubleCliquePositiveCenterFromScan

/-! A connected frozen component retains its failed fork tests. If the
midpoint and bridge searches both miss, it produces the residual that
Section 7 excludes. -/
namespace Multiflow.DoubleClique.Island.BridgeArchiveLeaf

open AlgorithmArithmeticSparse GeneratorAssembly OptimizedPricing LiveCore CutParity NoSleeves
open ForkValueScan EdgePriceQuery
open private base_eq from Multiflow.Algorithm.UnitReduction.DoubleCliqueForkGridPhase
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ}

/-- The stored fork tests, empty cut, and two missed scans contradict the
center exclusion supplied to the solver. -/
theorem no_center_after_miss (hn : 2≤n) (hm : 2≤m) (classify : AlgorithmCorrect.Classified n m)
    (base : ℕ) (data : FrozenInput G c base) (nd : NoDirect c)
    (reach : ∀ u v,Ordinary G u → Ordinary G v → Relation.ReflTransGen (OrdinaryLink G c) u v)
    (empty : data.cut=[])
    (mid : MidpointQuery.accepts G c ⟨0,by omega⟩ ⟨0,by omega⟩ base=false)
    (miss : BridgeSearch.scan G=none) : False := by
  let pn : 0<n := by omega
  let pm : 0<m := by omega
  let W := PureTagResume.prices pn pm
  have correct (H : Network n m) : ExactValue H (W H) := BoundedQuery.exact_value pn pm
  let dual := fun H : Network n m => pinned_minmax H pn pm
  have conn := connected_of_reach reach
  have single := unique pn pm base data nd conn empty mid
  have same : W G c=base := base_eq pn pm data.attained
  let P := CenterProgress.ofScan G c data.normal data.one nd single W correct dual (by
    intro v ov
    let Q := PhysicalForks.atVertex G c data.normal data.loopless v ov
    exact ⟨Q,same.symm ▸ data.closed pn pm v Q⟩)
  have ordinary : ∃ v, Ordinary G v := by
    by_contra none
    let a : Fin n := ⟨0,pn⟩
    let b : Fin m := ⟨0,pm⟩
    have both : MidpointQuery.label G a b=SaturatedCenter.pin G := by
      apply Subtype.ext
      funext v
      have term : ∃ t,v=G.terminal t := by
        by_contra! no
        exact none ⟨v,no⟩
      obtain ⟨t,rfl⟩ := term
      rw [(MidpointQuery.label G a b).property,(SaturatedCenter.pin G).property]
    have accept := (MidpointQuery.accepts_iff (W G) (correct G) c nd a b).mpr ⟨a,b,by rw [both,single]; simp⟩
    rw [same] at accept
    exact Bool.noConfusion (mid.symm.trans accept)
  obtain ⟨v,ov⟩ := ordinary
  exact classify (P.toResidual dual conn (fun w _ => data.loopless w) miss ov)

end Multiflow.DoubleClique.Island.BridgeArchiveLeaf

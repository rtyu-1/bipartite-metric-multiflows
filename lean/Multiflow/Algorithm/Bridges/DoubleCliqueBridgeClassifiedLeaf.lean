import Multiflow.Algorithm.Bridges.DoubleCliqueBridgeArchiveLeaf
import Multiflow.Algorithm.Recursion.DoubleCliqueAlgorithmCorrect
import Multiflow.Algorithm.TerminalCuts.DoubleCliqueCanonicalGridLeafWork

/-! Feed the transported failures of the three physical pairings to the
classified positive-center residual. On a bridge miss the two canonical
color solvers necessarily return original half-grid paths. -/
namespace Karzanov.DoubleClique.Island.BridgeArchiveLeaf

open AlgorithmArithmeticSparse GeneratorAssembly OptimizedPricing LiveCore CutParity NoSleeves
open ForkValueScan EdgePriceQuery
open private base_eq from Multiflow.Algorithm.UnitReduction.DoubleCliqueForkGridPhase
variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ}

section
variable (hn : 2≤n) (hm : 2≤m) (classify : AlgorithmCorrect.Classified n m)
    (base : ℕ) (data : FrozenInput G c base) (nd : NoDirect c)
    (reach : ∀ u v,Ordinary G u → Ordinary G v → Relation.ReflTransGen (OrdinaryLink G c) u v)
    (loopless : PhysicalForks.Loopless G c)
    (closed : ∀ v,∀ Q : FourFork G c v,queryScan (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) base Q=none)
    (empty : data.cut=[])
    (mid : MidpointQuery.accepts G c ⟨0,by omega⟩ ⟨0,by omega⟩ base=false)
    (miss : BridgeSearch.scan G=none)

include hn hm classify data nd reach loopless closed empty mid miss in
theorem layout_of_miss : HasCanonicalLayout G := by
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
    let Q := PhysicalForks.atVertex G c data.normal loopless v ov
    exact ⟨Q,same.symm ▸ closed v Q⟩)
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
  exact classify (P.toResidual dual conn (fun w _ => loopless w) miss ov)

include hn hm classify data nd reach loopless closed empty mid miss in
/-- This reader has no search continuation. The accepted cached color-bank
candidate is exactly the value obtained from the compiled physical tests. -/
def canonical_of_miss : Work (ForkGridPhase.Answer G c 2) :=
  let result := CanonicalGridLeaf.attempt (by omega : 0<n) (by omega : 0<m) c data.one base data.attained
  let accepted := CanonicalGridLeaf.accepts_layout (by omega : 0<n) (by omega : 0<m) c data.one base data.attained
    (layout_of_miss hn hm classify base data nd reach loopless closed empty mid miss)
  ⟨result.value.get accepted,result.ops⟩

include hn hm classify data nd reach empty mid miss in
/-- The compact physical archive carries both closure invariants needed
by the classified callback after direct links and components split. -/
def closedCanonical : Work (ForkGridPhase.Answer G c 2) :=
  canonical_of_miss hn hm classify base data nd reach data.loopless (data.closed (by omega) (by omega))
    empty mid miss

include hn hm classify data nd reach empty mid miss in
theorem closedCanonical_work (S : ℕ) (room : CanonicalBankSolve.slots G≤S) :
    (closedCanonical hn hm classify base data nd reach empty mid miss).ops≤320*S*ForkTagPhases.rate S :=
  CanonicalGridLeaf.attempt_work (by omega) (by omega) c data.one base data.attained data.normal S room

end
end Karzanov.DoubleClique.Island.BridgeArchiveLeaf

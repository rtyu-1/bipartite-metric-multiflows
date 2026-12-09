import Multiflow.Algorithm.UnitReduction.DoubleCliqueForkQueries
import Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveSweep
import Multiflow.Existence.Reductions.DoubleCliqueNaturalReductionParallel

/-! Passing from the actual three-pairing tests to the center/midpoint
hypothesis of the positive-edge algorithm. The scan may use any ordering
of the four incident physical edge IDs, including in the presence of
parallel edges. -/
namespace Multiflow.DoubleClique.Island.ForkCoreScan

open EdgePriceQuery PositiveEdgeStep
open private incident neighbor_unique from Multiflow.Existence.Reductions.DoubleCliqueNaturalReductionParallel

variable {n m : ℕ} {G : Network n m} {c : Fin G.nE → ℕ} {v : Fin G.nV}

private theorem fork_ext (D P : FourFork G c v) (arms : D.arm = P.arm)
    (neighbors : D.neighbor = P.neighbor) : D = P := by
  cases D
  cases P
  congr

/-- Any fork at this vertex is a permutation of the recorded four edge
IDs; the endpoint associated with an ID is then forced as well. -/
theorem reorders (D P : FourFork G c v) : ∃ σ : Equiv.Perm FourPorts, D.permuted σ = P := by
  classical
  have port (i : FourPorts) : ∃ j, D.arm j = P.arm i :=
    D.cover _ (by rw [P.live]; decide) (incident (P.joined i))
  choose matchArm same using port
  have inj : Function.Injective matchArm := by
    intro i j eq
    exact P.arm.injective ((same i).symm.trans ((congrArg D.arm eq).trans (same j)))
  let σ := Equiv.ofBijective matchArm ⟨inj,Finite.surjective_of_injective inj⟩
  refine ⟨σ,fork_ext _ _ (Function.Embedding.ext same) ?_⟩
  funext i
  change D.neighbor (matchArm i) = P.neighbor i
  apply neighbor_unique (D.joined (matchArm i))
  rw [same i]
  exact P.joined i

theorem core_of_scan (W : ValueOracle n m) (exactW : ∀ H, ExactValue H (W H))
    (fail : ∀ v, (∀ t, v ≠ G.terminal t) →
      ∃ D : FourFork G c v, ForkValueScan.queryScan W (W G c) D = none)
    (splits : NaturalForkLossless G c) :
    ∀ f ∈ minimizers G c, ∀ v, (∀ t, v ≠ G.terminal t) → CoreSite (f.val v) := by
  intro f hf v ordinary
  have noRoot (label : ∃ t, f.val v = natural t) : False := by
    obtain ⟨P,S,feas,reached⟩ := splits f hf v ordinary label
    obtain ⟨D,miss⟩ := fail v ordinary
    rw [ForkValueScan.queryScan_eq W exactW D] at miss
    obtain ⟨σ,perm⟩ := reorders D P
    have strict := (ForkValueScan.scan_none_iff W exactW D).mp miss σ
    rw [perm] at strict
    obtain ⟨g,hg,parentValue⟩ := exactW G c
    obtain ⟨h,_,childValue⟩ := exactW P.network P.capacity
    have least := (mem_minimizers c g).mp hg f
    have upper := weakDuality (pinned_admissible h.val h.property) feas
    change value S ≤ pinnedCost P.capacity h at upper
    have bad : (W P.network P.capacity : ℝ) < (W G c : ℝ) := by exact_mod_cast strict
    rw [childValue,parentValue,bill_cast,bill_cast] at bad
    linarith
  cases site : f.val v with
  | center => exact .center
  | midpoint a b => exact .midpoint a b
  | left a => exact (noRoot ⟨.inl a,site⟩).elim
  | right b => exact (noRoot ⟨.inr b,site⟩).elim

end Multiflow.DoubleClique.Island.ForkCoreScan

import Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedWarmBatchGrid

/-! Observe each visited physical fork/tag state during phase recursion. The
observer returns only a scalar. The zero-fee driver retains no graph history. -/
namespace Multiflow.DoubleClique.Island.RoundedWarmBatchGrid
open GeneratorAssembly FrozenEdgeArchive FrozenBatchSelector FrozenBatchPhase ForkGridPhase
open PersistentForkLoop ForkValueScan ForkPhaseWork ForkTagPhases OptimizedPricing EdgePriceQuery
open WarmBatchGrid (FourBound LeafWithinRank LeafWithinScore)
open private F base_eq from Multiflow.Algorithm.UnitReduction.DoubleCliqueForkGridPhase
open private Multiflow.DoubleClique.Island.RoundedWarmBatchGrid.drive
  Multiflow.DoubleClique.Island.RoundedWarmBatchGrid.advance
  Multiflow.DoubleClique.Island.RoundedWarmBatchGrid.advanceObserved
  Multiflow.DoubleClique.Island.RoundedWarmBatchGrid.Survey.stop
  Multiflow.DoubleClique.Island.RoundedWarmBatchGrid.Survey.before
  Multiflow.DoubleClique.Island.RoundedWarmBatchGrid.Survey.reindex
  Multiflow.DoubleClique.Island.RoundedWarmBatchGrid.PhaseDriver from Multiflow.Complexity.RoundedRecursion.DoubleCliqueRoundedWarmBatchGrid
variable {n m k S : ℕ}

private def driveObserved (observe : Site n m S → ℕ) (hn : 2≤n) (hm : 2≤m) (hk : 0<k) {limit maxMass : ℕ} {within : (H : Network n m) → (Fin H.nE→ℕ) → Prop} {start : Prop} {α : ℕ → ℕ → Type} (down : ∀ {H J : Network n m} {d : Fin H.nE→ℕ} {b : Fin J.nE→ℕ},
    BridgeMassOrder.score H d≤BridgeMassOrder.score J b → within J b → within H d)
    (leaf : LeafWithinRank hn hm k limit maxMass within start α) :
    (fuel : ℕ) → Multiflow.DoubleClique.Island.RoundedWarmBatchGrid.PhaseDriver hn hm leaf S fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro G c vs archive unit eu base parent cache room _ _ _ _ _
    exact False.elim (by unfold ForkTagPotential.size ForkPhaseSchedule.size at room; omega)
  | succ fuel recur => exact Multiflow.DoubleClique.Island.RoundedWarmBatchGrid.advanceObserved hn hm hk @down leaf S fuel recur observe

def observedWithinScore {α : ℕ → ℕ → Type} (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (S : ℕ) (observe : Site n m S → ℕ)
    (G : Network n m) (c : Fin G.nE→ℕ) (vs : List (Fin G.nV)) (archive : Archive G c)
    (leaf : LeafWithinScore hn hm k (ForkTagPotential.size G c) (ForkTagPotential.mass G c) (BridgeMassOrder.score G c) (FourBound G c) α)
    (unit : ∀j,c j≤1) (eu : InnerEuler G c)
    (base : ℕ) (cost : ∀ J,Optimal G c J → (base:ℝ)=2*value J)
    (cache : Cached (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) G c vs)
    (room : ForkTagPotential.size G c≤S) : Run G c k S vs.length archive.ids.card α :=
  (driveObserved observe (within:=fun H d => BridgeMassOrder.score H d≤BridgeMassOrder.score G c) hn hm hk
    (fun h a => h.trans a) leaf S G c vs archive unit eu base
    (base_eq (by omega) (by omega) cost) cache room room le_rfl le_rfl le_rfl id).val

private noncomputable def Run.setMeter {G : Network n m} {c : Fin G.nE→ℕ} {S pending stored : ℕ}
    {α : ℕ → ℕ → Type} (observe : Site n m S → ℕ) (r : Run G c k S pending stored α) :
    Run G c k S pending stored α :=
  {r with survey := {r.survey with meter := (r.survey.sites.out.map observe).sum}}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem advance_observed (hn : 2≤n) (hm : 2≤m) (hk : 0<k) {limit maxMass : ℕ}
    {within : (H : Network n m) → (Fin H.nE→ℕ) → Prop} {start : Prop}
    (down : ∀ {H J : Network n m} {d : Fin H.nE→ℕ} {b : Fin J.nE→ℕ},
      BridgeMassOrder.score H d≤BridgeMassOrder.score J b → within J b → within H d)
    {α : ℕ→ℕ→Type} (leaf : LeafWithinRank hn hm k limit maxMass within start α) (S fuel : ℕ) (observe : Site n m S → ℕ)
    (recT : Multiflow.DoubleClique.Island.RoundedWarmBatchGrid.PhaseDriver hn hm leaf S fuel) (recF : Multiflow.DoubleClique.Island.RoundedWarmBatchGrid.PhaseDriver hn hm leaf S fuel)
    (ih : ∀ G c vs a u e b p z t s l h i sh, (recT G c vs a u e b p z t s l h i sh).val = ((recF G c vs a u e b p z t s l h i sh).val).setMeter observe) :
    ∀ (G : Network n m) (c : Fin G.nE→ℕ) (vs : List (Fin G.nV)) (a : Archive G c)
      (u : ∀e,c e≤1) (e : InnerEuler G c) (b : ℕ)
      (p : values (F (by omega : 0<n) (by omega : 0<m)) G c=b)
      (z : Cached (values (F (by omega : 0<n) (by omega : 0<m))) G c vs)
      (t : ForkTagPotential.size G c≤fuel+1) (s : ForkTagPotential.size G c≤S)
      (l : ForkTagPotential.size G c≤limit) (h : ForkTagPotential.mass G c≤maxMass)
      (i : within G c) (sh : start → FourBound G c),
      (Multiflow.DoubleClique.Island.RoundedWarmBatchGrid.advanceObserved hn hm hk @down leaf S fuel recT observe G c vs a u e b p z t s l h i sh).val =
      ((Multiflow.DoubleClique.Island.RoundedWarmBatchGrid.advance hn hm hk @down leaf S fuel recF G c vs a u e b p z t s l h i sh).val).setMeter observe := by
  let mapped : Multiflow.DoubleClique.Island.RoundedWarmBatchGrid.PhaseDriver hn hm leaf S fuel :=
    fun G c vs a u e b p z t s l h i sh =>
      ⟨((recF G c vs a u e b p z t s l h i sh).val).setMeter observe,
        (ih G c vs a u e b p z t s l h i sh) ▸ (recT G c vs a u e b p z t s l h i sh).property⟩
  have eq : recT = mapped := by
    funext G c vs a u e b p z t s l h i sh
    exact Subtype.ext (ih G c vs a u e b p z t s l h i sh)
  intro G c vs a u e b p z t s l h i sh
  rw [eq]
  unfold Multiflow.DoubleClique.Island.RoundedWarmBatchGrid.advance
  unfold Multiflow.DoubleClique.Island.RoundedWarmBatchGrid.advanceObserved
  dsimp only [mapped, Run.setMeter]
  split
  · dsimp only [id_eq]
    simp only [Multiflow.DoubleClique.Island.RoundedWarmBatchGrid.Survey.reindex,
      Multiflow.DoubleClique.Island.RoundedWarmBatchGrid.Survey.before,Erased.out_mk,List.map_cons,List.sum_cons]
  · split <;> dsimp only [id_eq] <;>
      simp only [Multiflow.DoubleClique.Island.RoundedWarmBatchGrid.Survey.reindex,
        Multiflow.DoubleClique.Island.RoundedWarmBatchGrid.Survey.before,
        Multiflow.DoubleClique.Island.RoundedWarmBatchGrid.Survey.stop,Erased.out_mk,List.map_cons,
        List.sum_cons,List.map_nil,List.sum_nil,Nat.add_zero]

set_option maxRecDepth 8192 in
private theorem drive_observed (hn : 2≤n) (hm : 2≤m) (hk : 0<k) {limit maxMass : ℕ}
    {within : (H : Network n m) → (Fin H.nE→ℕ) → Prop} {start : Prop}
    (down : ∀ {H J : Network n m} {d : Fin H.nE→ℕ} {b : Fin J.nE→ℕ},
      BridgeMassOrder.score H d≤BridgeMassOrder.score J b → within J b → within H d)
    {α : ℕ→ℕ→Type} (leaf : LeafWithinRank hn hm k limit maxMass within start α) (S : ℕ) (observe : Site n m S → ℕ) :
    ∀ (fuel : ℕ) (G : Network n m) (c : Fin G.nE→ℕ) (vs : List (Fin G.nV)) (a : Archive G c)
      (u : ∀e,c e≤1) (e : InnerEuler G c) (b : ℕ)
      (p : values (F (by omega : 0<n) (by omega : 0<m)) G c=b)
      (z : Cached (values (F (by omega : 0<n) (by omega : 0<m))) G c vs)
      (t : ForkTagPotential.size G c≤fuel) (s : ForkTagPotential.size G c≤S)
      (l : ForkTagPotential.size G c≤limit) (h : ForkTagPotential.mass G c≤maxMass)
      (i : within G c) (sh : start → FourBound G c),
      (driveObserved observe hn hm hk @down leaf fuel G c vs a u e b p z t s l h i sh).val =
      ((Multiflow.DoubleClique.Island.RoundedWarmBatchGrid.drive hn hm hk @down leaf S fuel G c vs a u e b p z t s l h i sh).val).setMeter observe := by
  intro fuel
  induction fuel with
  | zero =>
    intro G c vs a u e b p z t
    unfold ForkTagPotential.size ForkPhaseSchedule.size at t
    omega
  | succ fuel ih =>
    exact advance_observed hn hm hk @down leaf S fuel observe _ _ ih

theorem observedWithinScore_eq {α : ℕ → ℕ → Type} (hn : 2≤n) (hm : 2≤m) (hk : 0<k) (S : ℕ) (observe : Site n m S → ℕ)
    (G : Network n m) (c : Fin G.nE→ℕ) (vs : List (Fin G.nV)) (archive : Archive G c)
    (leaf : LeafWithinScore hn hm k (ForkTagPotential.size G c) (ForkTagPotential.mass G c) (BridgeMassOrder.score G c) (FourBound G c) α)
    (unit : ∀j,c j≤1) (eu : InnerEuler G c)
    (base : ℕ) (cost : ∀ J,Optimal G c J → (base:ℝ)=2*value J)
    (cache : Cached (PureTagResume.prices (by omega : 0<n) (by omega : 0<m)) G c vs)
    (room : ForkTagPotential.size G c≤S) :
    observedWithinScore hn hm hk S observe G c vs archive leaf unit eu base cost cache room =
      (solveWithinScore hn hm hk S G c vs archive leaf unit eu base cost cache room).setMeter observe := by
  exact drive_observed (within:=fun H d => BridgeMassOrder.score H d≤BridgeMassOrder.score G c) hn hm hk
    (fun h a => h.trans a) leaf S observe S G c vs archive unit eu base _ cache room room le_rfl le_rfl le_rfl id

end Multiflow.DoubleClique.Island.RoundedWarmBatchGrid

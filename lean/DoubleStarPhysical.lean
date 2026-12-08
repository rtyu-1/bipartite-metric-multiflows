import Multiflow.Center.AdjacentVertices.DoubleStarPhysicalExclusion
import Multiflow.Center.Configuration.DoubleCliquePositiveCenterFromScan
import Multiflow.Model.Duality.DoubleCliquePinnedMinMax

/-! The repeated label of a user-supplied minimizing split pin has the
opposite color. Replace the chosen pin at that port in the natural three-row
system, then apply the physical one-arm / two-arm enumeration to its edge. -/
namespace Multiflow.DoubleClique.Island
open CutParity ExteriorPrice ExteriorPrice.SingleArm
open private barrier_chord from Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorBarrier
open private extension_chords from Multiflow.Center.ExteriorCosts.DoubleCliqueExteriorPrice

variable {n m : ℕ} {B : PositiveCenterResidual n m} {v : Fin B.G.nV}
  {D : FourFork B.G B.c v} {s : Terminal n m}

private theorem reads_barrier (S : SingleArm D s) (i : Fin 3) (t : Terminal n m)
    (g : Pinned (D.permuted (pairing i)).network)
    (arm : (CenterSplit.extension D (pairing i) g).val (D.neighbor (port i)) = natural s)
    (twice : ∀ j : Fin 3, j ≠ i →
      (CenterSplit.extension D (pairing i) g).val (D.neighbor (port j)) = natural t) :
    S.profileOf (barrierRow s t i) = profile D (CenterSplit.extension D (pairing i) g) := by
  apply Subtype.ext
  funext a
  let f := CenterSplit.extension D (pairing i) g
  change fill s (barrierRow s t i) a = f.val (D.neighbor a)
  by_cases h : a=(0,false)
  · subst a
    simpa [S.root,fill] using (f.property s).symm
  · obtain ⟨j,rfl⟩ := (by decide +kernel : ∀ a : FourPorts, a≠(0,false) → ∃ j : Fin 3, port j=a) a h
    have read (U : Row n m) : fill s U (port j) = U j := by fin_cases j <;> rfl
    rw [read]
    by_cases eq : j=i
    · subst j; simpa [barrierRow,barrier] using arm.symm
    · simpa [barrierRow,barrier,Ne.symm eq] using (twice j eq).symm

private theorem price_of_min (S : SingleArm D s) (dual : ∀ H : Network n m, PinnedDuality H)
    (i : Fin 3) (t : Terminal n m) (g : Pinned (D.permuted (pairing i)).network)
    (minG : g ∈ minimizers _ (D.permuted (pairing i)).capacity)
    (row : S.profileOf (barrierRow s t i)=profile D (CenterSplit.extension D (pairing i) g)) :
    S.price (barrierRow s t i) = -2 := by
  let σ := pairing i
  let R := D.permuted σ
  obtain ⟨h,F,_,minH,opt,loss⟩ := B.every_split_unit_loss R dual
  have eq : pinnedCost R.capacity g = pinnedCost R.capacity h :=
    le_antisymm ((mem_minimizers _ _).mp minG h) ((mem_minimizers _ _).mp minH g)
  let f := CenterSplit.extension D σ g
  have chord : chords σ (labels D f) = 0 := by
    exact (congrArg (chords σ) (congrArg Subtype.val row).symm).trans (barrier_chord s (natural t) i)
  have low := (sharp_split D dual σ).1 (profile D f)
  have high := cost_le D f
  have top := CenterSplit.charge_eq D σ g
  rw [CenterSplit.outside_eq, ←extension_chords,show chords σ (labels D (CenterSplit.extension D σ g)) = 0 from chord] at top
  have bill := S.cast_price (barrierRow s t i)
  rw [row] at bill
  change (-2:ℝ) ≤ ExteriorPrice.cost D (profile D f) + (chords σ (labels D f) : ℝ) at low
  rw [chord,Nat.cast_zero,add_zero] at low
  rw [Nat.cast_zero,add_zero] at top
  change 2 * D.exteriorScore f = 2 * pinnedCost R.capacity g at top
  change (S.price (barrierRow s t i) : ℝ) = ExteriorPrice.cost D (profile D f) at bill
  exact_mod_cast (show (S.price (barrierRow s t i) : ℝ) = -2 by linarith only [low,high,top,eq,opt,loss,bill])

/-- The supplied minimizing split pin itself fixes the nomination at port i.
Complete it by natural minimizing pins at the two other ports. -/
theorem PositiveCenterResidual.double_star_barrier (B : PositiveCenterResidual n m)
    (hn : 3≤n) (hm : 3≤m) {v : Fin B.G.nV} (D : FourFork B.G B.c v) (s : Terminal n m)
    (arm : D.neighbor (0,false) = B.G.terminal s)
    (single : ∀ i : Fin 3, Ordinary B.G (D.neighbor (port i)))
    (i : Fin 3) (t : Terminal n m) (g : Pinned (D.permuted (pairing i)).network)
    (minG : g ∈ minimizers _ (D.permuted (pairing i)).capacity)
    (atArm : (CenterSplit.extension D (pairing i) g).val (D.neighbor (port i)) = natural s)
    (twice : ∀ j : Fin 3, j ≠ i →
      (CenterSplit.extension D (pairing i) g).val (D.neighbor (port j)) = natural t) :
    t.isLeft ≠ s.isLeft := by
  classical
  have dual (H : Network n m) : PinnedDuality H := pinned_minmax H (by omega) (by omega)
  have S : SingleArm D s := SingleArm.of_physical dual arm (by
    rintro ⟨k,b⟩ h
    fin_cases k <;> cases b
    · contradiction
    · exact single 0
    · exact single 1
    · exact single 2)
  obtain ⟨W⟩ := naturalArmWitnesses_nonempty S hn hm dual
  let a := Function.update W.root i t
  let p := Function.update W.pin i g
  have actual (j) : p j ∈ minimizers _ (D.permuted (pairing j)).capacity ∧
      S.profileOf (barrierRow s (a j) j) = profile D (CenterSplit.extension D (pairing j) (p j)) ∧
      S.price (barrierRow s (a j) j) = -2 := by
    by_cases h : j=i
    · subst j
      have read := reads_barrier S i t g atArm twice
      simpa [a,p] using And.intro minG (And.intro read (price_of_min S dual i t g minG read))
    · simpa [a,p,Function.update_of_ne h] using
        And.intro (W.minimizes j) (And.intro (W.realizes j) (W.price j))
  have T : Table s (fun j => barrierRow s (a j) j) S.price :=
    ⟨W.table.center,W.table.parity,W.table.star,W.table.split,
      fun j => by simpa only [barrier_chord,Nat.cast_zero,sub_zero] using (actual j).2.2,W.table.uncross⟩
  have distinct (j : Fin 3) : a j ≠ s := by
    intro eq
    have lower := T.barrier_distance j (natural (a j)) rfl
    rw [eq,(siteDist_eq_zero _ _).2 rfl] at lower
    omega
  intro sameColor
  have far : dist s (a i) = 2 := by
    have ne : t≠s := by simpa [a] using distinct i
    cases s <;> cases t <;> simp_all [dist,a,Sum.isLeft,eq_comm]
  have pat := naturalArmPattern_of_roots a distinct ⟨i,far⟩
    (fun j k ne hj hk => S.same_side_nominees_eq (by omega) (by omega) dual j k ne _ _ hj hk
      (actual j).2.2 (actual k).2.2)
    (fun j k ne hj eq => T.distinct_opposite j k ne hj rfl (by rw [eq]))
  let A : NaturalArmWitnesses S := ⟨a,p,pat,T,fun j => (actual j).1,
    fun j => (actual j).2.1,fun j => (actual j).2.2⟩
  have opposite : s.isLeft ≠ (a i).isLeft := A.opposite_at_internal_edge hn hm i
  exact opposite (by simpa [a] using sameColor.symm)

end Multiflow.DoubleClique.Island

open Lean Elab Command in
run_cmd do
  let (_, audit) := ((CollectAxioms.collect ``Multiflow.DoubleClique.Island.PositiveCenterResidual.double_star_barrier).run (← getEnv)).run {}
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  unless audit.axioms.all allowed.contains do
    throwError "Unexpected axioms in the positive double-star proof: {audit.axioms}"

namespace Multiflow.DoubleClique.Island.DoubleStar

open CutParity ExteriorPrice ExteriorPrice.SingleArm

/-- Pair the only terminal edge at an inner vertex with an internal edge.
If an optimal split potential labels the selected neighbor by that terminal
and the other two by the same terminal, the repeated label has the opposite color. -/
theorem adjacent_star_comparison (hn : 3 ≤ n) (hm : 3 ≤ m) (B : CenterProgress.Input n m)
    (connected : NoSleeves.Connected B.c)
    (loopless : ∀ v, Ordinary B.G v → ∀ e, 0 < B.c e → B.G.edge e ≠ (v,v))
    (bridgeless : ¬ ∃ e, OrdinaryBridge B.G e) {v : Fin B.G.nV}
    (D : FourFork B.G B.c v) (s : Terminal n m)
    (arm : D.neighbor (0,false) = B.G.terminal s)
    (single : ∀ i : Fin 3, Ordinary B.G (D.neighbor (port i)))
    (i : Fin 3) (t : Terminal n m)
    (f : Pinned (D.permuted (pairing i)).network)
    (minG : f ∈ minimizers _ (D.permuted (pairing i)).capacity)
    (atArm : (CenterSplit.extension D (pairing i) f).val (D.neighbor (port i)) = natural s)
    (twice : ∀ j : Fin 3, j ≠ i →
      (CenterSplit.extension D (pairing i) f).val (D.neighbor (port j)) = natural t) :
    t.isLeft ≠ s.isLeft := by
  let residual := B.toResidual
    (fun H => pinned_minmax H (by omega) (by omega)) connected loopless
    ((BridgeSearch.miss_iff B.G).2 bridgeless) D.ordinary
  exact PositiveCenterResidual.double_star_barrier
    residual hn hm D s arm single i t f minG atArm twice

end Multiflow.DoubleClique.Island.DoubleStar

open Lean Elab Command in
run_cmd do
  let (_, audit) := ((CollectAxioms.collect ``Multiflow.DoubleClique.Island.DoubleStar.adjacent_star_comparison).run (← getEnv)).run {}
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  unless audit.axioms.all allowed.contains do
    throwError "Unexpected axioms in the physical adjacent-star proof: {audit.axioms}"

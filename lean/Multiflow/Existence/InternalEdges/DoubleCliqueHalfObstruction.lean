import Multiflow.Center.Configuration.DoubleCliqueCenterObstruction
import Multiflow.Existence.Reductions.DoubleCliqueNaturalReductionObstruction
import Multiflow.Algorithm.PathRecovery.DoubleCliqueLocalRestrictionObstruction
import Multiflow.Existence.Reductions.DoubleCliqueCoreConnectivity
import Multiflow.Existence.Reassembly.DoubleCliqueComponentBoundary

/-! The two remaining cases for the half-integrality theorem, starting
from an arbitrary integer-capacity inner Eulerian graph. In the saturated
case the witness has no fixed pair quotas. In the priced case the local
witnesses are stocks on the specified doubled physical components. -/
namespace Multiflow.DoubleClique.Island

open CutParity CutParity.Restriction PortGeometry

structure CenterFailure (n m : ℕ) where
  G : Network n m
  c : Fin G.nE → ℕ
  euler : InnerEuler G c
  realSaturation : ∃ F : Stock G, Feasible G c F ∧ SaturatedPairing G c F
  noHalfSaturation : ¬ ∃ H : Stock G, Feasible G c H ∧ SaturatedPairing G c H ∧ OnGrid 2 H
  redStrict : ∀ a, 2 * degree G c (G.terminal (.inl a)) < ∑ i, degree G c (G.terminal (.inl i))
  blueStrict : ∀ b, 2 * degree G c (G.terminal (.inr b)) < ∑ j, degree G c (G.terminal (.inr j))
  redCount : 3 ≤ (Finset.univ.filter (fun a => 0 < degree G c (G.terminal (.inl a)))).card
  blueCount : 3 ≤ (Finset.univ.filter (fun b => 0 < degree G c (G.terminal (.inr b)))).card

theorem CenterFailure.not_eulerBound {n m} (C : CenterFailure n m) : ¬ EulerBound n m 2 := by
  intro bound
  obtain ⟨F,hF,sat⟩ := C.realSaturation
  obtain ⟨H,hH,grid⟩ := bound C.G C.c C.euler
  have top := (ceiling_iff_saturated hF).mpr sat
  have le := hH.2 F hF
  rw [top] at le
  exact C.noHalfSaturation ⟨H,hH.1,(ceiling_iff_saturated hH.1).mp
    ((value_le_ceiling hH.1).antisymm le),grid⟩

structure PricedFailure (n m : ℕ) extends NormalizedObstruction n m 2 where
  one : ∀ e, c e = 1
  noDirect : NoSleeves.NoDirect c
  connected : ∀ u v, Ordinary G u → Ordinary G v → ∃ xs, G.WalksTo u xs v ∧
    (∀ w ∈ xs.map Prod.snd, Ordinary G w) ∧ ∀ e ∈ xs.map Prod.fst, 0 < c e
  sleeve : ∃ e, IsOrdinaryEdge G e ∧ 0 < cutLength c e
  core : ∀ f ∈ minimizers G c, ∀ v, Ordinary G v → CoreSite (f.val v)
  optimum : ∃ F : Stock G, Optimal G c F
  halves : ∀ F : Stock G, Optimal G c F → ∀ e, IsOrdinaryEdge G e → 0 < cutLength c e →
    tagColorLoad F e (fun p => terminalBlue p.src) false = 1/2 ∧
    tagColorLoad F e (fun p => terminalBlue p.src) true = 1/2
  centerStocks : ∀ x (ord : Ordinary G x) fallback, (∀ f ∈ minimizers G c, f.val x = .center) →
    StrictLocalOptimum c x ord (centerLabel c (zeroComponent G c x) fallback) .center
  pooledStocks : ∀ x (ord : Ordinary G x) f, f ∈ minimizers G c → ∀ a b, f.val x = .midpoint a b →
    StrictLocalOptimum c x ord (pooledLabel c (zeroComponent G c x) a b) (pooledSite c x a b)

/-- In the priced branch no neutral component escapes the rank count by
having zero incident sleeves. -/
theorem PricedFailure.sleeve_on_boundary {n m} (B : PricedFailure n m) (S : Component B.G B.c) :
    ∃ e, IsOrdinaryEdge B.G e ∧ 0 < cutLength B.c e ∧ 0 < B.c e ∧
      ((B.G.edge e).1 ∈ S.val ∨ (B.G.edge e).2 ∈ S.val) := by
  obtain ⟨w,ord,hp⟩ := B.sleeve
  apply sleeve_on_each_component _ w ord hp S
  intro u v ou ov
  obtain ⟨xs,walk,sites,edges⟩ := B.connected u v ou ov
  exact links_of_positive_walk xs walk ou sites edges

theorem half_failure_iff {n m} (hn : 3 ≤ n) (hm : 3 ≤ m)
    (dual : ∀ H : Network n m, PinnedDuality H) (single : DistinctNaturalForkInput n m)
    (twoRed : EulerBound 2 m 1) (twoBlue : EulerBound 2 n 1) :
    (¬ EulerBound n m 2) ↔ Nonempty (CenterFailure n m) ∨ Nonempty (PricedFailure n m) := by
  classical
  constructor
  · intro fail
    let root : Terminal n m := .inl ⟨0,by omega⟩
    obtain ⟨B,one,nd,walks⟩ := connected_positive_obstruction_of_failure fail (by decide) root dual
    obtain ⟨core,best,halves⟩ := B.core_forced_of_one one hn hm (by decide) dual single
    have eu : InnerEuler B.G B.c := by
      intro v h
      rw [B.normal.2 v h]
      exact ⟨2,rfl⟩
    by_cases has : ∃ e, IsOrdinaryEdge B.G e ∧ 0 < cutLength B.c e
    · right
      have stocks (v) (ord : Ordinary B.G v) := obstruction_local_optima B
        (by decide : 0 < 2) (by omega) (by omega) dual (fun e => by rw [one e]; decide)
        (fun v hv f hf => core f hf v hv) v ord
      exact ⟨⟨B,one,nd,walks,has,core,best,halves,
        fun v hv => (stocks v hv).1,fun v hv => (stocks v hv).2⟩⟩
    · left
      obtain ⟨f,hf⟩ : (minimizers B.G B.c).Nonempty := by
        apply Finset.card_pos.mp
        have h := (all_minimizers_price B.c (dual B.G)).1
        unfold cutScale at h
        omega
      have absent : NoSleeves.Absent B.c := by
        intro e _ a b
        exact Nat.eq_zero_of_not_pos (fun hp => has ⟨e,⟨a,b⟩,hp⟩)
      obtain ⟨_,euler,realStock,noHalf,ra,ba,rc,bc⟩ := NoSleeves.centerPart_strict B.c
        (by omega) (by omega) twoRed twoBlue eu (dual B.G) absent f hf (core f hf) B.bad
      exact ⟨⟨B.G,_,euler,realStock,noHalf,ra,ba,rc,bc⟩⟩
  · intro hcases
    rcases hcases with h | h
    · obtain ⟨C⟩ := h
      exact C.not_eulerBound
    · obtain ⟨B⟩ := h
      exact fun bound => B.bad (eulerBound_iff_unitFour.mp bound B.G B.c B.normal)

end Multiflow.DoubleClique.Island

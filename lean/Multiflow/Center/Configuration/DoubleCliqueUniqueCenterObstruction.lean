import Multiflow.Center.Configuration.DoubleCliquePositiveResidual

/-! In the connected, sleeveless branch the original minimum obstruction
itself reaches the terminal ceiling. Its unique minimizing potential is
the all-center pin. No passage to a different central network is needed. -/
namespace Multiflow.DoubleClique.Island

open CutParity CutParity.Restriction NoSleeves

variable {n m : ℕ}

/-- A single saturated optimal stock has spare capacity on every ordinary
edge simultaneously, with no exception for ordinary loops. -/
theorem CenterCase.saturated_interior {origin : CenterOrigin} (B : CenterCase n m origin)
    (dual : PinnedDuality B.G) :
    ∃ F : Stock B.G, Optimal B.G B.c F ∧ SaturatedPairing B.G B.c F ∧
      ∀ e, IsOrdinaryEdge B.G e → load F e < 1 := by
  obtain ⟨_,_,F,opt,_,slack⟩ := all_minimizers_price B.c dual
  obtain ⟨J,hj,sj⟩ := B.saturated
  have ceiling := (ceiling_iff_saturated hj).mpr sj
  refine ⟨F,opt,(ceiling_iff_saturated opt.1).mp
    ((value_le_ceiling opt.1).antisymm (ceiling ▸ opt.2 J hj)),?_⟩
  intro e ord
  have zero : cutLength B.c e = 0 := by
    apply (cutLength_zero_iff B.c e).mpr
    intro f hf
    rw [B.uniquePin,Finset.mem_singleton] at hf
    subst f
    rw [SaturatedCenter.pin_ordinary ord.1,SaturatedCenter.pin_ordinary ord.2]
  simpa only [B.one,Nat.cast_one] using slack e (by rw [B.one]; decide) zero

private theorem unique_center_case (B : NormalizedObstruction n m 2)
    (one : ∀ e, B.c e = 1) (nd : NoDirect B.c) (conn : Connected B.c) (no : Absent B.c)
    (dual : PinnedDuality B.G) (red : EulerBound 2 m 1) (blue : EulerBound 2 n 1)
    (core : ∀ f ∈ minimizers B.G B.c, ∀ v, Ordinary B.G v → CoreSite (f.val v)) :
    Nonempty (UniqueCenterFailure n m) := by
  classical
  have even : InnerEuler B.G B.c := by
    intro v ov
    rw [B.normal.2 v ov]
    exact ⟨2,rfl⟩
  have realStock : ∃ F : Stock B.G, Feasible B.G B.c F ∧ SaturatedPairing B.G B.c F := by
    by_contra empty
    exact B.bad (NoSleeves.connected B.c red even dual nd conn no core
      (fun F hf sat => (empty ⟨F,hf,sat⟩).elim))
  obtain ⟨F,hf,sat⟩ := realStock
  have noIntegral : ¬ ∃ J : Stock B.G, Feasible B.G B.c J ∧ SaturatedPairing B.G B.c J ∧ OnGrid 1 J := by
    rintro ⟨J,hj,sj,grid⟩
    apply B.bad
    apply half_of_integral B.c
    exact ⟨J,⟨hj,fun _ h => (value_le_ceiling h).trans_eq ((ceiling_iff_saturated hj).mpr sj).symm⟩,grid⟩
  have sr (a) : 2 * degree B.G B.c (B.G.terminal (.inl a)) <
      ∑ i, degree B.G B.c (B.G.terminal (.inl i)) := by
    apply lt_of_le_of_ne (saturated_red_degree_le hf sat a)
    intro eq
    exact noIntegral (Pooling.integral_saturation_of_dominant_red red B.c even a eq F hf sat)
  have sb (b) : 2 * degree B.G B.c (B.G.terminal (.inr b)) <
      ∑ i, degree B.G B.c (B.G.terminal (.inr i)) := by
    apply lt_of_le_of_ne (Pooling.saturated_blue_degree_le hf sat b)
    intro eq
    exact noIntegral (Pooling.integral_saturation_of_dominant_blue blue B.c even b eq F hf sat)
  exact ⟨{
    G := B.G, c := B.c, normal := B.normal, one := one, noDirect := nd, conn := conn
    uniquePin := SaturatedCenter.minimizers_singleton nd conn no sr sb F hf sat
    saturated := ⟨F,hf,sat⟩, strictRed := sr, strictBlue := sb
    hypotheses := (⟨B.bad, B.smaller⟩ : CenterMinimality B.G B.c) }⟩

/-- Both alternatives retain minimality for the original metric objective.
In the central alternative there is exactly one minimizing pin on the
whole graph and saturation holds at the original capacities. -/
theorem half_failure_iff_unique_center (hn : 3 ≤ n) (hm : 3 ≤ m)
    (dual : ∀ H : Network n m, PinnedDuality H) (single : DistinctNaturalForkInput n m)
    (red : EulerBound 2 m 1) (blue : EulerBound 2 n 1) :
    (¬ EulerBound n m 2) ↔ Nonempty (UniqueCenterFailure n m) ∨ Nonempty (PricedFailure n m) := by
  classical
  constructor
  · intro failure
    let root : Terminal n m := .inl ⟨0,by omega⟩
    obtain ⟨B,one,nd,walks⟩ := connected_positive_obstruction_of_failure failure (by decide) root dual
    obtain ⟨core,opt,halves⟩ := B.core_forced_of_one one hn hm (by decide) dual single
    by_cases priced : ∃ e, IsOrdinaryEdge B.G e ∧ 0 < cutLength B.c e
    · right
      have localStock (v) (ov : Ordinary B.G v) := obstruction_local_optima B
        (by decide : 0 < 2) (by omega) (by omega) dual (fun e => by rw [one e]; decide)
        (fun v hv f hf => core f hf v hv) v ov
      exact ⟨⟨B,one,nd,walks,priced,core,opt,halves,fun v hv => (localStock v hv).1,
        fun v hv => (localStock v hv).2⟩⟩
    · left
      apply unique_center_case B one nd _ _ (dual B.G) red blue core
      · intro u v ou ov
        exact FourValent.to_walk (B.connected (by decide) root dual nd ou ov)
      · intro e _ l r
        exact Nat.eq_zero_of_not_pos (fun pos => priced ⟨e,⟨l,r⟩,pos⟩)
  · intro h bound
    rcases h with h | h
    · obtain ⟨B⟩ := h
      exact B.bad (eulerBound_iff_unitFour.mp bound B.G B.c B.normal)
    · obtain ⟨B⟩ := h
      exact B.bad (eulerBound_iff_unitFour.mp bound B.G B.c B.normal)

end Multiflow.DoubleClique.Island

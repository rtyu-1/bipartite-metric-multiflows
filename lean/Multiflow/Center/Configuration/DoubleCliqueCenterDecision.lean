import Multiflow.Algorithm.UnitReduction.DoubleCliquePositiveSweep
import Multiflow.Algorithm.TerminalCuts.DoubleCliqueMidpointQuery

/-! Dispatch a connected component when the positive-edge scan found no cut
edges. The failed heaviest-pair test forces the center to be the *only*
minimizing labeling and every real optimum to saturate the terminals. -/
namespace Multiflow.DoubleClique.Island.CenterDecision

open NoSleeves EdgePriceQuery
open private constant_of_walk from Multiflow.Existence.Splitting.DoubleCliqueNoSleeves
variable {n m : ℕ} {G : Network n m}

private theorem pin_ext {f g : Pinned G}
    (eq : ∀ v, CutParity.Ordinary G v → f.val v = g.val v) : f = g := by
  apply Subtype.ext
  funext v
  by_cases t : ∃ s, v = G.terminal s
  · obtain ⟨s,rfl⟩ := t
    rw [f.property, g.property]
  · exact eq v (fun s h => t ⟨s,h⟩)

/-- The two numerical outcomes are sharp even in the presence of ties
among the heaviest roots. -/
theorem unique_of_miss (W : (Fin G.nE → ℕ) → ℕ) (exactW : ExactValue G W)
    (c : Fin G.nE → ℕ) (nd : NoDirect c) (conn : Connected c) (none : Absent c)
    (core : ∀ f ∈ minimizers G c, ∀ v, CutParity.Ordinary G v → CoreSite (f.val v))
    (a₀ : Fin n) (b₀ : Fin m) (miss : MidpointQuery.accepts G c a₀ b₀ (W c) = false) :
    minimizers G c = {SaturatedCenter.pin G} := by
  classical
  have unique (f : Pinned G) (hf : f ∈ minimizers G c) : f = SaturatedCenter.pin G := by
    apply pin_ext
    intro v hv
    rw [SaturatedCenter.pin_ordinary hv]
    have const (w) (hw : CutParity.Ordinary G w) : f.val w = f.val v := by
      obtain ⟨walk,path,inside⟩ := conn w v hw hv
      exact constant_of_walk c f hf walk path fun e he =>
        none e (inside e he).1 (inside e he).2.1 (inside e he).2.2
    cases lab : f.val v with
    | center => rfl
    | left i => have h := core f hf v hv; rw [lab] at h; cases h
    | right j => have h := core f hf v hv; rw [lab] at h; cases h
    | midpoint a b =>
      have mid : f = MidpointQuery.label G a b := pin_ext fun w hw =>
        ((const w hw).trans lab).trans (MidpointQuery.label_ordinary a b w hw).symm
      have hit := (MidpointQuery.accepts_iff W exactW c nd a₀ b₀).mpr ⟨a,b,mid ▸ hf⟩
      simp_all
  obtain ⟨f,hf,_⟩ := exactW c
  ext g
  rw [Finset.mem_singleton]
  exact ⟨unique g, fun eq => eq ▸ unique f hf ▸ hf⟩

/-- Consume the empty list returned by the physical scan. A successful
midpoint test enables the square solver. Otherwise the ordinary vertices
have a unique optimal label, and every optimal stock meets the terminal
degree constraints needed by the ensuing center/bridge routine. -/
theorem dispatch (W : (Fin G.nE → ℕ) → ℕ) (exactW : ExactValue G W)
    (c : Fin G.nE → ℕ) (nd : NoDirect c) (conn : Connected c)
    (empty : PositiveSweep.Correct c (.frozen []))
    (core : ∀ f ∈ minimizers G c, ∀ v, CutParity.Ordinary G v → CoreSite (f.val v))
    (a₀ : Fin n) (b₀ : Fin m) (dual : PinnedDuality G) :
    if MidpointQuery.accepts G c a₀ b₀ (W c) then
      let tag := MidpointQuery.bankTag G c a₀ b₀
      ∀ H : Stock (Pooling.network G tag), Optimal (Pooling.network G tag) c H →
        ∃ F : Stock G, Optimal G c F ∧ value F = value H ∧
          (∀ e, load F e = load H e) ∧ ∀ k, OnGrid k H → OnGrid k F
    else minimizers G c = {SaturatedCenter.pin G} ∧
      ∀ F : Stock G, Optimal G c F → SaturatedPairing G c F := by
  split
  next hit => exact MidpointQuery.lift_pooled_optimum W exactW c nd a₀ b₀ hit dual
  next no =>
    have absent : Absent c := by
      intro e pos u v
      by_contra nz
      have inside := (empty.1 e).2 ⟨⟨u,v⟩,pos,Nat.pos_of_ne_zero nz⟩
      contradiction
    have single := unique_of_miss W exactW c nd conn absent core a₀ b₀ (by simpa using no)
    refine ⟨single, fun F opt => (ceiling_iff_saturated opt.1).mp ?_⟩
    have mem : SaturatedCenter.pin G ∈ minimizers G c := by rw [single]; simp
    exact (tight_at_minimizer c dual opt mem).trans
      (center_cost c nd _ (fun _ => SaturatedCenter.pin_ordinary))

end Multiflow.DoubleClique.Island.CenterDecision

import Multiflow.Results.Fractionality.DoubleCliqueScaling

/-! Simultaneous strict slack at the same optimum.  In the free-metric island
proof the selected edges are those with zero length in all optimal potentials.
The witness that any one of these edges can be left slack may initially
depend on the edge. -/
namespace Multiflow.DoubleClique

variable {n m : ℕ} {G : Network n m}

private noncomputable def midpointStock (F H : Stock G) : Stock G :=
  scale (1/2) F ++ scale (1/2) H

private theorem midpoint_load (F H : Stock G) (e : Fin G.nE) :
    load (midpointStock F H) e = (1/2) * load F e + (1/2) * load H e := by
  have app (U V : Stock G) : load (U ++ V) e = load U e + load V e := by
    simp [load]
  rw [midpointStock, app, load_scale, load_scale]

private theorem midpoint_value (F H : Stock G) :
    value (midpointStock F H) = (1/2) * value F + (1/2) * value H := by
  have app (U V : Stock G) : value (U ++ V) = value U + value V := by simp [value]
  rw [midpointStock, app, value_scale, value_scale]

private theorem midpoint_optimal {c : Fin G.nE → ℕ} {F H : Stock G}
    (hF : Optimal G c F) (hH : Optimal G c H) : Optimal G c (midpointStock F H) := by
  have nonneg {U : Stock G} (hu : Feasible G c U) :
      ∀ p ∈ scale (1/2) U, 0 ≤ p.2 := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact mul_nonneg (by norm_num) (hu.1 q hq)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact nonneg hF.1 p hp
    · exact nonneg hH.1 p hp
  · intro e
    rw [midpoint_load]
    linarith [hF.1.2 e, hH.1.2 e]
  · intro U hu
    rw [midpoint_value]
    linarith [hF.2 U hu, hH.2 U hu]

/-- Every edge in a finite set can be made strictly slack *simultaneously*.
No assumption about a common support, common potential or rationality of the
original individual witnesses is needed. -/
theorem exists_optimal_simultaneously_slack (c : Fin G.nE → ℕ)
    (base : ∃ F, Optimal G c F) (S : Finset (Fin G.nE))
    (each : ∀ e ∈ S, ∃ F, Optimal G c F ∧ load F e < (c e : ℝ)) :
    ∃ F, Optimal G c F ∧ ∀ e ∈ S, load F e < (c e : ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨F,hF⟩ := base
    exact ⟨F,hF,by simp⟩
  | @insert e S _ ih =>
    obtain ⟨F,hF,strict⟩ := ih (fun j hj => each j (Finset.mem_insert_of_mem hj))
    obtain ⟨H,hH,he⟩ := each e (Finset.mem_insert_self _ _)
    refine ⟨midpointStock F H, midpoint_optimal hF hH, ?_⟩
    intro j hj
    rw [midpoint_load]
    rcases Finset.mem_insert.mp hj with rfl | hj
    · linarith [hF.1.2 j]
    · linarith [strict j hj, hH.1.2 j]

end Multiflow.DoubleClique

import Multiflow.Algorithm.FlowAssembly.DoubleCliqueSwitchIndex
import Multiflow.Algorithm.PathRecovery.DoubleCliqueLastExit
import Multiflow.Optimization.SupportReduction.DoubleCliqueRawPaths
import Multiflow.Existence.Splitting.DoubleCliqueFourValentTransport

/-! Only ordinary vertices are expanded into switches. Thus a path never
acquires an interior terminal when switch edges are contracted. Erasing
closed excursions gives one original route with the same endpoints. -/
namespace Multiflow.DoubleClique.FourValent

open GeneratorAssembly
open private dropLast_sublist from Multiflow.Existence.Reassembly.DoubleCliqueSewnRoutes

variable {n m k : ℕ} {G H : Network n m} {c : Fin G.nE → ℕ} {d : Fin H.nE → ℕ}

namespace Wiring
variable (D : Wiring G H c d)

def TerminalFibers : Prop :=
  ∀ (v : Fin H.nV) (s : Terminal n m), D.down v = G.terminal s → v = H.terminal s

variable (R : D.Decoder) (one : D.TerminalFibers)

include one in
/-- The surviving arrivals before the destination come from interior
arrivals of the child route. Their images are ordinary by singleton fibers. -/
private theorem proper (q : Route H) :
    ∀ v ∈ ((D.downSteps R q.steps).map Prod.snd).dropLast, ∀ s, v ≠ G.terminal s := by
  intro v hv s equal
  have sub := dropLast_sublist (D.downSteps_vertices R q.steps)
  have mem := sub.subset hv
  change v ∈ (q.steps.map (fun z => D.down z.2)).dropLast at mem
  rw [show q.steps.map (fun z => D.down z.2) = (q.steps.map Prod.snd).map D.down by
    simp only [List.map_map,Function.comp_def],← List.map_dropLast] at mem
  obtain ⟨u,inside,hu⟩ := List.mem_map.mp mem
  exact q.interior u inside s (one u s (hu.trans equal))

private def eraseDown (q : Route H) :=
  Sewing.lastExitRoute q.distinct (D.downSteps R q.steps)
    (by simpa only [D.pin] using D.downSteps_walk R q.walksTo) (proper D R one q)

def readSingle (q : Route H) : Route G := (eraseDown D R one q).val

theorem readSingle_src (q : Route H) : (D.readSingle R one q).src = q.src :=
  (eraseDown D R one q).property.1

theorem readSingle_dst (q : Route H) : (D.readSingle R one q).dst = q.dst :=
  (eraseDown D R one q).property.2.1

/-- Identifiers of external edges in the output occur in the child route
in the same order. This distinguishes parallel edges. -/
theorem readSingle_edges (q : Route H) :
    ((D.readSingle R one q).steps.map (fun z => D.external z.1)).Sublist (q.steps.map Prod.fst) :=
  ((eraseDown D R one q).property.2.2.map _).trans (D.downSteps_edges R q.steps)

theorem readSingle_length (q : Route H) : (D.readSingle R one q).steps.length ≤ q.steps.length := by
  simpa only [List.length_map] using (D.readSingle_edges R one q).length_le

/-- Keep the input row order and multiplicities while projecting each
individual path. No comparison of weights or LP queries is needed. -/
def readCounts (rows : Counts H) : Counts G := rows.map fun z => (D.readSingle R one z.1,z.2)

theorem readCounts_reward (rows : Counts H) :
    RawPaths.rewardUnits (D.readCounts R one rows) = RawPaths.rewardUnits rows := by
  simp only [RawPaths.rewardUnits,readCounts,List.map_map,Function.comp_def,readSingle_src,readSingle_dst]

theorem readCounts_load (rows : Counts H) (e : Fin G.nE) :
    RawPaths.loadUnits (D.readCounts R one rows) e ≤ RawPaths.loadUnits rows (D.external e) := by
  simp only [RawPaths.loadUnits,readCounts,List.map_map,Function.comp_def]
  apply List.sum_le_sum
  intro z _
  by_cases used : (D.readSingle R one z.1).uses e = true
  · obtain ⟨x,hx,he⟩ := List.mem_map.mp (List.contains_iff_mem.mp used)
    have orig : D.external e ∈ z.1.steps.map Prod.fst :=
      (D.readSingle_edges R one z.1).subset (List.mem_map.mpr ⟨x,hx,congrArg D.external he⟩)
    have hit : z.1.uses (D.external e) = true := List.contains_iff_mem.mpr orig
    simp [used,hit]
  · simp [used]

theorem readCounts_opt (rows : Counts H) (opt : Optimal H d (interpret k rows)) :
    Optimal G c (interpret k (D.readCounts R one rows)) := by
  have eq : value (interpret k (D.readCounts R one rows)) = value (interpret k rows) := by
    rw [RawPaths.value_interpret,RawPaths.value_interpret,readCounts_reward]
  refine ⟨⟨nonneg_interpret _ _,fun e => ?_⟩,?_⟩
  · have bound := opt.1.2 (D.external e)
    rw [RawPaths.load_interpret,D.external_cap] at bound
    rw [RawPaths.load_interpret]
    exact (div_le_div_of_nonneg_right (by exact_mod_cast D.readCounts_load R one rows e)
      (Nat.cast_nonneg k)).trans bound
  · intro F feasible
    obtain ⟨J,hJ,up,_⟩ := D.lift_stock F feasible
    exact up.trans ((opt.2 J hJ).trans_eq eq.symm)

end Wiring

/-- All new vertices belong to switches centered at ordinary vertices.
Consequently the only child vertex projecting to terminal s is s itself. -/
theorem switch_terminal_fibers (G : Network n m) (he : InnerEuler G (fun _ => 1)) :
    (wiring G he).TerminalFibers := by
  intro v s h
  obtain ⟨x,rfl⟩ := (vnum G).surjective v
  change down G ((vnum G).symm ((vnum G) x)) = G.terminal s at h
  rw [Equiv.symm_apply_apply] at h
  cases x with
  | inl u => exact congrArg (vnum G) (congrArg Sum.inl h)
  | inr y =>
    obtain ⟨o,i⟩ := y
    exact ((of_decide_eq_true o.property) s h).elim

end Multiflow.DoubleClique.FourValent

import Multiflow.Existence.Splitting.DoubleCliqueFourValent
import Multiflow.Optimization.SupportReduction.DoubleCliqueRawPaths

/-! Every added padding edge is a loop, and a simple route cannot traverse it.
Read the original edge IDs in order. The projected rows have precisely the
same terminal labels, vertex sequences, edge numbers and multiplicities. -/
namespace Multiflow.DoubleClique.FourValent.PadRead
open GeneratorAssembly
variable {n m k : ℕ} (H : Network n m)

private def putBack (z : Fin H.nE × Fin H.nV) : Fin (Pad.graph H).nE × Fin H.nV :=
  (Pad.num H (.inl z.1), z.2)

private def readSteps (xs : List (Fin (Pad.graph H).nE × Fin H.nV)) :
    List (Fin H.nE × Fin H.nV) :=
  xs.filterMap fun z => if h : z.1.val < H.nE then some (⟨z.1.val,h⟩,z.2) else none

private theorem read_correct {u v : Fin H.nV} {xs : List (Fin (Pad.graph H).nE × Fin H.nV)}
    (walk : (Pad.graph H).WalksTo u xs v) (simple : (u :: xs.map Prod.snd).Nodup) :
    H.WalksTo u (readSteps H xs) v ∧ (readSteps H xs).map (putBack H) = xs := by
  induction xs generalizing u with
  | nil => exact ⟨walk,rfl⟩
  | cons z zs ih =>
    rcases z with ⟨f,w⟩
    obtain ⟨edge,rest⟩ := walk
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp simple
    have avoid : u ≠ w := by
      intro eq
      exact fresh (eq ▸ List.mem_cons_self)
    have next := ih rest nd
    obtain ⟨j,rfl⟩ := (Pad.num H).surjective f
    cases j with
    | inr s =>
      have adj : (s.1,s.1) = (u,w) ∨ (s.1,s.1) = (w,u) := by
        simpa only [Network.Joins,Pad.graph,Equiv.symm_apply_apply] using edge
      rcases adj with h|h <;> cases h <;> exact False.elim (avoid rfl)
    | inl e =>
      have adj : H.Joins e u w := by simpa only [Network.Joins,Pad.graph,Equiv.symm_apply_apply] using edge
      have read : readSteps H ((Pad.num H (.inl e),w)::zs) = (e,w)::readSteps H zs := by
        simp [readSteps,e.isLt]
      rw [read]
      exact ⟨⟨adj,next.1⟩,by simp only [List.map_cons,next.2,putBack]⟩

/-- Remove the padding layer in one traversal of the step list. -/
def route (p : Route (Pad.graph H)) : Route H :=
  let h := read_correct H p.walksTo p.simple
  have vs : (readSteps H p.steps).map Prod.snd = p.steps.map Prod.snd := by
    simpa [List.map_map,Function.comp_def,putBack] using congrArg (List.map Prod.snd) h.2
  ⟨p.src,p.dst,p.distinct,readSteps H p.steps,h.1,vs ▸ p.simple,vs ▸ p.interior⟩

theorem route_steps (p : Route (Pad.graph H)) :
    (route H p).steps.map (fun z => (Pad.num H (.inl z.1),z.2)) = p.steps :=
  (read_correct H p.walksTo p.simple).2

theorem uses (p : Route (Pad.graph H)) (e : Fin H.nE) :
    (route H p).uses e = p.uses (Pad.num H (.inl e)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Route.uses,List.contains_iff_mem,← route_steps H p,List.map_map,List.mem_map,
    Function.comp_apply, (Pad.num H).injective.eq_iff, Sum.inl.injEq]

def counts (ps : Counts (Pad.graph H)) : Counts H := ps.map fun z => (route H z.1,z.2)

theorem render_eq (ps : Counts (Pad.graph H)) :
    (counts H ps).map RawPaths.render = ps.map RawPaths.render := by
  simp only [counts,List.map_map]
  apply List.map_congr_left
  rintro ⟨p,w⟩ _
  apply RawPaths.Record.ext <;> try rfl
  exact (by simpa [List.map_map,Function.comp_def] using
    congrArg (List.map (fun z => z.1.val)) (route_steps H p))

theorem load_eq (ps : Counts (Pad.graph H)) (e : Fin H.nE) :
    RawPaths.loadUnits (counts H ps) e = RawPaths.loadUnits ps (Pad.num H (.inl e)) := by
  simp [RawPaths.loadUnits,counts,List.map_map,Function.comp_def,uses]

theorem reward_eq (ps : Counts (Pad.graph H)) :
    RawPaths.rewardUnits (counts H ps) = RawPaths.rewardUnits ps := by
  simp [RawPaths.rewardUnits,counts,List.map_map,Function.comp_def,route]

theorem optimal (ps : Counts (Pad.graph H))
    (h : Optimal (Pad.graph H) (Pad.cap H) (interpret k ps)) :
    Optimal H (fun _ => 1) (interpret k (counts H ps)) := by
  have same : value (interpret k (counts H ps)) = value (interpret k ps) := by
    rw [RawPaths.value_interpret,RawPaths.value_interpret,reward_eq]
  refine ⟨⟨nonneg_interpret _ _,fun e => ?_⟩,?_⟩
  · have bound := h.1.2 (Pad.num H (.inl e))
    rw [RawPaths.load_interpret] at bound ⊢
    simpa only [load_eq,Pad.cap,Equiv.symm_apply_apply] using bound
  · intro F ok
    obtain ⟨J,valid,gain,_⟩ := (Pad.wiring H).lift_stock F ok
    exact (gain.trans (h.2 J valid)).trans_eq same.symm

end Multiflow.DoubleClique.FourValent.PadRead

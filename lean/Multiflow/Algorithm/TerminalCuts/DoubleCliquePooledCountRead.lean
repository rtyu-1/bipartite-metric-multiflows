import Multiflow.Algorithm.TerminalCuts.DoubleCliquePooledRoutes
import Multiflow.Optimization.SupportReduction.DoubleCliqueRawPaths

/-! Read a pooled path against the original physical graph. Only the two
ends of its first edge can be its source. The ordered edge IDs determine
the rest of each attempted walk, even in the presence of parallel edges. -/
namespace Multiflow.DoubleClique.Pooling
open GeneratorAssembly RawPaths
open private trace Trace.finish trace_walk from Multiflow.Optimization.SupportReduction.DoubleCliqueRawPaths
variable {n m p q : ℕ} (G : Network n m) (tag : Terminal n m → Terminal p q)

private abbrev Fits (r : Route (network G tag)) (s : Route G) :=
  tag s.src = r.src ∧ tag s.dst = r.dst ∧ s.steps.map Prod.fst = r.steps.map Prod.fst

private def starts : List (Fin G.nE) → List (Fin G.nV)
  | [] => []
  | e :: _ => [(G.edge e).1, (G.edge e).2]

private theorem source_mem (s : Route G) :
    G.terminal s.src ∈ starts G (s.steps.map Prod.fst) := by
  have w := s.walksTo
  cases h : s.steps with
  | nil =>
    rw [h] at w
    exact (s.distinct (G.terminal_injective w)).elim
  | cons x xs =>
    rw [h] at w
    rcases w.1 with eq | eq <;> simp [starts,eq]

private def trialRow (r : Route (network G tag)) (row : RawPaths.Record) :
    Option {s : Route G // Fits G tag r s} := do
  let out ← RawPaths.read G row
  if fit : Fits G tag r out.val.1 then return ⟨out.val.1,fit⟩ else none

private def trialIds (r : Route (network G tag)) (u : Fin G.nV) (ids : List Nat) :
    Option {s : Route G // Fits G tag r s} := do
  let path ← trace G u ids
  trialRow G tag r ⟨u.val,(Trace.finish path).val,1,ids⟩

private def trial (r : Route (network G tag)) (u : Fin G.nV) :=
  trialIds G tag r u (r.steps.map fun x => x.1.val)

private theorem trial_complete (r : Route (network G tag)) (s : Route G) (fit : Fits G tag r s) :
    (trial G tag r (G.terminal s.src)).isSome := by
  have ids : (r.steps.map fun x => x.1.val) = s.steps.map fun x => x.1.val := by
    simpa [List.map_map,Function.comp_def] using congrArg (List.map Fin.val) fit.2.2.symm
  obtain ⟨path,run,_,fin⟩ := trace_walk G _ _ _ s.walksTo
  have parse := RawPaths.parse_singleton_render s 1 (by decide)
  cases rd : RawPaths.read G (RawPaths.render (s,1)) with
  | none => simp [RawPaths.parse,rd] at parse
  | some out =>
    have same : out.val = (s,1) := by simpa [RawPaths.parse,rd] using parse
    unfold trial
    rw [ids]
    simp only [trialIds,run,bind,Option.bind]
    rw [fin]
    change (trialRow G tag r (RawPaths.render (s,1))).isSome
    simp only [trialRow,rd,bind,Option.bind,same,dif_pos fit,pure,Option.isSome_some]

/-- Reconstruct the original terminals and the complete physical walk of a
pooled route. This search has at most two candidate orientations. -/
def readRoute (r : Route (network G tag)) : {s : Route G // Fits G tag r s} :=
  ((starts G (r.steps.map Prod.fst)).findSome? (trial G tag r)).get (by
    obtain ⟨s,src,dst,ids⟩ := lift_ordered_route G tag r
    exact List.findSome?_isSome_iff.mpr
      ⟨G.terminal s.src,ids ▸ source_mem G s,trial_complete G tag r s ⟨src,dst,ids⟩⟩)

theorem readRoute_uses (r : Route (network G tag)) (e : Fin G.nE) :
    (readRoute G tag r).val.uses e = r.uses e :=
  congrArg (fun es : List (Fin G.nE) => es.contains e) (readRoute G tag r).property.2.2

end Multiflow.DoubleClique.Pooling

import Multiflow.Algorithm.TightEdges.DoubleCliqueFrozenPortLookup
import Multiflow.Optimization.Rounding.DoubleCliqueGridEncoding

/-! A family of accepted local path certificates determines the original
grid stock: expand the given counts, pair the unique end of each color at
each physical sleeve, and sew. Serialize those particular journeys using
the dual prices already checked for the parent value query. -/
namespace Multiflow.DoubleClique.Island.Frozen

open CutParity CutParity.Recovery LocalStocks GeneratorAssembly EdgePriceQuery
variable {n m : ℕ} (B : Instance n m) (dual : PinnedDuality B.G) {fallback : Terminal n m}
variable (T : (U : Component B.G B.c) → Block B U fallback)
variable (localReport : (U : Component B.G B.c) → Report (T U).graph)
variable (accepted : ∀ U, (localReport U).check (T U).caps = true)

private noncomputable def packetReport : Packets B := by
  let ps := fun U => (localReport U).counts
  let D := records B T ps
  have valid := records_valid B T ps dual (fun U => ((localReport U).accepted (T U).caps (accepted U)).2)
  exact ⟨D,fun i _ => valid.2.2 i,valid.1,valid.2.1⟩

/-- The result uses exactly the submitted local unit lists; per-port
lookup on them is certified by `lookup_mate`. -/
noncomputable def joinReports : Stock B.G :=
  let p := packetReport B dual T localReport accepted
  sew B dual p.D p.classes p.atoms p.sat

theorem joinReports_correct (nd : NoSleeves.NoDirect B.c) :
    Optimal B.G B.c (joinReports B dual T localReport accepted) ∧
    OnGrid 2 (joinReports B dual T localReport accepted) :=
  let p := packetReport B dual T localReport accepted
  sew_correct B dual p.D p.classes p.atoms p.sat nd

noncomputable def parentRows : List RawPaths.Record :=
  let F := joinReports B dual T localReport accepted
  (RawPaths.positiveCounts (RawPaths.stockCounts 2 F)).map RawPaths.render

/-- The original solver's checker accepts the newly sewn rows at
denominator two, using the lengths in the parent objective query. -/
theorem parentRows_check (nd : NoSleeves.NoDirect B.c) (answer : Answer B.G)
    (ok : answer.check B.c = true) :
    OutputCheck.check B.G B.c 2 (parentRows B dual T localReport accepted) answer.dualDen answer.lengths = true := by
  obtain ⟨opt,grid⟩ := joinReports_correct B dual T localReport accepted nd
  apply RawPaths.check_counts (by decide) _ _ answer ok
  rwa [RawPaths.interpret_stockCounts (by decide) _ grid]

end Multiflow.DoubleClique.Island.Frozen

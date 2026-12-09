import Multiflow.Center.AdjacentVertices.DoubleStarPatternsOrbit
import Multiflow.Center.AdjacentVertices.SectionSevenSplit
import Lean

/-! In Lemma C.6 the adjacent vertex has one or two terminal edges.
Audit both adjacent-star certificates and the Section 7 value-preserving split in the input graph. -/
open Lean Elab Command Multiflow.DoubleClique in
run_cmd do
  let roots := [
    ``DoubleStarPatterns.cover_one, ``DoubleStarPatterns.cover_two,
    ``DoubleStarPatterns.representatives_length, ``DoubleStarPatterns.representatives_nodup,
    ``DoubleStarPatterns.key_unique, ``DoubleStarPatterns.representative_spec, ``DoubleStarPatterns.census,
    ``DoubleStar.Certificate.sound, ``DoubleStar.certificate_size,
    ``DoubleStar.certified_exclusion, ``DoubleStar.exclude_one, ``DoubleStar.exclude_two,
    ``DoubleStarExterior.oneOneLaws, ``DoubleStarExterior.oneTwoLaws,
    ``NaturalArmWitnesses.opposite_at_internal_edge, ``NaturalArmWitnesses.adjacent_stars,
    ``Island.CenterCase.no_single_arm, ``Island.CenterCase.two_terminal_arms,
    ``Island.CenterCase.sectionSeven_paired_optimum, ``Island.exists_value_preserving_split]
  let (_, audit) := ((roots.forM CollectAxioms.collect).run (← getEnv)).run {}
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let unexpected := audit.axioms.filter fun ax => !(allowed.contains ax)
  unless unexpected.isEmpty do
    throwError "Unexpected axioms in the adjacent-star proof: {unexpected}"
  logInfo m!"Audited {roots.length} adjacent-star declarations: {audit.axioms.qsort Name.lt}"

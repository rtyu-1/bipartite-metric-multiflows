# Verifying the Formalization in Lean

[简体中文](VERIFY.zh-CN.md) · [Reading the main theorem](MAIN_THEOREM.md) · [Paper results and Lean statements](PAPER_TO_LEAN.md)

This guide explains how to verify the Lean 4 formalization in this repository, covering:

- the weighted fractionality classification of Theorem 3.1 and Table 1 for all nonempty terminal groups (`Multiflow.DoubleClique.exact_spectrum`);
- the exact fractionality and constructive solver for prescribed demands on $K_3+K_3$ (`fixed_triangle_exact` and `RoundedFixedTriangle`);
- the correctness, strongly polynomial arithmetic count, and polynomial bit-length bounds of the rounded solvers; and
- the kernel-checked enumeration of all $366$ cases for two adjacent inner vertices in Lemma C.6.

You can inspect the automated verification logs directly on GitHub or build and query every declaration locally. [Theorem 3.1 and Table 1](../paper/pdf/multiflow-en.pdf#page=6) · [Main theorem in Lean](../lean/Multiflow/Results/Fractionality/DoubleCliqueExact.lean#L11)

## Inspect the GitHub Actions report

In the repository’s **Actions** tab, select a successful **Lean paper release** run for the revision you want to check and download the artifact whose name starts with `lean-release-`. Its `commit.txt` gives the Git commit. In `verification.log`, search for `Multiflow.DoubleClique.exact_spectrum:` to see which axioms its proof uses. The first local Lean example below also prints the theorem’s statement. [Paper results and Lean statements](PAPER_TO_LEAN.md) · [Verification workflow](../.github/workflows/lean-release.yml)

## Build the project locally

Install Git and elan, then run the commands below from the repository root. Elan selects the pinned Lean 4.19.0 toolchain. The first command downloads the mathlib build cache. The second builds the main theorems, Lemma C.6, the solvers and their bit-length proofs, and runs the axiom and compiled-call checks. [Install elan](https://lean-lang.org/install/) · [Lean version](../lean-toolchain) · [Pinned dependencies](../lake-manifest.json)

```sh
lake exe cache get
lake build
```

## Query the main theorems and axioms in Lean

After building, run the examples from the repository root. `lake env` gives Lean access to this project and its dependencies. Between the two `LEAN` markers, `import` loads a module, `#check` shows a theorem’s hypotheses and conclusion, and `#print axioms` lists the axioms used by a proof.

```sh
lake env lean --stdin <<'LEAN'
import PaperClaims

#check Multiflow.DoubleClique.exact_spectrum
#print axioms Multiflow.DoubleClique.exact_spectrum
#check Multiflow.DoubleClique.fixed_triangle_exact
#check Multiflow.DoubleClique.AlgorithmFinal.generalStrongReport_spec
#check Multiflow.DoubleClique.AlgorithmFinal.generalStrongReport_isBigO
LEAN
```

In `exact_spectrum`, `n` and `m` are the terminal group sizes $p$ and $q$. Whenever both groups have at least three terminals, `denominators n m` evaluates to `(2, 4)`, and the two `IsLeast` clauses in `ExactSpectrum` state that $2$ and $4$ are the smallest positive denominators working uniformly for inner Eulerian and arbitrary integer capacities, respectively. The remaining three `#check` commands display the exact fractionality for prescribed demands on $K_3+K_3$, the optimality and operation count of the general-capacity algorithm, and its asymptotic bound. [Denominator definitions](../lean/Multiflow/Results/Fractionality/DoubleCliqueSpectrum.lean#L10-L15)

`PaperClaims` checks selected public declarations individually, then collects the axioms used by the project theorems and axioms imported at that entry. It allows `propext`, `Classical.choice`, and `Quot.sound`. Explicit hypotheses, such as the implication from Hirai’s Theorem 7.5(1) used in Corollary 3.3, appear in the type printed by `#check`. [Axiom audit](../lean/PaperClaims.lean) · [Scope of Corollary 3.3](PAPER_TO_LEAN.md)

## Query the constructed flows, operation counts, and bit lengths

To inspect Theorem 3.4 and the constructive six-demand solver for $K_3+K_3$, run the command below after a full build. The `open Multiflow.DoubleClique` line omits the shared namespace prefix. The first two theorems give the weighted solver’s optimality, path count, operation bound, and intermediate bit lengths for a single run; the last three give the feasibility decision, operation count including path recovery, and bound on all intermediate bit lengths for six prescribed demands. [Weighted output certificate](../lean/RoundedSharpWork.lean#L147) · [Six-demand bit-length theorem](../lean/RoundedFixedTriangleExecution.lean#L105)

```sh
lake env lean --stdin <<'LEAN'
import RoundedPaperAlgorithm
import RoundedFixedTriangleExecution
open Multiflow.DoubleClique

#check RoundedSharpWork.both
#check RoundedPaperAlgorithm.both
#check RoundedFixedTriangle.rational_iff
#check RoundedFixedTriangle.rational_isBigO
#check RoundedFixedTriangleExecution.original
LEAN
```

The Lean theorems above bound the number of arithmetic operations and the bit lengths of the intermediate values in the algorithm. A separate check follows named calls in the compiler’s intermediate representation (IR). If it finds a path from a solver entry to a listed rational operation that bypasses the routines covered by the analysis, the build reports that path. When a function is passed as an argument, its target at run time can be missing from the call graph. The checks therefore inspect specific callbacks at their own entries. [Compiled calls](../lean/RoundedBitCoverage.lean#L4-L13) · [Callback checks](../lean/RoundedSharpCoverage.lean#L7-L9)

## Query the enumeration for adjacent inner vertices in Lemma C.6

After a full build, run the command below from the repository root to inspect Lemma C.6. The first theorem verifies the six counts in the manuscript table ($333$ cases when the adjacent nonterminal has one terminal edge and $33$ when it has two); the second confirms by kernel computation that every representative yields a contradiction; and the third lifts that finite refutation to an internal edge of the original graph. [C.6 audit entry](../lean/CheckDoubleStar.lean) · [Pattern counts](../lean/Multiflow/Center/AdjacentVertices/DoubleStarPatternsCensus.lean) · [Local proof on the original graph](../lean/Multiflow/Center/AdjacentVertices/DoubleStarPhysicalExclusion.lean)

```sh
lake env lean --stdin <<'LEAN'
import DoubleStarPhysical
import Multiflow.Center.AdjacentVertices.DoubleStarPhysicalExclusion
open Multiflow.DoubleClique

#check DoubleStarPatterns.census
#check DoubleStar.certified_exclusion
#check Island.DoubleStar.adjacent_star_comparison
#print axioms Island.DoubleStar.adjacent_star_comparison
LEAN
```

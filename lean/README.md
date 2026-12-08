# The Lean 4 Formalization Project

[简体中文](README.zh-CN.md) · [Repository home](../README.md)

This directory contains the Lean 4 source files formalizing the paper’s main theorems and supporting lemmas. The quickest entry point for auditing what has been proved is the top-level declaration `exact_spectrum`, which gives the fractionality of maximum multicommodity flow weighted by $d_{K_{p,q}}$ for all nonempty terminal groups. The accompanying [main theorem walkthrough](../docs/MAIN_THEOREM.md) unpacks every definition down to the capacity and denominator constraints on each individual path. [Main theorem source](Multiflow/Results/Fractionality/DoubleCliqueExact.lean#L11)

## Find the proofs by topic

Use `import Multiflow` to load the main library. [PaperClaims.lean](PaperClaims.lean) brings the paper’s main results together and checks the axioms used in their proofs. The source directories below follow the mathematical topics of the paper.

| Source directory | What to look for |
| --- | --- |
| [Model](Multiflow/Model) | Networks, paths, multiflows and the dual description of the optimum. |
| [Existence](Multiflow/Existence) | Vertex splitting, decomposing the network and joining flows from its parts. |
| [Center](Multiflow/Center) | The bridgeless case when the unique optimal potential maps every inner vertex to the center. For Lemma C.6, see the [enumeration of 366 cases](CheckDoubleStar.lean) and the [comparison at two adjacent inner vertices](DoubleStarPhysical.lean#L132). [Section 7’s value-preserving split](Multiflow/Center/AdjacentVertices/SectionSevenSplit.lean#L157) follows by pairing the terminal edges. |
| [Results](Multiflow/Results) | The fractionality classification and [prescribed demands on the two triangles](Multiflow/Results/Fractionality/DoubleCliqueExact.lean#L47). In the unweighted problem, the [path-flow denominator bound](Multiflow/Results/Unweighted/DoubleCliqueHiraiSpectrum.lean#L8) assumes Hirai’s Theorem 7.5(1). The [optimal total flow bound](Multiflow/Results/Unweighted/DoubleCliqueUnweightedValueGrid.lean#L105) is unconditional. |
| [Algorithm](Multiflow/Algorithm) | Decomposing large capacities, solving the resulting subproblems and recovering paths in the original graph. |
| [Optimization](Multiflow/Optimization) | Computing optimal dual edge lengths, including the linear systems and rounding steps used in the computation. |
| [Complexity](Multiflow/Complexity) | Arithmetic operation counts and the bit lengths of intermediate values. The public statements for the solvers give their [weighted output](RoundedSharpWork.lean#L164) and [six-demand output](RoundedFixedTriangleRational.lean#L119). |

## Build the proofs

From the repository root, run the following commands to build the proofs and solvers and to check the axioms used by the public theorems. [Verification and example queries](../docs/VERIFY.md) · [Lemma index](../docs/LEMMA_INDEX.md)

```sh
lake exe cache get
lake build
```

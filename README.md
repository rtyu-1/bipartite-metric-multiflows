# Half-Integral Multiflows for Complete Bipartite Metrics

By Zongpeng Li and Sirui Liu

[简体中文](README.zh-CN.md) · [Hexagon 2612.04213v1](https://hexagonmath.org/2612.04213v1) · [Paper (PDF)](paper/pdf/multiflow-en.pdf) · [DOI: 10.5281/zenodo.24999431](https://doi.org/10.5281/zenodo.24999431)

The paper determines the fractionality of maximum multicommodity flow weighted by any complete bipartite metric $d_{K_{p,q}}$ and, as a consequence, settles Karzanov’s 1990 half-integrality conjecture for the demand graph $K_3+K_3$ (Problem 51 in Schrijver’s *Combinatorial Optimization*). This repository contains the paper and its Lean 4 formalization. [Introduction](paper/pdf/multiflow-en.pdf#page=1) · [Problem model](docs/MODEL.md)

## Background

Consider an undirected supply graph whose edges carry nonnegative integer capacities, together with a designated set of terminal vertices. In a multicommodity flow problem, multiple pairs of terminals route flow simultaneously along paths in the graph subject to the capacity of each edge. A continuous linear program allows every path to carry any nonnegative real flow. A fundamental question is how finely one unit of flow must be subdivided without losing optimality: for a given class of integer-capacity networks, its **fractionality** is the smallest positive integer $k$ such that **every instance** in the class admits an optimal flow in which **every path** carries an integer multiple of $1/k$.

The paper studies the setting where the terminals are partitioned into two nonempty groups of sizes $p$ and $q$. Any two distinct terminals may communicate, with weight $2$ per unit of flow between terminals in the same group and weight $1$ per unit between terminals in opposite groups. These weights coincide with the shortest-path distances in the complete bipartite graph $K_{p,q}$. The objective is to maximize the total weighted flow subject to the edge capacities.

## Main results

**Fractionality for complete bipartite metrics.** A network is **inner Eulerian** if the sum of capacities incident to every nonterminal vertex is even. When $p,q \ge 3$, Hirai previously proved upper bounds of $12$ under the inner Eulerian condition and $24$ for arbitrary integer capacities. This paper proves that every inner Eulerian instance admits a half-integral optimum. For arbitrary integer capacities, doubling all capacities and then halving the resulting flow gives a quarter-integral optimum. These upper bounds match the known lower bounds. Hirai’s six-leaf star gives the inner Eulerian lower bound of $2$. For general integer capacities, Hirai’s reduction transfers the lower bound of $4$ for prescribed demands on two disjoint triangles, recorded by Schrijver, to the weighted problem. Combining these results with the known cases for smaller groups yields a complete classification for all $p,q \ge 1$. [Theorem 3.1 and Table 1](paper/pdf/multiflow-en.pdf#page=6) · [Sources of the lower bounds, §8.1](paper/pdf/multiflow-en.pdf#page=28)

| Terminal group sizes, up to exchange | Fractionality under the inner Eulerian condition | Fractionality for arbitrary nonnegative integer capacities |
| --- | ---: | ---: |
| $(1,1)$ or $(1,2)$ | 1 | 1 |
| Other cases with $\min(p,q) \le 2$ | 1 | 2 |
| $p,q \ge 3$ | 2 | 4 |

**Prescribed demands on two disjoint triangles.** Assign a nonnegative integer demand to each of the six terminal pairs inside two disjoint triangles $K_3+K_3$, and ask whether all six demands can be satisfied simultaneously. By Hirai’s reduction, this feasibility question reduces to a single call to the weighted $K_{3,3}$ maximum multiflow algorithm. Consequently, every feasible instance admits a half-integral feasible flow whenever the sum of incident capacities and demands is even at every vertex (the **joint Eulerian condition**), and a quarter-integral feasible flow for arbitrary integer capacities and demands. Schrijver records the lower bound of $4$ for general integer data. Doubling the capacities and demands of the lower-bound instance gives the joint Eulerian lower bound of $2$. When feasible, the algorithm outputs at most $12m$ simple paths in the original graph, where $m$ is the number of supply edges. [Corollary 3.2](paper/pdf/multiflow-en.pdf#page=7) · [Six-demand solver in Lean](lean/RoundedFixedTriangleRational.lean#L119)

**Unweighted maximum multicommodity flow on $K_p+K_q$.** When only same-group terminal pairs may communicate and each unit of flow earns weight $1$, the fractionality for $p,q \ge 3$ is again $2$ under the inner Eulerian condition and $4$ for arbitrary integer capacities. Both lower bounds follow from Karzanov’s work. Lean verifies them on explicit instances and proves, for all nonempty group sizes, that the optimal **total** flow value is a multiple of $1/2$ and $1/4$, respectively. To obtain a single optimal flow whose **individual paths** meet these bounds, the paper invokes Hirai’s Theorem 7.5(1), which the Lean statement takes as an explicit hypothesis. [Corollary 3.3 and formal scope](docs/PAPER_TO_LEAN.md)

**Strongly polynomial algorithm.** For fixed $p,q \ge 3$, Hirai gave a strongly polynomial algorithm that constructs a $1/12$-integral optimum under the inner Eulerian condition. For all $p,q \ge 1$, this paper gives a deterministic strongly polynomial algorithm that computes an optimal flow with the denominator in Table 1, represented by at most $5m^2$ simple paths in the original graph, together with optimal dual edge lengths certifying optimality. On a graph with $n$ vertices and $m$ edges, the algorithm runs in $\widetilde O((2+n+m)^{9/2})$ arithmetic operations and comparisons, where $\widetilde O$ suppresses logarithmic factors, and every intermediate rational has bit length bounded by a polynomial in the input size. [Theorem 3.4](paper/pdf/multiflow-en.pdf#page=7) · [Rational bit lengths](docs/RATIONAL_BIT_LENGTH.md)

## Overview of the proof

Our proof starts with vertex splitting. In the reduced unit-capacity graph, each nonterminal (an inner vertex) has four incident edges. Pairing these edges and replacing each pair by a single edge removes the vertex. If any of the three pairings preserves the optimum, induction gives a half-integral optimum on the smaller graph, which lifts to the original graph. Thus, in a minimal counterexample, all three splits at every inner vertex must strictly decrease the optimum. We use this condition to determine how an optimal flow can pass through the graph.

First suppose that some internal edge (an edge joining two inner vertices) is saturated in every optimal flow. If an optimum uses this edge only for flow between terminals of one group, we can cut along it and apply induction. If no such edge admits this cut, we prove that every optimum sends exactly half a unit of flow for each group across every such edge. Thus, when we cut along these edges, we already know how much flow of each group must be rejoined at each cut. This lets us reduce each piece to the known case $\min(p,q)\le 2$ and rejoin the paths to obtain a half-integral optimum in the original graph.

Now suppose there is no such internal edge. After treating the case that reduces to $K_{2,2}$ and decomposing along bridges, it remains to consider the case in which the subgraph induced by the inner vertices is bridgeless. We return to vertex splitting and ask how much each of the three splits lowers the optimum. For any terminal metric with maximum reward $D$ per unit of flow, we prove that the three losses at an inner vertex with four unit-capacity edges sum to at most $2D$. Using the parity of the losses and comparing splits at adjacent vertices, we show that each inner vertex has two edges to distinct terminals in the same group. Joining these two edges at each inner vertex gives an integral optimum. Pairing them in a split at any one of these vertices therefore preserves the optimum, contradicting the strict loss of every split in a minimal counterexample. [Value-preserving split in Lean](lean/Multiflow/Center/AdjacentVertices/SectionSevenSplit.lean#L157)

Expanding binary capacities into unit edges can take exponential time. The algorithm therefore computes a fractional optimum and optimal dual lengths first, decomposes the capacities into at most $m$ subproblems sharing those dual lengths, each with an integer multiplicity. After setting aside integral path flows, it reduces each residual problem to a unit graph. The resulting flows and the reserved flows are combined with their multiplicities on the original graph. [Proof guide](docs/PROOF_GUIDE.md) · [Algorithm, Section 9](paper/pdf/multiflow-en.pdf#page=29)

## Reading guide

| Goal | Start here |
| --- | --- |
| Understand the problem from single-commodity max flow to two terminal groups | [Model and problem landscape](docs/MODEL.md) |
| Follow the intuition behind the half-integrality proof and algorithm | [Proof guide](docs/PROOF_GUIDE.md) |
| Read the main Lean theorem step by step with no prior Lean background | [Reading the main theorem](docs/MAIN_THEOREM.md) |
| Check how each paper result maps to Lean and see the Vanetik counterexample | [Paper results and Lean statements](docs/PAPER_TO_LEAN.md) |
| Look up every numbered lemma, theorem, and appendix result in order | [Lemma index](docs/LEMMA_INDEX.md) |
| Understand the rounded interior-point solver and polynomial bit-length proof | [Rational bit lengths](docs/RATIONAL_BIT_LENGTH.md) |
| Find the source for the main theorems, algorithms, and axiom checks | [Lean project](lean/README.md) |

## Build and verify

Install Git and elan, the Lean toolchain manager, then run the commands below from the repository root. The first downloads the mathlib build cache. The second builds the proofs and algorithms and checks the public theorems’ axiom dependencies and the algorithmic complexity bounds. [Install elan](https://lean-lang.org/install/) · [Verification guide](docs/VERIFY.md)

```sh
lake exe cache get
lake build
```

The Lean code and verification scripts are distributed under the MIT License. The authors reserve all rights in the paper and its figures. [License](LICENSE) · [Citation](CITATION.cff)

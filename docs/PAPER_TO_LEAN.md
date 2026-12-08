# Paper Results and Lean Statements

[简体中文](PAPER_TO_LEAN.zh-CN.md) · [Abstract](../paper/pdf/multiflow-en.pdf#page=1) · [Main results](../paper/pdf/multiflow-en.pdf#page=6) · [Reading the main theorem](MAIN_THEOREM.md) · [Lemma index](LEMMA_INDEX.md)

This guide maps the four main results in Section 3 of the paper to their Lean declarations, states explicitly where Lean proves a claim unconditionally versus where an external theorem is taken as a hypothesis, and summarizes the seven-edge counterexample to Vanetik’s Claim 3.2 from Appendix A. For problem definitions and background, see the [model guide](MODEL.md).

## Theorem 3.1 and Table 1: Complete bipartite metrics

In the maximum multicommodity flow problem weighted by $d_{K_{p,q}}$, the terminals form two nonempty groups of sizes $p$ and $q$, flow earns weight $2$ between distinct same-group terminals and weight $1$ across groups, and the objective is to maximize total weighted flow subject to integer edge capacities. For $p,q \ge 3$, Hirai previously established upper bounds of $12$ under the inner Eulerian condition and $24$ for arbitrary integer capacities. Theorem 3.1 lowers these upper bounds to $2$ and $4$. For the lower bound of $2$, Hirai’s unit-capacity star with six leaves has no integral optimum. For $4$, Hirai’s reduction carries the lower bound for prescribed demands on two triangles, recorded by Schrijver (p. 1275), over to the weighted problem. Adding isolated terminals extends both examples to all $p,q \ge 3$. Lean checks these lower bounds using the nine-edge tree illustrated in §8.1 and verifies the entire table for all $p,q \ge 1$. [Model and notation](MODEL.md) · [Fractionality definition in Lean](../lean/Multiflow/Results/Fractionality/DoubleCliqueSpectrum.lean) · [Classification theorem](../lean/Multiflow/Results/Fractionality/DoubleCliqueExact.lean) · [Sources of the lower bounds, §8.1](../paper/pdf/multiflow-en.pdf#page=28) · [Lower bounds in Lean](../lean/Multiflow/Results/Fractionality/DoubleCliqueSharpness.lean)

| Terminal group sizes, up to exchange | Fractionality under the inner Eulerian condition | Fractionality for arbitrary nonnegative integer capacities |
| --- | ---: | ---: |
| $(1,1)$ or $(1,2)$ | 1 | 1 |
| Other cases with $\min(p,q) \le 2$ | 1 | 2 |
| $p,q \ge 3$ | 2 | 4 |

## Corollary 3.2: Prescribed demands on $K_3+K_3$

In the feasibility problem for two disjoint triangles $K_3+K_3$, each of the six same-group terminal pairs is given a nonnegative integer demand and we ask whether all six demands can be met simultaneously. Hirai’s reduction transforms this question into a single weighted $d_{K_{3,3}}$ maximization problem. Lean proves that whenever the six demands are fractionally feasible, any denominator guaranteed for the weighted optimum yields a feasible flow with the same denominator in the original graph. Under the **joint Eulerian condition** (where incident capacities plus incident demands sum to an even number at every vertex), half-integral flows therefore suffice; for arbitrary integer capacities and demands, quarter-integral flows suffice.

For sharpness, the paper cites the lower bound recorded by Schrijver, while Lean gives an independent proof using an explicit instance built from four trees. The half-integrality result settles Karzanov’s 1990 conjecture (Schrijver’s Problem 51) and completes the fractionality classification for all fixed demand graphs. [Fixed-demand reduction](../lean/Multiflow/Results/FixedDemands/DoubleCliqueTriangle.lean) · [Exact fractionality for $K_3+K_3$](../lean/Multiflow/Results/FixedDemands/DoubleTriangleExactSpectrum.lean) · [Lower bound in Lean](../lean/Multiflow/Results/FixedDemands/DoubleTriangleLower.lean#L74)

Algorithmically, all six demands are resolved by a single weighted call. When feasible, the rounded solver returns at most $12m$ simple paths in the original graph with rational flows meeting every demand and obeying every edge capacity, with half-integral path flows under the joint Euler condition and quarter-integral path flows in general. With indexed graph access, total arithmetic operations including path recovery and decoding are $O((m+1)^{9/2}(2+\log_2(m+1))^{13})$, and one polynomial in the graph dimensions and capacity/demand bit lengths bounds all intermediate and output bit widths. [Solver and rational output](../lean/RoundedFixedTriangleRational.lean) · [End-to-end width theorem](../lean/RoundedFixedTriangleExecution.lean) · [Single-call audit](../lean/RoundedFixedTriangleAudit.lean)

## Corollary 3.3: Unweighted maximum multicommodity flow on $K_p+K_q$

For $p,q \ge 3$, the unweighted problem allows only same-group terminal pairs with unit reward per unit of flow. Under the inner Eulerian condition, the paper applies Hirai’s Theorem 7.5(1) with $k=2$ to transfer the half-integral upper bound of Theorem 3.1, and doubles capacities to obtain the general upper bound $4$, as stated in Corollary 3.3. Karzanov’s 1989 example and his inequality relating primal and dual fractionality give the general lower bound of $4$. Doubling capacities then rules out an integral guarantee under the inner Eulerian condition. [Corollary 3.3](../paper/pdf/multiflow-en.pdf#page=7) · [Proof in §8.4](../paper/pdf/multiflow-en.pdf#page=29)

In Lean, the unconditional proofs and the literature premise are separated explicitly:

- **Proved unconditionally in Lean**: For $p,q \ge 3$, Lean proves both denominator lower bounds (every universal denominator is divisible by $2$ in the inner Eulerian case and by $4$ in general). For **all** nonempty group sizes, Lean also proves that the optimal **total** flow value is a multiple of $1/2$ and $1/4$, respectively. In addition, Lean verifies property P (any three pairwise intersecting maximal independent sets share a common pairwise intersection) and the terminal distances needed for the transfer, and proves that the classification of denominators for individual path flows is equivalent to an integer capacity-allocation problem on normalized graphs.
- **Explicit literature premise**: To obtain a single optimal flow whose **path flows** are half-integral under the inner Euler condition and quarter-integral for arbitrary integer capacities, `unweighted_spectrum_of_hirai` takes Hirai’s transfer theorem as the explicit argument `Hirai75Even`.

[Denominator lower bounds](../lean/Multiflow/Results/Unweighted/DoubleCliqueUnweightedPacking.lean#L314) · [Optimal total](../lean/Multiflow/Results/Unweighted/DoubleCliqueUnweightedValueGrid.lean#L105) · [Lean statement of Corollary 3.3](../lean/Multiflow/Results/Unweighted/DoubleCliqueHiraiSpectrum.lean#L8) · [Lean hypothesis for Hirai’s transfer theorem](../lean/Multiflow/Results/Unweighted/DoubleCliqueHiraiTransfer.lean#L133) · [Equivalent allocation problem](../lean/Multiflow/Results/Unweighted/DoubleCliqueUnweightedReduction.lean#L21)

## Theorem 3.4: Strongly polynomial construction

For any two nonempty terminal groups, the rounded solver returns—within the same run—an optimal flow with the denominator in Table 1, represented by at most $5m^2$ simple paths in the original graph, feasible dual edge lengths, and a proof that primal value equals dual cost. With $N = 2 + |V| + |E|$, its arithmetic operation and comparison count is $\widetilde O(N^{9/2})$, and all intermediate rational bit lengths are bounded by a polynomial in the original input size. Appendix B breaks down this complexity, and the [Appendix B index](LEMMA_INDEX.md#appendix-b) distinguishes steps analyzed identically in manuscript and code from subroutines amortized differently in the implementation. [Outputs and arithmetic bound](../lean/RoundedSharpWork.lean) · [Original-input width theorem](../lean/RoundedPaperAlgorithm.lean) · [Bit-length guide](RATIONAL_BIT_LENGTH.md)

## Index of Lean declarations

In Lean, `import` loads a module of definitions and proofs. The public existence theorems are exposed through `PaperClaims`, while the executable rounded solvers and their bit-length theorems reside in the `Rounded` modules. [Public entry PaperClaims](../lean/PaperClaims.lean) · [Verification guide](VERIFY.md)

| Paper result | Lean declarations |
| --- | --- |
| Theorem 3.1, admissible denominators, and the nine-edge example in Lean | `exact_spectrum`, `grid_spectrum`, `NineEdge.gridOpt_iff` |
| Corollary 3.2 and its reduction | `fixed_triangle_exact`, `Triangle.fixedGrid_of_metric` |
| Six prescribed demands, recovery of at most $12m$ paths, arithmetic count, and bit widths | `RoundedFixedTriangle.rational_iff`, `RoundedFixedTriangle.rational_isBigO`, `RoundedFixedTriangleExecution.original` |
| Rational optimum certificate, arithmetic bound, and initial path count | `StrongOriginalBackend.solveCertified`, `StrongOriginalBackend.optimal_work`, `StrongOriginalBackend.solveCertified_length` |
| Denominators and number of output paths | `AlgorithmFinal.solveEulerStrong_length`, `AlgorithmFinal.solveGeneralStrong_length` |
| Optimal paths on the original graph and arithmetic bound for the same run | `AlgorithmFinal.generalStrongReport_spec`, `AlgorithmFinal.generalStrongReport_isBigO`, `Multiflow.PaperClaims.euler_report_spec` |
| Sharp denominators for all nonempty groups, original paths, dual lengths, and work in one run | `RoundedSharpWork.both`, `RoundedPaperAlgorithm.both` |
| Recursive pricing calls and original-input register bounds | `RoundedWholePricing.both`, `RoundedExecution.both` |

## Seven-edge counterexample to Vanetik’s Claim 3.2

Appendix A shows that Vanetik’s Claim 3.2 (Claim 4.2 in the preprint) fails even on a seven-edge graph, and Lean formalizes both this instance and its extension to all $p,q \ge 3$. [Claim 4.2 in the preprint](https://arxiv.org/pdf/0809.3565v2#page=6)

In this normalization, same-group flow earns $1$ per unit and cross-group flow earns $1/2$. For a maximal stable set $X$, write $h[X]$ for the flow with both endpoints in $X$, let $\lambda(X)$ be the minimum cut capacity separating $X$ from the remaining terminals, and set $\beta(X) = (\sum_{t \in X}\lambda(\{t\}) - \lambda(X))/2$. For the networks below, Vanetik’s claim says that if an integral flow $h$ on terminal paths satisfies $h[X] < \beta(X)$, there is another integral flow on terminal paths whose total reward increases by at least $(\beta(X) - h[X])/2$.

To refute the claim, take two groups $a_1,a_2,a_3$ and $b_1,b_2,b_3$ together with a single nonterminal $v$. Join $a_1$ to $v$ by two parallel edges, add edges $vb_1$ and $vb_2$, and add the three edges of the chain $b_2 - a_2 - b_3 - a_3$, all with capacity $1$. Routing one unit along $b_1 - v - b_2$ and one unit along each of the three chain edges yields an integral flow $h$ of total reward $1 + 3/2 = 5/2$.

To prove that $5/2$ is optimal over all real flows, map $v$ to $a_1$ and each terminal to itself, assigning each edge the distance between its images in $d_{K_{3,3}}/2$. The two parallel edges $a_1v$ receive length $0$ and the other five edges receive length $1/2$. By the triangle inequality, every path’s length is at least its unit reward; summing over paths weighted by their flows shows that no fractional flow can exceed $5/2$. [Flow and optimality certificate](../lean/Multiflow/Results/Counterexamples/VanetikCounterexample.lean)

Now take $X = \{a_1, b_1\}$. The maximal stable sets of $K_3+K_3$ are precisely the cross-group pairs, which satisfy both the simplicity condition and property P (Vanetik’s $K$ condition) (any two distinct terminals are separated by some pair, and any three distinct pairwise intersecting pairs share a common terminal). With only one nonterminal $v$, isolating a terminal subset only involves deciding whether $v$ lies inside the cut shore:

| Isolated terminals | Shore excludes $v$ | Shore includes $v$ | Minimum cut |
| --- | ---: | ---: | ---: |
| $\{a_1\}$ | 2 | 2 | 2 |
| $\{b_1\}$ | 1 | 3 | 1 |
| $X$ | 3 | 1 | 1 |

Hence $\beta(X) = (2 + 1 - 1)/2 = 1$ while $h[X] = 0$. The claim would require an integral flow of reward at least $5/2 + 1/2 = 3$, contradicting the upper bound $5/2$. Replacing $b_1 - v - b_2$ with $a_1 - v - b_1$ and $a_1 - v - b_2$ does use the two spare edges and raises $h[X]$ to $1$, but the two new paths still earn a combined reward of $1$. [Minimum cuts](../lean/Multiflow/Results/Counterexamples/VanetikCuts.lean) · [Counterexample theorem](../lean/Multiflow/Results/Counterexamples/VanetikAugmentation.lean)

For arbitrary $p,q \ge 3$, attach each additional $a$-terminal to $b_2$ and each additional $b$-terminal to $a_2$ by a unit edge, routing one unit along each new edge and giving it dual length $1/2$. Every new edge raises both the attained flow value and the dual upper bound by $1/2$ while leaving all three isolating cuts unchanged, so the optimum is $(p+q-1)/2$ whereas the claim demands at least $(p+q)/2$. [Extension to all group sizes](../lean/Multiflow/Results/Counterexamples/VanetikFamily.lean)

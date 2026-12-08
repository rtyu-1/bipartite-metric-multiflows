# The Multicommodity Flow Model

[简体中文](MODEL.zh-CN.md) · [Abstract and introduction](../paper/pdf/multiflow-en.pdf#page=1)

In an undirected network with nonnegative integer edge capacities, Ford and Fulkerson’s maximum flow theorem guarantees an integral optimum whenever only a single terminal pair sends flow. Once multiple terminal pairs share the same network, integral flows need no longer attain the continuous linear-programming maximum. For two disjoint terminal pairs, Hu proved that half-integral flows always suffice and are sometimes necessary; for three disjoint pairs, no finite denominator works uniformly across all networks. The structure of which terminal pairs may communicate therefore determines how finely flow must be subdivided.

To make this precise, consider a class of integer-capacity networks. Its **fractionality** is the smallest positive integer $k$ such that every instance in the class admits an optimal flow in which every path carries an integer multiple of $1/k$. This paper studies the setting in which the terminals are partitioned into two nonempty groups. [Background in the introduction](../paper/pdf/multiflow-en.pdf#page=1)

## Complete bipartite metric model

Let $G$ be an undirected supply graph with nonnegative integer edge capacities, a designated set of terminals, and the remaining vertices called nonterminals. Partition the terminals into two nonempty groups of sizes $p$ and $q$. Flow may be sent between any two distinct terminals, with weight given by the shortest-path distance in the complete bipartite graph $K_{p,q}$: terminals in opposite groups are adjacent and have distance $1$, while two distinct terminals in the same group have distance $2$.

Subject to the edge capacities of $G$, the goal is therefore to maximize **twice the total same-group flow plus the total cross-group flow**, where the amount routed between each terminal pair is chosen freely by the optimization. All paths traversing an edge count against its capacity regardless of direction. Removing a cycle from a path preserves feasibility and objective value, and splitting a path at any intermediate terminal preserves edge loads while never decreasing weighted value by the triangle inequality. Hence it suffices to consider simple paths whose only terminals are their distinct endpoints. [Model in the paper](../paper/pdf/multiflow-en.pdf#page=10) · [Lean model definitions](../lean/Multiflow/Model/Networks/DoubleCliqueModel.lean)

A network satisfies the **inner Eulerian condition** if the sum of incident capacities is even at every nonterminal. When $p,q \ge 3$, Hirai previously proved fractionality upper bounds of $12$ under the inner Eulerian condition and $24$ for arbitrary integer capacities. This paper proves that half-integral flows suffice under the inner Eulerian condition. Doubling capacities and halving the resulting flow gives the general upper bound of $4$. The two upper bounds match the known lower bounds. Combining this with the known results for smaller terminal groups completes the classification for all $p,q \ge 1$. [Theorem 3.1 and Table 1](../paper/pdf/multiflow-en.pdf#page=6)

| Terminal group sizes, up to exchange | Fractionality under the inner Eulerian condition | Fractionality for arbitrary nonnegative integer capacities |
| --- | ---: | ---: |
| $(1,1)$ or $(1,2)$ | 1 | 1 |
| Other cases with $\min(p,q) \le 2$ | 1 | 2 |
| $p,q \ge 3$ | 2 | 4 |

## Unweighted maximum multicommodity flow

If only same-group terminal pairs may communicate and each unit of flow has weight $1$, we obtain the **unweighted maximum multicommodity flow** problem with demand graph $K_p+K_q$. Unlike the weighted problem, a same-group path passing through a terminal of the opposite group cannot be split there, so paths are still allowed to pass through intermediate terminals.

For $p,q \ge 3$, the paper applies Hirai’s Theorem 7.5(1) to transfer the half-integral upper bound from the weighted problem and doubles capacities to obtain the general upper bound of $4$. These bounds match the lower bounds from Karzanov’s work. In Lean, both denominator lower bounds are proved independently, as is the fact that for all nonempty group sizes the optimal **total** flow value is a multiple of $1/2$ and $1/4$, respectively. To obtain a single optimal flow in which **each path** carries a multiple of $1/2$ under the inner Euler condition or of $1/4$ for general integer capacities, the Lean theorem takes Hirai’s transfer theorem as an explicit hypothesis. [Corollary 3.3](../paper/pdf/multiflow-en.pdf#page=7) · [Optimal total](../lean/Multiflow/Results/Unweighted/DoubleCliqueUnweightedValueGrid.lean#L105) · [Pathwise theorem](../lean/Multiflow/Results/Unweighted/DoubleCliqueHiraiSpectrum.lean#L8)

## Prescribed demands on two triangles

Suppose each of the six same-group pairs inside two disjoint triangles $K_3+K_3$ is assigned a nonnegative integer demand, and we ask whether all six demands can be met simultaneously. By Hirai’s reduction, attaching a leaf edge to each terminal reduces this feasibility question to a single weighted $K_{3,3}$ maximum multicommodity flow problem.

An instance satisfies the **joint Eulerian condition** if at every vertex the sum of incident edge capacities and incident demands is even. The weighted main theorem implies that every feasible instance satisfying this condition admits a half-integral feasible flow, settling Karzanov’s half-integrality conjecture for $K_3+K_3$. For arbitrary integer capacities and demands, every fractionally feasible instance admits a quarter-integral flow. Schrijver records the general lower bound of $4$. Doubling the capacities and demands in that example gives the joint Eulerian lower bound of $2$. [Recovering prescribed demands](../lean/Multiflow/Results/FixedDemands/DoubleCliqueTriangle.lean) · [Exact fractionality for $K_3+K_3$](../lean/Multiflow/Results/FixedDemands/DoubleTriangleExactSpectrum.lean)

In Lean, `GridOpt G c k` states that the network $G$ with capacities $c$ admits an optimal flow whose path flows are integer multiples of $1/k$. The theorem `grid_spectrum` characterizes all admissible denominators for each class in the table: they are precisely the positive integer multiples of its fractionality. [Fractionality theorem in Lean](../lean/Multiflow/Results/Fractionality/DoubleCliqueExact.lean) · [Proof guide](PROOF_GUIDE.md) · [Paper results and Lean statements](PAPER_TO_LEAN.md)

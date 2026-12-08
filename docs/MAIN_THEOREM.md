# Reading the Main Theorem in Lean

[简体中文](MAIN_THEOREM.zh-CN.md) · [Repository home](../README.md) · [Theorem 3.1](../paper/pdf/multiflow-en.pdf#page=6)

When auditing a formalized proof, the most important step is not reading tens of thousands of proof lines, but verifying that the **statement itself** faithfully expresses the mathematical theorem without hidden loopholes. For two terminal groups of size three, “fractionality $2$” asserts two things at once: **every** inner Eulerian network admits an optimal flow in which **every path** carries an integer multiple of $1/2$, and some inner Eulerian network admits no integral optimal flow. Below we start from the top-level declaration and unfold its definitions layer by layer to see exactly where each requirement lives.

## The top-level theorem

In Lean, the keyword `theorem` introduces a kernel-checked proposition followed by its name. Parentheses enclose parameters and hypotheses, the colon `:` introduces the statement, and `:=` introduces the proof. To audit what was proved, begin with the first line.

[The main theorem](../lean/Multiflow/Results/Fractionality/DoubleCliqueExact.lean#L11-L12)

```lean
theorem exact_spectrum (n m : ℕ) (hn : 0<n) (hm : 0<m) : ExactSpectrum n m (denominators n m) :=
  spectrum_of_pinned_duality (fun _ hk G => pinned_minmax G (by omega) (by omega)) n m hn hm
```

Here `(n m : ℕ)` declares two natural numbers corresponding to the terminal group sizes $p$ and $q$ in the paper. Hypotheses are named as well: `(hn : 0<n)` and `(hm : 0<m)` assert that both groups are nonempty. Function application is written by juxtaposition, so `denominators n m` evaluates the denominator pair from Table 1 at $(n,m)$. The second line feeds the proved metric duality theorem `pinned_minmax` into the classification theorem `spectrum_of_pinned_duality`, where `fun … => …` builds the required function and `by omega` discharges the integer arithmetic side conditions. [Metric duality](../lean/Multiflow/Model/Duality/DoubleCliquePinnedMinMax.lean#L10)

## Fractionality and minimality

Next we unfold `denominators` and `ExactSpectrum`. The keyword `def` introduces a definition; `ℕ × ℕ` denotes a pair of natural numbers with entries `d.1` and `d.2`; and `Prop` indicates that a definition returns a logical proposition.

[The denominators and minimality](../lean/Multiflow/Results/Fractionality/DoubleCliqueSpectrum.lean#L10-L15)

```lean
def denominators (n m : ℕ) : ℕ × ℕ :=
  if n + m ≤ 3 then (1, 1) else if min n m ≤ 2 then (1, 2) else (2, 4)

def ExactSpectrum (n m : ℕ) (d : ℕ × ℕ) : Prop :=
  IsLeast {k : ℕ | 0 < k ∧ EulerBound n m k} d.1 ∧
  IsLeast {k : ℕ | 0 < k ∧ GeneralBound n m k} d.2
```

When $n=m=3$, both `if` conditions are false, so `denominators 3 3` evaluates to `(2, 4)`: the first entry governs inner Eulerian instances and the second governs arbitrary integer capacities. The set `{k : ℕ | …}` collects all natural numbers $k$ satisfying the condition after the bar, and `∧` denotes logical conjunction. The predicate `IsLeast S d` states both that $d \in S$ and that $d \le k$ for every $k \in S$. The first clause therefore guarantees that denominator $2$ suffices for all inner Eulerian instances and that no smaller positive integer does; the second clause asserts the corresponding fact for denominator $4$. When both groups have at least three terminals, the paper cites earlier work for the lower bounds. The nine-edge tree in §8.1 illustrates how quarter units arise. Lean uses the tree to verify both lower bounds. [Denominator characterization on the nine-edge tree](../lean/Multiflow/Results/Fractionality/DoubleCliqueSharpness.lean#L381)

## Quantifying over all networks

To verify that `EulerBound` and `GeneralBound` range over *every* undirected supply graph and integer capacity assignment, we unfold their definitions. The symbol `∀` reads “for every”, `G : Network n m` is a supply graph with $n$ and $m$ terminals, `G.nE` is its number of edges, `Fin G.nE` indexes those edges, and `c : Fin G.nE → ℕ` assigns each edge a nonnegative integer capacity. Between propositions, the arrow `→` stands for logical implication.

[The parity condition and the two guarantees](../lean/Multiflow/Model/Networks/DoubleCliqueModel.lean#L78-L85)

```lean
def InnerEuler (G : Network n m) (c : Fin G.nE → ℕ) : Prop :=
  ∀ v, (∀ t, v ≠ G.terminal t) → Even (degree G c v)

def EulerBound (n m k : ℕ) : Prop :=
  ∀ (G : Network n m) (c : Fin G.nE → ℕ), InnerEuler G c → GridOpt G c k

def GeneralBound (n m k : ℕ) : Prop :=
  ∀ (G : Network n m) (c : Fin G.nE → ℕ), GridOpt G c k
```

The predicate `InnerEuler` inspects every vertex $v$: if $v$ differs from all terminals, its incident capacity sum (counting loops twice) must be even. Then `EulerBound` quantifies over all networks $G$ and capacities $c$, assumes `InnerEuler G c`, and requires `GridOpt G c k`, whereas `GeneralBound` requires `GridOpt G c k` without any parity restriction. [Graph, terminals, and capacity degree](../lean/Multiflow/Model/Networks/DoubleCliqueModel.lean#L19-L25)

## Optimality and the denominator of each path flow

The innermost layer is `GridOpt`. A `Stock G` is a finite list of pairs consisting of a terminal path and a real number giving its flow amount; for an entry `a`, the flow amount is `a.2`. The predicate `Feasible` requires each such amount to be nonnegative. The symbol `∃` reads “there exists”, `ℝ` denotes the real numbers, and `(k : ℝ)` casts $k$ to a real number.

[Optimality and the denominator of each path flow](../lean/Multiflow/Model/Networks/DoubleCliqueModel.lean#L65-L72)

```lean
def Optimal (G : Network n m) (c : Fin G.nE → ℕ) (F : Stock G) : Prop :=
  Feasible G c F ∧ ∀ H : Stock G, Feasible G c H → value H ≤ value F

def OnGrid (k : ℕ) (F : Stock G) : Prop :=
  ∀ a ∈ F, ∃ z : ℕ, (k : ℝ) * a.2 = (z : ℝ)

def GridOpt (G : Network n m) (c : Fin G.nE → ℕ) (k : ℕ) : Prop :=
  ∃ F : Stock G, Optimal G c F ∧ OnGrid k F
```

Reading the last line makes the quantifier order transparent: for the fixed network $G$ and capacities $c$, there exists a **single** flow $F$ that is simultaneously `Optimal` and `OnGrid`. Here `Optimal` requires $F$ to be feasible and to attain a weighted value at least as large as every feasible competitor $H$, while `OnGrid` requires that for *each path entry* `a` in $F$, the product $k \cdot a.2$ is a natural number. At $k=2$, every individual path carries a flow in $\{0, 1/2, 1, 3/2, \dots\}$, not merely a half-integral total. [Edge load, weighted value, and feasibility](../lean/Multiflow/Model/Networks/DoubleCliqueModel.lean#L53-L63)

## Prescribed demands on $K_3+K_3$

Karzanov’s half-integrality conjecture for prescribed demands on two disjoint triangles has a parallel top-level theorem. Each of the six same-group pairs receives a nonnegative integer demand, feasibility requires meeting all six demands simultaneously, and `FixedTriangleEulerBound` imposes the joint Eulerian condition counting both incident capacities and incident demands at every vertex.

[The exact denominators for prescribed demands on two disjoint triangles](../lean/Multiflow/Results/FixedDemands/DoubleTriangleExactSpectrum.lean#L9-L12)

```lean
theorem fixed_triangle_exact :
    IsLeast {k : ℕ | 0<k ∧ FixedTriangleEulerBound k} 2 ∧
    IsLeast {k : ℕ | 0<k ∧ FixedTriangleBound k} 4 :=
  fixed_triangle_exact_of_lower fixedTriangleLower
```

Unfolding `fixed_triangle_exact_of_lower` shows both halves of the proof: the upper bounds specialize the weighted theorem to $(3,3)$ and recover the six demands via six attached leaf edges, while `fixedTriangleLower` provides explicit instances forcing denominators $2$ and $4$. [The weighted theorem at $(3,3)$](../lean/Multiflow/Results/Fractionality/DoubleCliqueExact.lean#L47) · [Prescribed-demand lower bound](../lean/Multiflow/Results/FixedDemands/DoubleTriangleLower.lean)

To inspect these statements and their axioms directly in Lean, see the [verification guide](VERIFY.md). For the constructive algorithm, its complexity bounds, and the exact scope of the unweighted transfer, see [Paper results and Lean statements](PAPER_TO_LEAN.md).

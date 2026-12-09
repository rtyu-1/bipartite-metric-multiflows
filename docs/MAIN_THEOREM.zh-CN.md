# 如何读 Lean 中的主定理

[English](MAIN_THEOREM.md) · [中文首页](../README.zh-CN.md) · [论文定理 3.1](../paper/pdf/multiflow-en.pdf#page=6)

审阅形式化证明时，最关键的一步不是读完几万行证明脚本，而是确认**定理陈述本身**确实表达了论文的数学命题，没有漏掉前提或悄悄弱化结论。以两组各有三个终端的情形为例，“分数度为 $2$”同时包含两层含义：一方面，**每个**满足内点欧拉条件的网络都存在最优流，且其中**每条路径**的流量都是 $1/2$ 的整数倍；另一方面，存在这样的网络，仅用整数路径流无法达到最优值。下面我们从最外层的主定理出发，逐层展开其所依赖的定义，看清这两层含义在 Lean 源码中分别落在何处。

## 主定理的顶层声明

在 Lean 语法中，关键字 `theorem` 引出一条已由内核验证的命题，紧随其后的是定理名称；圆括号内列出参数与前提，冒号 `:` 之后是定理结论，`:=` 之后则是证明项。因此，核对定理陈述只需先读第一行。

[主定理源码](../lean/Multiflow/Results/Fractionality/DoubleCliqueExact.lean#L11-L12)

```lean
theorem exact_spectrum (n m : ℕ) (hn : 0<n) (hm : 0<m) : ExactSpectrum n m (denominators n m) :=
  spectrum_of_pinned_duality (fun _ hk G => pinned_minmax G (by omega) (by omega)) n m hn hm
```

这里的 `(n m : ℕ)` 声明两个自然数参数，分别对应论文中两个终端组的规模 $p$ 和 $q$。前提条件在 Lean 中同样带有名称，`(hn : 0<n)` 与 `(hm : 0<m)` 保证两个终端组均非空。由于 Lean 以空格表示函数作用，`denominators n m` 表示在参数 $n,m$ 处查出论文表 1 中的一对分母。第二行则将已经证明的度量对偶定理 `pinned_minmax` 代入分类引理 `spectrum_of_pinned_duality`，其中 `fun … => …` 构造所需的匿名函数，`by omega` 调用线性整数算术策略完成不等式验证。[度量对偶定理](../lean/Multiflow/Model/Duality/DoubleCliquePinnedMinMax.lean#L10)

## 分数度及其最小性

接下来展开第一行出现的 `denominators` 与 `ExactSpectrum`。关键字 `def` 用于引入定义；类型 `ℕ × ℕ` 表示一对自然数，其第一、第二分量分别记作 `d.1` 与 `d.2`；类型 `Prop` 则表示这是一个数学命题。

[两个分母及其最小性](../lean/Multiflow/Results/Fractionality/DoubleCliqueSpectrum.lean#L10-L15)

```lean
def denominators (n m : ℕ) : ℕ × ℕ :=
  if n + m ≤ 3 then (1, 1) else if min n m ≤ 2 then (1, 2) else (2, 4)

def ExactSpectrum (n m : ℕ) (d : ℕ × ℕ) : Prop :=
  IsLeast {k : ℕ | 0 < k ∧ EulerBound n m k} d.1 ∧
  IsLeast {k : ℕ | 0 < k ∧ GeneralBound n m k} d.2
```

当 $n=m=3$ 时，两个 `if` 条件均不满足，因此 `denominators 3 3` 取值为 `(2, 4)`，第一分量对应内点欧拉条件，第二分量对应一般整数容量。集合记号 `{k : ℕ | …}` 表示满足竖线后条件的全体自然数 $k$，符号 `∧` 表示逻辑“且”。命题 `IsLeast S d` 断言 $d$ 既属于集合 $S$，又小于等于 $S$ 中的所有元素。由此可见，`ExactSpectrum` 的第一项同时保证了 $2$ 对所有内点欧拉实例都成立，且没有任何更小的正整数满足同一性质；第二项则对一般整数容量下的分母 $4$ 作出完全相同的断言。当两组各至少有三个终端时，论文引用已有结果说明下界，第 8.1 节的九边树展示了四分之一单位的流量如何出现。Lean 用这棵树验证两个下界。[九边树实例的分母刻画](../lean/Multiflow/Results/Fractionality/DoubleCliqueSharpness.lean#L381)

## 对所有网络的全称量化

为了确认 `EulerBound` 与 `GeneralBound` 确实对**一切**无向供给图和整数容量生效，我们继续展开这两个定义。符号 `∀` 表示全称量词“对任意”，`G : Network n m` 表示一张带有 $n$ 个与 $m$ 个终端的无向供给图，其边数记为 `G.nE`，边编号取自有限集 `Fin G.nE`，容量函数 `c : Fin G.nE → ℕ` 为每条边赋予一个非负整数容量；当箭头 `→` 出现在两个命题之间时，表示逻辑蕴含。

[欧拉条件与两种分母保证](../lean/Multiflow/Model/Networks/DoubleCliqueModel.lean#L78-L85)

```lean
def InnerEuler (G : Network n m) (c : Fin G.nE → ℕ) : Prop :=
  ∀ v, (∀ t, v ≠ G.terminal t) → Even (degree G c v)

def EulerBound (n m k : ℕ) : Prop :=
  ∀ (G : Network n m) (c : Fin G.nE → ℕ), InnerEuler G c → GridOpt G c k

def GeneralBound (n m k : ℕ) : Prop :=
  ∀ (G : Network n m) (c : Fin G.nE → ℕ), GridOpt G c k
```

定义 `InnerEuler` 遍历图中的每个顶点 $v$：只要 $v$ 不等于任何终端，其关联边容量之和就必须为偶数，其中自环计两次。随后，`EulerBound` 对任意供给图 $G$ 与任意非负整数容量 $c$ 全称量化，在满足内点欧拉条件的前提下断言 `GridOpt G c k`；而 `GeneralBound` 则不加奇偶限制，直接对全部供给图和整数容量断言同一结论。[供给图、终端与关联边容量之和](../lean/Multiflow/Model/Networks/DoubleCliqueModel.lean#L19-L25)

## 最优性与各条路径流量的分母

最后一层是 `GridOpt`。在模型中，`Stock G` 表示一个由若干“终端路径及其实数流量”组成的有限列表；对列表中的每一项 `a`，`a.2` 是该条路径上的实数流量。可行性条件 `Feasible` 要求这些流量逐条非负。符号 `∃` 表示存在量词，`ℝ` 表示实数集，`(k : ℝ)` 将自然数 $k$ 嵌入实数中参与乘法。

[最优性与逐条路径的分母](../lean/Multiflow/Model/Networks/DoubleCliqueModel.lean#L65-L72)

```lean
def Optimal (G : Network n m) (c : Fin G.nE → ℕ) (F : Stock G) : Prop :=
  Feasible G c F ∧ ∀ H : Stock G, Feasible G c H → value H ≤ value F

def OnGrid (k : ℕ) (F : Stock G) : Prop :=
  ∀ a ∈ F, ∃ z : ℕ, (k : ℝ) * a.2 = (z : ℝ)

def GridOpt (G : Network n m) (c : Fin G.nE → ℕ) (k : ℕ) : Prop :=
  ∃ F : Stock G, Optimal G c F ∧ OnGrid k F
```

从最后一行读起就能清楚看到量词次序：对给定的图 $G$ 和容量 $c$，存在**同一个**流 $F$，同时满足 `Optimal` 与 `OnGrid`。其中 `Optimal` 要求 $F$ 可行，并且任意可行流 $H$ 的加权总流量都不超过 $F$；`OnGrid` 则对 $F$ 中的**每一条路径**逐一要求 $k \cdot a.2$ 等于某个自然数 $z$。特别地，当 $k=2$ 时，每条路径承载的流量都必然属于 $0, 1/2, 1, 3/2, \dots$，而非仅仅要求总流量是半整数。[边负载、目标值与可行性定义](../lean/Multiflow/Model/Networks/DoubleCliqueModel.lean#L53-L63)

## 需求图 $K_3+K_3$ 上的固定需求

除了加权最大多商品流之外，Karzanov 对需求图 $K_3+K_3$ 的半整数性猜想也有对应的顶层声明。此时，两个不交三角形内部的六对终端各自指定了非负整数需求，可行性要求同时满足全部六项需求，而 `FixedTriangleEulerBound` 中的联合欧拉条件同时计入每个顶点的关联边容量与关联需求。

[需求图 $K_3+K_3$ 的精确分母](../lean/Multiflow/Results/FixedDemands/DoubleTriangleExactSpectrum.lean#L9-L12)

```lean
theorem fixed_triangle_exact :
    IsLeast {k : ℕ | 0<k ∧ FixedTriangleEulerBound k} 2 ∧
    IsLeast {k : ℕ | 0<k ∧ FixedTriangleBound k} 4 :=
  fixed_triangle_exact_of_lower fixedTriangleLower
```

查看证明中所调用的 `fixed_triangle_exact_of_lower` 可以看到上下界各自来自何处：上界将加权主定理特化到 $(3,3)$，再通过给六个终端附加叶边还原全部六项固定需求；下界 `fixedTriangleLower` 则给出迫使分母达到 $2$ 与 $4$ 的显式实例。[加权定理在 $(3,3)$ 处的应用](../lean/Multiflow/Results/Fractionality/DoubleCliqueExact.lean#L47) · [固定需求的下界构造](../lean/Multiflow/Results/FixedDemands/DoubleTriangleLower.lean)

若想在本地让 Lean 直接打印这些定理陈述并检查公理，请阅读[核验指南](VERIFY.zh-CN.md)；若想进一步查看强多项式构造算法以及无权同组多商品流的形式化范围，请阅读[论文结论与 Lean 对照](PAPER_TO_LEAN.zh-CN.md)。

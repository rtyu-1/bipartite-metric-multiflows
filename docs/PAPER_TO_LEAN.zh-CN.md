# 论文结论与 Lean 声明对照

[English](PAPER_TO_LEAN.md) · [论文摘要](../paper/pdf/multiflow-en.pdf#page=1) · [主要结果](../paper/pdf/multiflow-en.pdf#page=6) · [如何读 Lean 主定理](MAIN_THEOREM.zh-CN.md) · [逐条引理索引](LEMMA_INDEX.zh-CN.md)

本文档按论文第 3 节的编号顺序，将论文的四项主要结果逐一对应到 Lean 形式化声明，明确标出哪些结论由 Lean 完全无条件证得、哪些地方以显式前提接入外部文献，并在最后给出论文附录 A 中针对 Vanetik 断言 3.2 的七边反例说明。若你希望先了解问题背景与模型定义，可参阅[模型说明](MODEL.zh-CN.md)。

## 定理 3.1 与表 1：完全二部图度量加权最大多商品流的分数度

在完全二部图度量加权最大多商品流问题中，终端划分为规模分别为 $p$ 和 $q$ 的两个非空组，同组不同终端间的流量计权 $2$，异组流量计权 $1$，目标是在无向供给图的整数边容量约束下最大化加权总流量。当 $p,q \ge 3$ 时，Hirai 此前证明内点欧拉条件下的分数度上界为 $12$，一般整数容量下为 $24$。定理 3.1 将上界分别降为 $2$ 和 $4$。下界 $2$ 可见于 Hirai 的六叶单位星，这个内点欧拉实例没有整数最优流。下界 $4$ 来自 Schrijver 专著第 1275 页记载的两个不交三角形上固定需求问题的下界，Hirai 的归约将它转到加权问题。添加孤立终端，就能把两个例子推广到所有 $p,q \ge 3$。Lean 用第 8.1 节图中的九边树验证这两个下界，并验证了表中全部 $p,q \ge 1$ 的精确分数度。[模型与记号](MODEL.zh-CN.md) · [分数度的 Lean 定义](../lean/Multiflow/Results/Fractionality/DoubleCliqueSpectrum.lean) · [分类定理](../lean/Multiflow/Results/Fractionality/DoubleCliqueExact.lean) · [第 8.1 节的文献出处](../paper/pdf/multiflow-en.pdf#page=28) · [Lean 中的下界证明](../lean/Multiflow/Results/Fractionality/DoubleCliqueSharpness.lean)

| 两个终端组的规模（可互换） | 内点欧拉条件下的分数度 | 任意非负整数容量下的分数度 |
| --- | ---: | ---: |
| $(1,1)$ 或 $(1,2)$ | 1 | 1 |
| 其余满足 $\min(p,q) \le 2$ 的情形 | 1 | 2 |
| $p,q \ge 3$ | 2 | 4 |

## 推论 3.2：需求图 $K_3+K_3$ 上的固定需求

在固定需求问题中，需求图 $K_3+K_3$ 的六条边各自预先指定了非负整数需求，问题是判断能否在供给图中同时满足这六项需求。借助 Hirai 的归约，这一可行性问题转化为一次 $d_{K_{3,3}}$ 加权最大多商品流问题。Lean 证明，只要原实例分数可行，加权最优流的分母也适用于原图上恢复出的可行流。由此可得：满足联合欧拉条件（即每个顶点的关联边容量与关联需求之和均为偶数）时，半整数流总是足够；一般整数容量与整数需求下，四分之一整数流总是足够。

关于这两个分母的紧性，论文引用 Schrijver 专著中记载的下界，而 Lean 则通过一个由四棵树构成的实例验证这个下界。联合欧拉条件下的半整数上界解决了 Karzanov 于 1990 年提出的半整数性猜想（Schrijver 公开问题 51），并由此补全了全部固定需求图的分数度分类。[固定需求归约](../lean/Multiflow/Results/FixedDemands/DoubleCliqueTriangle.lean) · [需求图 $K_3+K_3$ 的分数度证明](../lean/Multiflow/Results/FixedDemands/DoubleTriangleExactSpectrum.lean) · [Lean 中由四棵树构成的实例](../lean/Multiflow/Results/FixedDemands/DoubleTriangleLower.lean#L74)

在算法层面，六项需求只需调用一次加权求解器。当实例可行时，舍入求解器在原图上返回至多 $12m$ 条简单路径及对应的有理流量，精确满足全部六项需求并遵守每条边的容量上限，其中联合欧拉实例的路径流量为 $1/2$ 的整数倍，一般实例为 $1/4$ 的整数倍。按索引访问图结构时，包括恢复与解码在内的总算术运算次数为 $O((m+1)^{9/2}(2+\log_2(m+1))^{13})$，且整个过程的中间数与输出数位长均受原图规模以及容量、需求位长的同一多项式控制。[求解器与有理输出](../lean/RoundedFixedTriangleRational.lean) · [全过程位长定理](../lean/RoundedFixedTriangleExecution.lean) · [单次调用检查](../lean/RoundedFixedTriangleAudit.lean)

## 推论 3.3：需求图 $K_p+K_q$ 上的无权最大多商品流

当 $p,q \ge 3$ 时，无权问题只允许同组不同终端之间传输流量，每单位流量计权 $1$。论文在内点欧拉条件下将 Hirai 定理 7.5(1) 取 $k=2$，从而把定理 3.1 的半整数上界转移到无权情形，再通过容量翻倍得到一般整数容量下的上界 $4$。一般情形的下界 $4$ 来自 Karzanov 1989 年给出的例子及其原问题与对偶问题分数度之间的不等式。将容量翻倍即可推出，内点欧拉条件下也无法保证有整数最优流。[推论 3.3](../paper/pdf/multiflow-en.pdf#page=7) · [第 8.4 节证明](../paper/pdf/multiflow-en.pdf#page=29)

推论 3.3 在 Lean 中的证明如下。

- **独立证明部分**：对 $p,q \ge 3$，Lean 独立证明了两个分母下界（内点欧拉条件下的通用分母必为 $2$ 的倍数，一般情形必为 $4$ 的倍数）；对**全部**非空终端组，Lean 还证明了无权最优**总流量**本身在两种条件下分别为 $1/2$ 和 $1/4$ 的整数倍。此外，Lean 验证了转移所用的性质 P（任取三个两两相交的极大独立集，三对交集均重合）与终端距离，并证明各条路径流量的分母分类等价于归约实例上的红蓝整数容量分配命题。
- **文献前提部分**：为保证存在同一个最优流使**每条路径**的流量均满足上述分母界，Lean 定理 `unweighted_spectrum_of_hirai` 将 Hirai 的转移定理写为显式参数 `Hirai75Even`。

[路径分母下界](../lean/Multiflow/Results/Unweighted/DoubleCliqueUnweightedPacking.lean#L314) · [最优总流量的分母界](../lean/Multiflow/Results/Unweighted/DoubleCliqueUnweightedValueGrid.lean#L105) · [推论 3.3 的 Lean 声明](../lean/Multiflow/Results/Unweighted/DoubleCliqueHiraiSpectrum.lean#L8) · [Hirai 转移定理在 Lean 中的假设](../lean/Multiflow/Results/Unweighted/DoubleCliqueHiraiTransfer.lean#L133) · [等价的容量分配问题](../lean/Multiflow/Results/Unweighted/DoubleCliqueUnweightedReduction.lean#L21)

## 定理 3.4：强多项式时间构造算法

对任意两个非空终端组，算法构造满足表 1 分母要求的最优流（原图上至多 $5m^2$ 条简单路径），并给出可行的对偶边长，证明流的价值等于对偶费用。设 $N = 2 + |V| + |E|$，算法的算术运算与比较次数为 $\widetilde O(N^{9/2})$，并且所有中间有理数的位长都由原输入规模的多项式控制。论文附录 B 对这一总开销做了分项分析，而在[附录 B 逐条对照](LEMMA_INDEX.zh-CN.md#appendix-b)中进一步标明了哪些步骤与论文一致、哪些局部代价在代码中以不同方式摊还。[输出与算术界](../lean/RoundedSharpWork.lean) · [原输入位长定理](../lean/RoundedPaperAlgorithm.lean) · [中间有理数的位长](RATIONAL_BIT_LENGTH.zh-CN.md)

## 主要 Lean 声明一览

在 Lean 中，`import` 用于载入定义与证明模块。主定理均通过入口模块 `PaperClaims` 导出，而可执行舍入算法及其复杂度与位长定理则位于以 `Rounded` 开头的模块中。[公共入口 PaperClaims](../lean/PaperClaims.lean) · [核验指南](VERIFY.zh-CN.md)

| 论文结论 | 对应 Lean 声明 |
| --- | --- |
| 定理 3.1 的最小分母、全部可用分母及 Lean 中的九边树实例 | `exact_spectrum`、`grid_spectrum`、`NineEdge.gridOpt_iff` |
| 推论 3.2 的分数度与归约 | `fixed_triangle_exact`、`Triangle.fixedGrid_of_metric` |
| 六项固定需求的可行性判定、至多 $12m$ 条路径、算术界与位长界 | `RoundedFixedTriangle.rational_iff`、`RoundedFixedTriangle.rational_isBigO`、`RoundedFixedTriangleExecution.original` |
| 有理最优流证书、算术界与初始路径数 | `StrongOriginalBackend.solveCertified`、`StrongOriginalBackend.optimal_work`、`StrongOriginalBackend.solveCertified_length` |
| 按表 1 分母构造最优流与返回路径数 | `AlgorithmFinal.solveEulerStrong_length`、`AlgorithmFinal.solveGeneralStrong_length` |
| 原图上的最优路径流与构造它所需的运算次数 | `AlgorithmFinal.generalStrongReport_spec`、`AlgorithmFinal.generalStrongReport_isBigO`、`Multiflow.PaperClaims.euler_report_spec` |
| 全部非空终端组在表 1 中的分母、原图路径、对偶边长与同一次运行的运算次数 | `RoundedSharpWork.both`、`RoundedPaperAlgorithm.both` |
| 递归求边长的实际调用与原始输入位长界 | `RoundedWholePricing.both`、`RoundedExecution.both` |

## 针对 Vanetik 断言 3.2 的七边反例

论文附录 A 指出，Vanetik 文献中用于推导半整数性的断言 3.2（预印本中编号为 Claim 4.2）并不成立，Lean 也形式化验证了这一反例及其向任意 $p,q \ge 3$ 的推广。[预印本中的 Claim 4.2](https://arxiv.org/pdf/0809.3565v2#page=6)

在这一记法下，同组路径每单位流量计权 $1$，异组路径计权 $1/2$。对需求图的极大独立集 $X$，记 $h[X]$ 为流 $h$ 中两端点均属于 $X$ 的流量，记 $\lambda(X)$ 为将 $X$ 与其余终端分离的最小割容量，并令 $\beta(X) = (\sum_{t \in X}\lambda(\{t\}) - \lambda(X))/2$。按该断言，在下述网络中，若终端路径上的整数流 $h$ 满足 $h[X] < \beta(X)$，则存在另一个仅用终端路径的整数流，其加权总流量至少比 $h$ 多出 $(\beta(X) - h[X])/2$。

构造如下的七边实例即可否定该断言。取两组终端 $a_1,a_2,a_3$ 与 $b_1,b_2,b_3$ 及唯一内点 $v$；在 $a_1$ 与 $v$ 之间连两条平行边，加入边 $vb_1$ 与 $vb_2$，再加入链 $b_2 - a_2 - b_3 - a_3$ 上的三条边，全部七条边的容量均为 $1$。沿路径 $b_1 - v - b_2$ 发送 $1$ 单位同组流，再沿链上的三条边各自发送 $1$ 单位异组流，得到整数流 $h$，其加权总流量为 $1 + 3/2 = 5/2$。

为证明 $5/2$ 已是分数最优值，将内点 $v$ 映到 $a_1$、各终端映到自身，并令每条边取两端点在度量 $d_{K_{3,3}}/2$ 下的距离。此时两条 $a_1 v$ 边长为 $0$，其余五条边长均为 $1/2$。由三角不等式，每条路径的边长之和不小于其单位权重；对各路径乘以流量并利用边容量约束求和，即知任意实数可行流的加权总流量都不超过 $5/2$。[流与最优性证书](../lean/Multiflow/Results/Counterexamples/VanetikCounterexample.lean)

现在取 $X = \{a_1, b_1\}$。需求图 $K_3+K_3$ 的极大独立集恰好是全部跨组终端对。任意两个终端均可由其中一对区分（简单性），三对若两两相交，则三对交集相同（性质 P，即 Vanetik 的 $K$ 条件）。由于只有一个内点 $v$，隔离指定终端集合时只需比较含 $X$ 的一侧不含 $v$ 与包含 $v$ 两种情形：

| 待隔离终端集合 | 含 $X$ 的一侧不含 $v$ | 含 $X$ 的一侧包含 $v$ | 最小割容量 |
| --- | ---: | ---: | ---: |
| $\{a_1\}$ | 2 | 2 | 2 |
| $\{b_1\}$ | 1 | 3 | 1 |
| $X$ | 3 | 1 | 1 |

由此算出 $\beta(X) = (2 + 1 - 1)/2 = 1$，而 $h[X] = 0$。原断言据此要求存在加权总流量至少为 $5/2 + 1/2 = 3$ 的整数流，这与已证上界 $5/2$ 矛盾。实际上，虽然两条空闲的 $a_1 v$ 边确实可以用来将 $b_1 - v - b_2$ 替换为 $a_1 - v - b_1$ 与 $a_1 - v - b_2$，使 $h[X]$ 从 $0$ 增至 $1$，但这两条新路径的收益之和仍为 $1$，总收益并未增加。[三个最小割的验证](../lean/Multiflow/Results/Counterexamples/VanetikCuts.lean) · [反例定理](../lean/Multiflow/Results/Counterexamples/VanetikAugmentation.lean)

进一步地，对任意 $p,q \ge 3$，只需将每个新增的 $a$ 类终端用一条单位边连到 $b_2$、将每个新增的 $b$ 类终端用一条单位边连到 $a_2$，并在每条新边上发送 $1$ 单位流、赋予对偶边长 $1/2$。每条新边都使可行流值与对偶上界同步增加 $1/2$，且两端点均落在上述三个最小割的外侧，因此三个最小割容量保持不变。于是该族实例的最优值为 $(p+q-1)/2$，而原断言仍要求至少 $(p+q)/2$。[向任意组规模推广的证明](../lean/Multiflow/Results/Counterexamples/VanetikFamily.lean)

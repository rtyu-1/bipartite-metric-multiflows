# 算法中间有理数的位长

[English](RATIONAL_BIT_LENGTH.md) · [加权算法主定理](../lean/RoundedPaperAlgorithm.lean#L43) · [六项固定需求的中间有理数位长](../lean/RoundedFixedTriangleExecution.lean#L105)

在强多项式算法分析中，仅统计加法、乘法与比较的次数是不够的：如果某一次算术运算涉及的有理数分子或分母呈指数级膨胀，实际计算开销仍然无法控制在多项式时间内。因此，我们不仅需要证明算术运算次数仅依赖于图规模，还必须证明整个运行过程中出现的所有中间有理数都具有关于输入编码长度的多项式位长。

论文附录 B 用二分法在每次牛顿迭代后作舍入。Lean 对这一实现同时证明了运算次数与位长的上界：对任意两个非空终端组，存在同一个关于原图规模与输入容量位长的多项式，控制从初始求边长到最终输出原图路径的全部中间有理数位长；对需求图 $K_3+K_3$ 上的六项固定需求，该多项式同时计入输入需求的位长，并覆盖恢复原图路径的全过程。下面先解释为何不经舍入的精确牛顿迭代会产生超多项式位长的分母，再按算法执行顺序说明二进网格舍入如何在各个阶段维持多项式位长。

## 不作舍入时，牛顿迭代的分母可以多大

在讨论舍入方案之前，先看一个只有一条边的例子，说明为什么早期采用精确牛顿迭代的求解器尽管算术运算次数为 $\widetilde O((|V|+|E|)^{9/2})$，却可能在单个有理数上产生超多项式位长。

取两个各含三个终端的组，在图上只放一条连接异组终端的零容量边，其余顶点均为孤立点，记总顶点数为 $v$。该图的容量向量恒为零（即便在一般整数容量入口下将容量翻倍，结果仍为零向量），因此输入容量的编码长度仅为常数。然而，早期精确迭代算法在首次求最优边长时，仍须将缩放参数取为 $256$，对目标为零的稀疏系统求值，并从得到的解中确定势的标号。这一步计入算法的运算次数。[零容量图上的第一次求值](../lean/Multiflow/Optimization/Pricing/DoubleCliqueZeroQueryReachability.lean) · [一般容量入口](../lean/Multiflow/Optimization/Pricing/DoubleCliqueZeroQueryGeneral.lean)

记这条唯一供给边的边长变量为 $x$。由于其两端点均为终端、端点势已固定，所有涉及 $x$ 的约束都与其他坐标完全解耦：盒约束贡献松弛量 $x$ 与 $8-x$，表示终端度量的五个坐标各贡献一对松弛量 $x-1$ 与 $x+1$，故可行域满足 $1 < x < 8$。在零目标下，牛顿方程对应 $x$ 坐标的右端项为

$$S(x) = \frac{1}{x} - \frac{1}{8-x} + \frac{5}{x-1} + \frac{5}{x+1},$$

而对应的 Hessian 对角元 $H(x)$ 为上述各松弛量倒数平方的带重数之和。通分后，$S(x)$ 的分子为 $-2(6x^3 - 44x^2 - x + 4)$，公分母为 $x(8-x)(x-1)(x+1)$。齐次化后在模 $11$ 下即可检验该三次多项式无有理根；因此，若 $x = a/b$ 为既约分数，清分母后的非零整数绝对值至少为 $1$。结合各松弛量均不超过 $9$，整个牛顿步的减量平方 $E$ 满足下界

$$E \ge \frac{S(x)^2}{H(x)} \ge \frac{4}{12 \cdot 9^6 \, b^6}.$$

[非零整数的绝对值下界](../lean/Multiflow/Complexity/Pricing/DoubleCliqueExactNewtonDenominator.lean) · [代入零容量网络的证明](../lean/Multiflow/Complexity/Pricing/DoubleCliqueEdgeBarrierWitness.lean)

进入最后一组牛顿迭代时，初始减量平方满足 $E_0 \le 1/64$；由于目标为零，放大目标权重后仍为零，每一步精确牛顿迭代都满足二次收敛 $E_{i+1} \le E_i^2$，从而 $E_i \le (1/64)^{2^i}$。将其与上述关于分母 $b$ 的下界联立，可知第 $i$ 步的既约分母至少占 $2^i - 3$ 个二进制位。由于该阶段至少执行 $\lfloor\sqrt{12+10v}\rfloor$ 步，Lean 定理 `no_polynomial_denominator` 由此证明：对任意常数 $C$ 与次数 $d$，这一族实例中总存在网络，使实际输出中该边分母的位数超过 $C(1+|V|+|E|)^d$，从而超过任何关于二进制输入编码长度的固定多项式。[分母位长超多项式下界](../lean/Multiflow/Complexity/Pricing/DoubleCliqueNewtonBitObstruction.lean) · [按输入编码长度计的下界](../lean/Multiflow/Complexity/Registers/DoubleCliqueInputEncodingBits.lean)

## 稀疏系统的求值与牛顿步后的舍入

为了防止分母在迭代中反复平方，论文附录 B 对应的舍入求值算法在每一步牛顿迭代之后，都将坐标舍入到间距为 $2^{-k}$ 的二进网格上。网格上的任意数均可写为 $m / 2^k$，其既约分母至多占 $k+1$ 位。对区间 $[0,8]$ 内的坐标，分子绝对值至多占 $k+4$ 位。

舍入面临的核心难点在于：网格若太粗，点可能越出可行域，或破坏下一步牛顿迭代的二次收敛。为此，算法利用同一个固定的严格可行起点代入对偶恒等式，统一控制所有约束行松弛量的倒数，从而仅根据约束行数与当前目标大小就能算出足够精细的公共网格精度 $k$。具体执行时，算法在盒区间内通过逐位二分完成舍入：取 $k$ 位小数时，每个坐标仅需 $3(k+3)$ 次算术运算与比较，且二分过程中的每个中点都具有显式位长界。[二分舍入证明](../lean/Multiflow/Optimization/Rounding/DoubleCliqueDyadicBisection.lean) · [网格精度界](../lean/Multiflow/Complexity/Pricing/DoubleCliqueBarrierPrecision.lean) · [舍入扰动稳定性](../lean/Multiflow/Complexity/Rounding/DoubleCliqueRoundStability.lean)

在这一精度控制下，算法先沿中心路径减小初始目标的系数，然后换成给定目标并逐步增大其系数。每次迭代都保持严格可行，也满足中心路径的邻域条件，且最终目标间隙严格小于 $1/2$。在最后一次舍入后，算法同时读出最优势函数以及满足精确驻点等式的非负行乘子，再将行乘子合成为边流量、按图规模决定的公共网格量化并提取原图路径。Lean 证明，求值过程中各中间有理数的位长由图规模、目标系数位长和缩放参数位长的一个多项式控制，该界包括共轭梯度法计算点积时的部分和、稀疏矩阵向量乘与步长除法，覆盖舍入前的牛顿更新与放大取整，也覆盖乘子累加、二的幂逐位量化以及距离阈值比较。当目标系数的范数与误差容限的倒数均由图规模的多项式控制时，一次求值连同二分舍入共需 $\widetilde O(D^{5/2})$ 次有理数运算与比较，其中 $D = (1+r)(1+|V|+|E|)$，$r$ 为度量坐标数；选择公共网格精度的整数运算同样单独核验。[两个目标下的牛顿迭代与舍入](../lean/Multiflow/Complexity/RoundedPricing/DoubleCliqueRoundedSchedule.lean) · [从最后一次迭代求出边长和乘子](../lean/Multiflow/Complexity/RoundedPricing/DoubleCliqueRoundedPriceCertificate.lean) · [共轭梯度中间量](../lean/Multiflow/Complexity/Pricing/DoubleCliqueCGTraceBits.lean) · [两次舍入之间的中间有理数](../lean/Multiflow/Complexity/RoundedPricing/DoubleCliqueRoundedNewtonTrace.lean) · [乘子合成与路径提取](../lean/Multiflow/Complexity/RoundedPricing/DoubleCliqueRoundedGridReply.lean) · [单次查询运算与精度开销](../lean/Multiflow/Complexity/RoundedPricing/DoubleCliqueRoundedMeshCost.lean) · [一次求值中的有理数运算](../lean/Multiflow/Complexity/Pricing/DoubleCliquePricingRunWrites.lean)

## 从原容量到原图路径的位长界

算法先在原容量上求最优边长并恢复最优路径流，再把大容量实例分解为有界容量子问题。下面分别说明这些计算以及小终端组和固定需求情形的位长界。

### 在原容量上求最优边长

由于原图输入容量可能很大，外层搜索每一轮都将容量向量投影到已找到的路径向量与余量向量所张成的子空间上，从投影的剩余向量构造较小的整数容量，再用这些容量求值；每新加入一列便重新执行一次 Gram–Schmidt 正交化。为了防止反复正交化导致分母膨胀，注意到所有原始路径向量与余量向量的元素仅取值于 $\{0, 1, 2\}$，将投影展开回原始整数列后，所有系数共享同一个公分母——这些列的 Gram 行列式，其大小仅由图规模决定。由此，投影系数、点积部分和、向量更新、下一次查询构造以及候选列筛选（包括被否决的候选）均具有多项式位长界。将整个求最优边长的各步开销相加，设 $s = 1 + |V| + |E|$，总运算次数为 $O(s^4(1+\lceil\log_2 s\rceil)^6)$，与容量数值大小无关。[完整求解器定义与正确性](../lean/Multiflow/Complexity/RoundedPricing/DoubleCliqueRoundedOriginalSolver.lean) · [Gram 行列式界](../lean/Multiflow/Complexity/Pricing/DoubleCliqueProjectionGramBits.lean) · [外层投影搜索位长](../lean/Multiflow/Complexity/Pricing/DoubleCliqueProjectionSearchBits.lean) · [求最优边长所需的运算次数](../lean/Multiflow/Complexity/RoundedPricing/DoubleCliqueRoundedOracleCost.lean) · [查询与乘子输入](../lean/Multiflow/Complexity/Pricing/DoubleCliqueProjectionInputBits.lean) · [迭代标量参数](../lean/Multiflow/Complexity/Registers/DoubleCliqueRecursiveScalarInput.lean) · [计算势的标号与费用](../lean/Multiflow/Complexity/Registers/DoubleCliqueOriginalScalarRead.lean) · [路径逐条提取](../lean/Multiflow/Complexity/Registers/DoubleCliqueGridPeelingBits.lean) · [求原图最优边长时的中间量](../lean/Multiflow/Complexity/Registers/DoubleCliqueOriginalSearchWrites.lean) · [选择阈值时用到的数](../lean/Multiflow/Complexity/Pricing/DoubleCliqueThresholdExecution.lean) · [候选列实际读取](../lean/Multiflow/Complexity/RoundedPricing/DoubleCliqueRoundedActualReads.lean) · [求最优边长的全部运算](../lean/Multiflow/Complexity/RoundedPricing/DoubleCliqueRoundedOpeningExecution.lean)

### 从取等的约束恢复非负路径流

得到最优边长后，算法在对应的紧约束方程组上先选取线性无关列求出一个精确解，再利用第二套牛顿迭代将其中可能出现的负系数修正为非负流量。这里的额外困难在于，原变量与对偶变量各自必须精确满足一组仿射线性等式，直接逐坐标舍入会破坏等式约束。

算法的做法是以固定的可行起点为基准，先将本步相对起点的位移舍入到二进网格，再分别利用预先构造并缓存的投影矩阵 $P$，把原变量位移写为 $x_i - (Px)_i$ 加回基点、把对偶变量位移直接投影后加回基点，从而严格保持所有仿射等式，同时将坐标误差控制在 $s \, 2^{-k}$ 以内（$s$ 为投影空间维数）。在多轮修正中，每轮待查方向均先裁剪至固定范围，返回的修正量具有仅依赖紧约束系统大小的公分母，更新当前系数时旧公分母只出现一次，因此每轮至多使分母位数增加一个仅依赖图规模的量，且总轮数不超过系数个数。

修正得到非负解后，算法通过最小比值消元逐步删去冗余列，直至剩余列线性无关。若第 $p$ 个坐标取到最小比值、消元方向为 $w$，则新坐标为 $x_i - x_p (w_i / w_p)$，其中比值 $w_i / w_p$ 仅由本轮选出的整数列决定，故旧公分母同样只出现一次。Lean 全程跟踪了初始系数的余子式与消元求解、对初始负坐标的检验、缓存投影矩阵构造、牛顿步与舍入写入、候选坐标比较以及最终验证剩余列线性无关。[仿射等式与误差界](../lean/Multiflow/Optimization/Rounding/DoubleCliqueRepairAffineRounding.lean) · [修复阶段收敛性](../lean/Multiflow/Complexity/RoundedPricing/DoubleCliqueRoundedRepairPhase.lean) · [二分比较舍入](../lean/Multiflow/Optimization/Rounding/DoubleCliqueRepairComparisonGrid.lean) · [修正负坐标时牛顿迭代的中间量](../lean/Multiflow/Complexity/Rounding/DoubleCliqueRepairPhaseTrace.lean) · [从近似解求精确修正量](../lean/Multiflow/Complexity/Rounding/DoubleCliqueRepairTrialPointBits.lean) · [跨轮公分母界](../lean/Multiflow/Complexity/Rounding/DoubleCliqueProtectedReaderBits.lean) · [缓存投影矩阵位长](../lean/Multiflow/Complexity/Rounding/DoubleCliqueCachedRepairProjectionBits.lean) · [原容量到最终证书](../lean/Multiflow/Complexity/Registers/DoubleCliqueOriginalRecoveryBits.lean) · [最小比值消元算术](../lean/Multiflow/Complexity/Rounding/DoubleCliqueSupportPivotBits.lean) · [用余子式求线性方程组的解](../lean/Multiflow/Complexity/Rounding/DoubleCliqueCompactRecoveryBits.lean) · [允许负坐标的初始解](../lean/Multiflow/Complexity/Rounding/DoubleCliqueSignedAnchorInput.lean) · [检验初始解的负坐标](../lean/Multiflow/Complexity/Rounding/DoubleCliqueRepairGuardBits.lean) · [构造投影矩阵的输入](../lean/Multiflow/Complexity/Rounding/DoubleCliqueRepairCacheInput.lean) · [下一迭代点的坐标位长](../lean/Multiflow/Complexity/Rounding/DoubleCliqueRepairResetWrites.lean) · [计算修正量并更新坐标](../lean/Multiflow/Complexity/Rounding/DoubleCliqueSignCorrectionTrace.lean) · [坐标选择比较](../lean/Multiflow/Complexity/Rounding/DoubleCliqueSignSelectionReads.lean) · [消去线性相关的列](../lean/Multiflow/Complexity/Rounding/DoubleCliqueSupportExecution.lean) · [舍入与投影中的中间量](../lean/Multiflow/Complexity/Rounding/DoubleCliqueRepairExecutionWrites.lean) · [逐列建立投影矩阵](../lean/Multiflow/Complexity/Rounding/DoubleCliqueRepairCacheExecution.lean) · [负坐标修正的初始点](../lean/Multiflow/Optimization/Rounding/DoubleCliqueRepairStartExecution.lean) · [每轮修正的中间量](../lean/Multiflow/Complexity/Rounding/DoubleCliqueRepairLoopExecution.lean) · [从初始解到非负解的各次修正](../lean/Multiflow/Complexity/Rounding/DoubleCliqueSignExecutionSpine.lean)

### 从大容量实例到单位图

设表 1 给出的分母为 $k$。若恢复出的每条路径流量已经是 $1/k$ 的整数倍，算法直接返回最优流。否则，锥分解把容量向量分解为若干子问题的容量向量之和，各项按整数重数计入，各子问题共享同一最优边长。在每个子问题中，算法留出路径流量的整数部分，将每条边的剩余容量压到至多 $m+1$，其中 $m$ 是原图边数。随后构造单位图，还原求得的流，加回预留流量，再按重数合并各子问题的解。对一般整数容量，先将输入容量翻倍，最后把所得流减半，即得四分之一整数流。

在锥分解过程中，设初始路径系数共享分母 $D$，则加入剩余容量后所有数共用分母 $2D$。算法逐列插入并借助线性相关关系消去多余列，始终维持线性无关的整数列表示同一容量向量；因此每次换基后，每个目标坐标的既约分母均整除当前整数列的行列式，不会随插入次数连乘膨胀。记 $m = |E|$、最大容量不超过 $2^B$、$H = m(1 + \lceil\log_2 m\rceil)$，则换基过程中分子绝对值与分母均不超过 $2^{B+H}$。当行列式降为 $1$ 时锥分解直接终止并逐层回代；选乘子时的两侧估值与欧几里得下取整求和亦均纳入核算。

在每个单位容量子问题中，算法通过舍入求值来测试一个内点的三种分裂、求解删桥后的两侧，以及在切边流量份额已固定的分量中配对路径片段。当中心势是唯一最优势时，若所有内点的三种分裂都严格降值，内点子图就必有桥，算法随即沿桥递归。Lean 从原图容量出发界定了送入递归的子问题规模与次数，并覆盖了顶点分裂的配对检验、桥的四种情形、切边份额已固定的分量列表、路径片段配对与度数约化（含所有被否决的候选配对）以及写回原图时的路径乘法。回到原图后，每条输出路径（包括边上累加的部分负载）的既约分子至多比其所经边容量 $c_e$ 多占两位，既约分母至多占三位，且输出路径总值与对偶费用在通分后的比较同样有显式位长界。[具体舍入求解器](../lean/RoundedBitSolver.lean) · [从原容量到最终输出](../lean/RoundedBitBounds.lean) · [容量分解位长](../lean/Multiflow/Complexity/Registers/DoubleCliqueCapacityDecompositionBits.lean) · [按整数重数合并路径流量](../lean/Multiflow/Complexity/Registers/DoubleCliqueFinalOutputBits.lean) · [路径向量与未用容量](../lean/Multiflow/Complexity/Pricing/DoubleCliqueInitialPoolBits.lean) · [逐列消元位长](../lean/Multiflow/Complexity/Registers/DoubleCliqueConeSupportStreamBits.lean) · [换基位长](../lean/Multiflow/Complexity/Registers/DoubleCliqueConeExchangeBits.lean) · [乘子选择位长](../lean/Multiflow/Optimization/IntegerArithmetic/DoubleCliqueFastFloorBits.lean) · [递归输入规模界](../lean/Multiflow/Algorithm/CapacityDecomposition/DoubleCliqueGeneratorRootBits.lean) · [子图上求值的位长界](../lean/Multiflow/Complexity/Recursion/DoubleCliqueLeafProbeBounds.lean) · [递归中间有理数](../lean/Multiflow/Complexity/Registers/DoubleCliqueRecursiveRegisterScope.lean) · [容量分解中换基所用的数](../lean/Multiflow/Optimization/SupportReduction/DoubleCliqueConeInputRegisters.lean) · [子图上求值所用的数](../lean/Multiflow/Complexity/Registers/DoubleCliqueRecursiveInputRegisters.lean) · [配对路径片段时的求值](../lean/Multiflow/Complexity/Recursion/DoubleCliqueRoadPriceVisits.lean) · [输出路径位长](../lean/Multiflow/Complexity/Registers/DoubleCliquePathBitSize.lean) · [顶点分裂的配对检验记录](../lean/Multiflow/Complexity/Arithmetic/DoubleCliqueForkPriceVisits.lean) · [乘子搜索执行记录](../lean/Multiflow/Complexity/Registers/DoubleCliqueConeMultiplierExecution.lean) · [锥分解回代与筛选](../lean/Multiflow/Complexity/Registers/DoubleCliqueConePivotExecution.lean) · [舍入求解器使用的桥存在性证明](../lean/Multiflow/Complexity/RoundedRecursion/DoubleCliqueRoundedMixedDriver.lean#L23) · [桥与分量递归访问](../lean/Multiflow/Complexity/RoundedRecursion/DoubleCliqueRoundedFrameVisits.lean) · [切边份额已固定的分量列表访问](../lean/Multiflow/Complexity/RoundedLeaves/DoubleCliqueRoundedCatalogVisits.lean) · [内点偶度格的基上的整数运算](../lean/Multiflow/Algorithm/TerminalCuts/DoubleCliqueCachedParityInput.lean) · [稀疏系统求值与容量分解中的运算](../lean/Multiflow/Complexity/Pricing/DoubleCliquePricePrimitiveExecution.lean) · [路径流量未满足分母要求时的容量分解](../lean/Multiflow/Complexity/RoundedRecursion/DoubleCliqueRoundedFallbackExecution.lean)

### 较小终端组至多有两个终端的情形与两个不交三角形上的固定需求

当较小终端组至多有两个终端时（$\min(p,q) \le 2$），算法按需交换两组，或在单终端组中补入一个孤立终端，同时保留原图每条边的编号。随后，$K_{2,r}$ 情形的算法从稀疏最优性证书出发，在每个单位子问题上构造整数配对；一般整数容量先翻倍以得半整数流。若总终端数至多为 $3$，程序再对原图的带符号的边流量作整数舍入与路径分解，至多耗费 $180(1+|V|+|E|)^4$ 次运算并返回至多 $|E|$ 条整数路径。对于需求图 $K_3+K_3$ 上的六项固定需求，算法还需构造增广图、检验是否达到目标值并在原图上恢复各条路径的有理数流量，所有步骤的位长由原图顶点数、边数及最大容量与最大需求位长的同一多项式控制。[$K_{2,r}$ 情形的舍入算法](../lean/Multiflow/Complexity/RoundedPricing/DoubleCliqueRoundedTwoPole.lean) · [映回原图路径](../lean/Multiflow/Complexity/Arithmetic/DoubleCliqueSharpPaddingWork.lean) · [路径度量的整数流构造](../lean/Multiflow/Algorithm/LineMetrics/DoubleCliqueSharpLineWork.lean) · [小终端组情形的中间有理数位长](../lean/RoundedSharpBounds.lean) · [两组各至少有三个终端时的算法](../lean/RoundedSharpLarge.lean) · [原图对偶边长输出](../lean/Multiflow/Complexity/RoundedPricing/DoubleCliqueRoundedDualOutput.lean) · [论文附录 B](../paper/pdf/multiflow-en.pdf#page=32) · [六项固定需求有理输出](../lean/RoundedFixedTriangleRational.lean#L119)

## 原图上运算次数与位长的总界

为了让位长界在算法开始前即可直接按原始输入表述，令 $B$ 为原图最大容量的二进制位数（无边或容量全为零时取 $B=0$），记 $S = 2 + |V| + |E| + B$，并记 $N = 3 + |V| + |E|$。Lean 建立了统一覆盖全部终端组规模与内点欧拉条件及任意整数容量两种情形的位长界：

- **统一位长界**：存在绝对常数 $C, k$，使得上述全部计算步骤中每个有理数的既约分子与分母（以及底层有理数运算约分前的整数乘积与和）至多占用 $C S^k$ 个二进制位。Lean 对递归中每次超过位长界的求值计数，并证明总数为零。
- **原图上的最优路径流、对偶边长与运算次数**：对所有 $p,q \ge 1$，公开入口在同一次运行中返回至多 $5|E|^2$ 条原图路径，各路径流量满足表 1 的分母要求。算法还输出对偶边长，其两倍取值落在 $\{0,1,2,3,4\}$ 中。流的价值等于对偶费用，总运算次数至多为 $C N^4(\lfloor\sqrt N\rfloor+1)(1+\lceil\log_2 N\rceil)^{13}$。

[统一定理 RoundedPaperAlgorithm](../lean/RoundedPaperAlgorithm.lean) · [表 1 的分母与同一次运行的运算次数](../lean/RoundedSharpWork.lean) · [半整数与四分之一整数算术界](../lean/RoundedBitWork.lean) · [递归单位子问题开销](../lean/Multiflow/Complexity/RoundedRecursion/DoubleCliqueRoundedUnitWork.lean) · [原问题与对偶输出](../lean/RoundedCertifiedOutput.lean) · [较小终端组至多有两个终端时的分母](../lean/RoundedSharpSpectrum.lean) · [从输入到输出的中间有理数](../lean/RoundedExecution.lean) · [递归中的各次求值](../lean/RoundedWholePricing.lean) · [定理覆盖范围](../lean/Multiflow/Complexity/RoundedPricing/DoubleCliqueRoundedRunBounds.lean) · [有理数底层运算位长](../lean/Multiflow/Complexity/Registers/DoubleCliqueRatPrimitiveBits.lean)

## 核验命令

在仓库根目录运行 `lake build`，即可核验使用舍入的算法、各中间有理数的位长界以及编译后的函数调用。[核验指南](VERIFY.zh-CN.md)

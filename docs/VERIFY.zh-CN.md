# Lean 形式化证明核验指南

[English](VERIFY.md) · [如何读 Lean 主定理](MAIN_THEOREM.zh-CN.md) · [论文结论与 Lean 对照](PAPER_TO_LEAN.zh-CN.md)

本指南介绍如何核验本仓库中的 Lean 4 形式化证明，包括：

- 论文定理 3.1 与表 1 中全部终端组规模的分数度分类（`Multiflow.DoubleClique.exact_spectrum`）；
- 需求图 $K_3+K_3$ 上固定需求的分数度与求解算法（`fixed_triangle_exact` 及 `RoundedFixedTriangle`）；
- 使用舍入的强多项式算法的正确性、算术运算次数与中间有理数位长界；
- 附录 C 引理 C.6 中 $366$ 种相邻内点的局部情形的内核枚举验证。

你可以直接在 GitHub 上查阅自动生成的核验日志，也可以在本地从源码完整重编并交互式查询每条定理及其公理。[论文定理 3.1](../paper/pdf/multiflow-en.pdf#page=6) · [主定理源码](../lean/Multiflow/Results/Fractionality/DoubleCliqueExact.lean#L11)

## 在 GitHub 上查阅核验报告

在仓库的 **Actions** 页面找到对应提交上运行成功的 **Lean paper release** 工作流，下载名称以 `lean-release-` 开头的核验报告。`commit.txt` 记录本次核验的 Git 提交号。在 `verification.log` 中搜索 `Multiflow.DoubleClique.exact_spectrum:`，可以看到这条定理的证明用了哪些公理。若要查看完整的定理陈述，可运行下文第一组 Lean 查询命令。[论文结论与 Lean 对照](PAPER_TO_LEAN.zh-CN.md) · [核验工作流配置](../.github/workflows/lean-release.yml)

## 本地构建

安装 Git 和 elan 后，在仓库根目录运行以下命令。elan 会选择本项目固定的 Lean 4.19.0。第一条命令下载相应版本的 mathlib 编译缓存。第二条编译主定理、引理 C.6、求解器及其中间有理数位长定理，并执行公理核验和编译后的调用检查。[安装 elan](https://lean-lang.org/install/) · [Lean 版本](../lean-toolchain) · [依赖版本](../lake-manifest.json)

```sh
lake exe cache get
lake build
```

## 在 Lean 中查询主定理与公理

构建后，在仓库根目录运行下列示例。`lake env` 让 Lean 使用本项目及其依赖。在两个 `LEAN` 标记之间，`import` 载入模块，`#check` 显示定理的前提与结论，`#print axioms` 列出证明所用的公理。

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

第一条输出 `exact_spectrum` 中，`n` 和 `m` 对应两个终端组的规模 $p$ 与 $q$；当两组各有至少三个终端时，`denominators n m` 取值 `(2, 4)`，而 `ExactSpectrum` 中的两个 `IsLeast` 子句分别断言 $2$ 与 $4$ 是内点欧拉条件及一般整数容量下对所有实例都适用的最小正分母。后三条 `#check` 则分别对应需求图 $K_3+K_3$ 上固定需求的分数度、一般容量算法的最优性与算术运算次数保证，以及该运算次数的渐近上界。[分母与最小性定义](../lean/Multiflow/Results/Fractionality/DoubleCliqueSpectrum.lean#L10-L15)

`PaperClaims` 逐项检查选定的公开声明，再汇总检查该入口已导入的项目定理和公理。允许的公理有 `propext`、`Classical.choice` 和 `Quot.sound`。定理写明的前提可在 `#check` 打印的类型中查看，例如推论 3.3 所用的 Hirai 定理 7.5(1) 给出的偶数分母转移。[公理审计](../lean/PaperClaims.lean) · [推论 3.3 的形式化范围](PAPER_TO_LEAN.zh-CN.md)

## 查询舍入求解器的输出、运算界与位长界

若要进一步核对定理 3.4 以及需求图 $K_3+K_3$ 六项固定需求的构造算法，可在完整构建后运行以下命令。其中 `open Multiflow.DoubleClique` 用于省去公共命名空间前缀；前两条定理给出加权最大多商品流算法同一次运行的最优性、路径数、算术运算界及中间有理数位长界，后三条定理则给出六项固定需求的可行性判定、含路径恢复在内的算术运算界以及全过程位长界。[加权算法证书](../lean/RoundedSharpWork.lean#L147) · [六项固定需求的中间有理数位长](../lean/RoundedFixedTriangleExecution.lean#L105)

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

上面的 Lean 定理给出了算法的算术运算次数和中间有理数的位长界。编译时还会在编译器的中间表示（IR）中检查函数之间的调用关系。如果从算法入口出发，有一串能按函数名追踪的调用绕过了已经分析的步骤，直接到达检查范围内的有理数运算，构建就会报错，并列出这串调用。对于作为参数传入的函数，调用关系中有时看不出运行时会执行哪个函数，因此核验程序还从若干这样的函数各自的入口进行检查。[编译后的函数调用](../lean/RoundedBitCoverage.lean#L4-L13) · [对作为参数传入的函数的检查](../lean/RoundedSharpCoverage.lean#L7-L9)

## 查询引理 C.6 的相邻内点的枚举核验

完整构建后，运行以下命令可单独核对附录 C 引理 C.6 的形式化证明。第一条定理核对论文表中的六组分类计数（相邻内点有一条终端边时合计 $333$ 类，有两条时合计 $33$ 类）；第二条定理通过 Lean 内核计算逐一验证每个代表模式均导出矛盾；第三条定理则将这一有限枚举用于证明原图上每条内部边都满足引理 C.6 的结论。[引理 C.6 审核入口](../lean/CheckDoubleStar.lean) · [模式分类计数](../lean/Multiflow/Center/AdjacentVertices/DoubleStarPatternsCensus.lean) · [原图上的局部证明](../lean/Multiflow/Center/AdjacentVertices/DoubleStarPhysicalExclusion.lean)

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

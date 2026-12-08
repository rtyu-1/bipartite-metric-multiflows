# Lean 4 形式化证明工程

[English](README.md) · [仓库首页](../README.zh-CN.md)

本目录存放论文主定理与辅助引理的 Lean 4 形式化源码。如果你希望从顶层命题开始核对论文结果，最直接的入口是主定理 `exact_spectrum`，它给出了完全二部图度量加权最大多商品流在全部终端组规模下的分数度；配套的[主定理导读](../docs/MAIN_THEOREM.zh-CN.md)会逐层展开其中的定义，帮助你从终端分组一直读到每条路径上的流量约束。[主定理源码](Multiflow/Results/Fractionality/DoubleCliqueExact.lean#L11)

## 按论文内容查找源码

在 Lean 中写 `import Multiflow` 即可载入主库。[PaperClaims.lean](PaperClaims.lean) 汇集论文的主要结论，并检查这些证明所用的公理。要看某一步的证明，可以按下表进入相应目录。

| 源码目录 | 内容 |
| --- | --- |
| [Model](Multiflow/Model) | 网络、路径、多商品流及最优值的对偶刻画。 |
| [Existence](Multiflow/Existence) | 顶点分裂、网络分解，以及如何把各部分的流接回原图。 |
| [Center](Multiflow/Center) | 唯一最优势把所有内点都映到中心时的无桥情形。引理 C.6 可直接查看 [366 种情形的枚举核验](CheckDoubleStar.lean)和[原图上相邻内点处的比较](DoubleStarPhysical.lean#L132)。将终端边配对可得[第 7 节的保值分裂](Multiflow/Center/AdjacentVertices/SectionSevenSplit.lean#L157)。 |
| [Results](Multiflow/Results) | 分数度分类与[双三角上的固定需求](Multiflow/Results/Fractionality/DoubleCliqueExact.lean#L47)。无权问题中，[各条路径流量的分母界](Multiflow/Results/Unweighted/DoubleCliqueHiraiSpectrum.lean#L8)以 Hirai 的定理 7.5(1) 为前提，[最优总流量的分母界](Multiflow/Results/Unweighted/DoubleCliqueUnweightedValueGrid.lean#L105)已无条件形式化。 |
| [Algorithm](Multiflow/Algorithm) | 大容量的分解、所得子问题的求解，以及如何恢复原图上的路径。 |
| [Optimization](Multiflow/Optimization) | 最优对偶边长的计算，包括其中用到的线性方程组与舍入步骤。 |
| [Complexity](Multiflow/Complexity) | 算术运算次数与中间量的位长。求解器返回的结果见[加权最大多商品流算法](RoundedSharpWork.lean#L164)和[六项固定需求的算法](RoundedFixedTriangleRational.lean#L119)。 |

## 本地核验

从仓库根目录运行以下命令，可编译本目录中的证明与求解器，并检查公开定理所用的公理。[核验及查询示例](../docs/VERIFY.zh-CN.md) · [按论文编号查引理](../docs/LEMMA_INDEX.zh-CN.md)

```sh
lake exe cache get
lake build
```

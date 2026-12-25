# 100 个不同半径球的最小长方体装箱

## 问题

将半径分别为 1, 2, …, 100 的 100 个球放入三边长度均可变化的长方体。球允许相切，但内部不得重叠，且每个球必须完全位于箱内。求容器的最小体积。

记三边为 $`L=(a,b,c)`$，第 $`i`$ 个球心为 $`p_i`$。目标是最小化 $`V=abc`$，约束为

```math
\begin{aligned}
i &\le (p_i)_k\le L_k-i, && k=1,2,3, \\
\lVert p_i-p_j\rVert_2^2 &\ge (i+j)^2, && i\ne j.
\end{aligned}
```

## 当前结果

以下结果具有不同的验证范围。**尚未证明全局最优。**

| 结果 | 体积 | 证据 |
| --- | ---: | --- |
| 完整形式化下界 | > 142,589,493.333810998979114304 | [Lean 主定理](proof/BetterBound.lean) |
| 更强的计算辅助下界 | > 148,103,732.819879194112 | [数学推导](proof/hybrid-proof.md)与[精确有理数核验](proof/hybrid_check.py)；仍有未形式化的几何前提 |
| 离线构造的长方体上界 | 不超过 171,623,966.363542256850762894 | [球心坐标](packing/box.csv)，整数精确验证 |
| 离线构造的正方体上界 | 171,702,906.136574504592421457 | [球心坐标](packing/cube.csv)，边长 555.809393 |

两个下界对应的等效立方体边长分别为 522.431284 和 529.0808。

独立离线长方体构造的三边为 561.947017、553.965453、551.315094，填充率约为 62.2434%。

作为独立参考，[AM Packing Benchmarks](https://github.com/muellan/packing#3d-benchmark-instances) 提供相同实例的 [长方体构造](https://github.com/muellan/packing/blob/d403acb58213133f3c8e20bec4d896a2adf4116c/min-Cuboid/min-Cuboid%28Sphere%29/r%28i%29%3Di/scbn100_169539891.4326455838.pac)。其原始坐标因数值误差存在极微小重叠；将球心坐标与箱体尺寸统一乘以 1.000002（球半径不变）后，通过精确整数比较，可得到体积小于 169,540,909 的合法构造。因此目前已核验的公开参考上界为 $`V_{\min}<169540909`$，优于本仓库的独立构造。外部参考数据没有收录在本仓库中，其修正不在下述 `verify.py` 的验证范围内。这仍不是全局最优证明。

## 证明

- [完整数学推导：球壳及墙面修正](proof/shell-proof.md)
- [更强的计算辅助推导](proof/hybrid-proof.md)

Lean 的完整主定理 `Hundred.better_bound` 的唯一专门数学前提为 `Hundred.Packing L p`，包含上述箱内约束及不重叠约束。其公理依赖仅为 `propext`、`Classical.choice`、`Quot.sound`。另有 `Hundred.hybrid_conditional`，需额外假设 `HybridLaws` 中的三项几何不等式；不能将它视为 529.0808³ 的无条件形式化证明。

| Lean 文件 | 内容 |
| --- | --- |
| [Packing.lean](proof/Packing.lean) | 基础几何、装箱定义与较弱下界 |
| [ShellBound.lean](proof/ShellBound.lean) | 球壳、球冠交叠与第一版全局下界 |
| [BetterBound.lean](proof/BetterBound.lean) | 改进墙面估计及完整主定理 |
| [Hybrid.lean](proof/Hybrid.lean) | 变膨胀两球引理、有限求和与有额外前提的更强结论 |

## 复现

以下步骤分别用于形式化证明和 Python 几何证书。若只验证球心坐标，可以不安装 Lean 或 Mathlib。

从 `sphere-packing-100/` 执行：

### 形式化证明与有理数证书

需要 [Lean 4.24.0](https://lean-lang.org/)（推荐通过 elan 安装）及 Python 3。首次运行需要下载锁定版本的 Mathlib 依赖及缓存，可能占用较多空间。

```sh
cd proof
lake exe cache get
lake build
python hybrid_check.py
```

`lake build` 编译四个证明模块；文件末尾的 `#print axioms` 打印主要定理的公理依赖。`hybrid_check.py` 使用整数和有理数核算数值，重新比对 Lean 中的整数表，但不能替代几何推导。

Windows 下也可在 `proof/` 运行 `./check.ps1`；如已有相同版本且已构建的 Mathlib，可使用 `-Mathlib` 指定其路径，避免重复下载。

### 可行构造验证

仅需 Python 3，无第三方依赖。从 `sphere-packing-100/` 执行：

```sh
cd packing
python verify.py
```

`verify.py` 对每个构造验证 100 个半径、4,950 对球间距及 600 项边界约束，并打印精确体积。

### 自动验证

[课题验证配置](verify.json) 由仓库统一的 GitHub Actions 调度：构建锁定版本的 Lean 项目，检查 [Audit.lean](proof/Audit.lean) 中指定定理的公理依赖和完整下界的定理类型，再核验有理数证书与两种装箱坐标。条件定理的公理审计不代表其额外几何前提已形式化。

## 构造展示

- 下载并在浏览器中打开 [交互式 HTML 模型](packing/model.html)，支持旋转、三轴剖切及半径筛选。
- [长方体 GLB](packing/box.glb) · [正方体 GLB](packing/cube.glb)。
- 几何证书以 CSV 为准，三维模型仅用于展示。

## 参考文献

- G. Kuperberg、O. Schramm, [Average kissing numbers for non-congruent sphere packings](https://arxiv.org/abs/math/9405218), 1994. 球面帽计数方法的启发来源。
- [AM Packing Benchmarks](https://github.com/muellan/packing)，独立数值基准。

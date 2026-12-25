# 半径为 1 至 100 的球的最小体积长方体装箱

**摘要**　研究一百个半径互异的球在任意长宽比的长方体中的装填问题。仅考虑半径最大的 67 个球，球壳法给出经 Lean 形式化的下界 $`522.431284^3`$。允许膨胀量随半径变化，并以截面幂图估计边界损失，可得计算辅助下界 $`529.0808^3`$。结合经缩放修正的公开构造，得到

```math
148103732.819879194112 < V_{\min} < 169540909.
```

**关键词**　球堆积，体积下界，幂图，计算辅助证明

## 1. 问题的表述

设箱体边长为 $`L=(a,b,c)`$，半径为 $`i`$ 的球的球心为 $`p_i\in\mathbb R^3`$。允许球与球、球与箱壁相切。在所有满足下列约束的构造中，求 $`V_{\min}=\min_{L,p}abc`$。

每个球均须位于箱内，即

```math
i\le (p_i)_k\le L_k-i
\qquad (1\le i\le100,\ 1\le k\le3).
```

任意两球的内部互不相交，即

```math
\lVert p_i-p_j\rVert_2^2\ge(i+j)^2
\qquad (1\le i\lt j\le100).
```

最小值存在。事实上，取任一可行构造的体积为 $`U`$，只需考虑 $`abc\le U`$。最大球迫使各边至少为 200，因而各边至多为 $`U/200^2`$。球心坐标也有界，约束确定非空紧集，连续函数 $`abc`$ 在其上取得最小值。

## 2. 体积下界

**定理 1（[固定膨胀量的球壳法](proof/shell-proof.md)）**　对任意可行装箱，

```math
abc>522.431284^3=142589493.333810998979114304.
```

[装箱约束](proof/Packing.lean)、[球壳估计](proof/ShellBound.lean)和[箱壁修正](proof/BetterBound.lean)给出完整的形式化证明。`Hundred.better_bound` 的唯一几何假设为 `Packing L p`。

**定理 2（[变膨胀量与截面幂图](proof/hybrid-proof.md)）**　对任意可行装箱，

```math
abc>529.0808^3=148103732.819879194112.
```

[有理数证书](proof/hybrid_check.py)核验有限比较。[形式化推导](proof/Hybrid.lean)中的 `Hundred.hybrid_conditional` 仍假设 `HybridLaws` 的三项几何不等式。两个下界均未证明可达。

## 3. 可行构造

[AM Packing Benchmarks 的原始坐标](https://github.com/muellan/packing/blob/d403acb58213133f3c8e20bec4d896a2adf4116c/min-Cuboid/min-Cuboid%28Sphere%29/r%28i%29%3Di/scbn100_169539891.4326455838.pac)存在微小重叠。令 $`\lambda=1.000002`$，将 $`(L,p_i)`$ 替换为 $`(\lambda L,\lambda p_i)`$，保持各半径不变。对缩放后的坐标作整数比较可验证第 1 节的约束，体积 $`\lambda^3abc<169540909`$。外部数据未随文收录，以下脚本只核验表中两组独立构造。

| 坐标 | 边长 | 体积 |
| --- | --- | ---: |
| [长方体](packing/box.csv) | 561.947017 × 553.965453 × 551.315094 | 171623966.363542256850762894 |
| [正方体](packing/cube.csv) | 555.809393 × 555.809393 × 555.809393 | 171702906.136574504592421457 |

[交互模型](packing/model.html)支持剖切和半径筛选。另附[长方体模型](packing/box.glb)与[正方体模型](packing/cube.glb)，数值以 CSV 为准。

## 复现

在 `sphere-packing-100/` 目录下，使用 Python 3 标准库分别核验有理数证书和装箱坐标。

```sh
python proof/hybrid_check.py
python packing/verify.py
```

[坐标核验程序](packing/verify.py)以整数运算检查每组构造的 100 个半径、4950 对球间距及 600 项边界约束。

形式化证明使用 Lean 4.24.0 与锁定版本的 Mathlib。首次运行需下载依赖和缓存。

```sh
cd proof
lake exe cache get
lake build
lake env lean Audit.lean
```

[审计文件](proof/Audit.lean)检查定理类型和公理依赖。[自动核验](verify.json)要求列出的定理仅依赖 `propext`、`Classical.choice` 和 `Quot.sound`。Windows 下亦可在 `proof/` 运行 [check.ps1](proof/check.ps1)，用 `-Mathlib` 指定已构建的同版本依赖。

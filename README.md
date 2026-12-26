# 数学研究

[![研究课题](docs/badges/research.svg)](#研究课题) [![复现验证](docs/badges/reproduce.svg)](#复现与验证) [![自动验证](docs/badges/verify.svg)](https://github.com/GaBoron/math/actions/workflows/verify.yml) [![问题反馈](docs/badges/issues.svg)](https://github.com/GaBoron/math/issues)

## 研究课题

### [半径为 1 至 100 的球的最小体积长方体装箱](sphere-packing-100/README.md)

在长宽比不限的条件下，[球壳法](sphere-packing-100/proof/shell-proof.md)给出经 Lean 形式化的体积下界，[截面幂图法](sphere-packing-100/proof/hybrid-proof.md)进一步提高了计算辅助下界。结合[公开构造的修正](sphere-packing-100/README.md#3-可行构造)，最小体积满足

```math
529.0808^3 < V_{\min} < 169540909.
```

## 复现与验证

[复现步骤](sphere-packing-100/README.md#复现)分别列出形式化证明、有理数证书与坐标核验的适用范围。[自动验证](.github/workflows/verify.yml)按课题的 [verify.json](sphere-packing-100/verify.json) 执行。每项检查在 `steps` 中指定工作目录与命令，可用 `expected_lines` 核对输出。使用 Lean 的课题另以 `lean` 指定 Lake 项目目录。

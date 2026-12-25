# Math

[![研究课题](docs/badges/research.svg)](#研究课题) [![复现验证](docs/badges/reproduce.svg)](#复现与验证) [![问题反馈](docs/badges/issues.svg)](https://github.com/GaBoron/math/issues)

数学问题的计算探索、可验证构造与形式化证明。每个课题使用独立目录和复现环境。

## 研究课题

| 课题 | 当前进展 | 状态 |
| --- | --- | --- |
| [100 个不同半径球的最小长方体装箱](sphere-packing-100/) | Lean 严格下界 522.431284³；计算辅助下界 529.0808³ | 尚未证明全局最优 |

## 复现与验证

各课题的 README 提供问题定义、最新结果、证明材料、数据及复现步骤。形式化证明、计算辅助推导和数值构造分别标明其验证范围，不将尚未形式化的结论称为 Lean 已验证的定理。

- [百球装箱：复现步骤](sphere-packing-100/README.md#复现)

### 自动验证

[Research verification](https://github.com/GaBoron/math/actions/workflows/verify.yml) 在 main 推送和 PR 更新时识别变更的课题，按各自的 `verify.json` 执行检查；公共工作流变更或手动运行时验证全部课题。验证结果显示在 Actions 和 PR Checks 中，不自动合并 PR。

新增课题时，在独立目录中建立 README 与 [verify.json 示例](sphere-packing-100/verify.json)。`lean` 为可选的 Lake 项目相对目录，`steps` 必须列出需要执行的命令及其工作目录；`expected_lines` 可声明必须出现的核验输出。没有 Lean 的课题只需省略 `lean`。各课题独立锁定工具链和依赖。

# 光锥量子引力独立核验：版本与复跑入口

> **许可更新 · 2026-12-27**　本导航分支[列明的自有原创部分](LICENSING.md)采用 [MITNC-1.1](LICENSE)。旧授权与等秩补篇保持原样。[Lean 候选版](https://github.com/SHIN09-git/null-cone-quantum-gravity-verification/releases/tag/v0.3.0-rc.2)单独发布。

[中文原始首页](README_CN.md) · [English project README](README.md)

这里并列的是原文核验的三个版本入口，不是对原始理论的整体认证。历史发布标签、科学文件和实验基准都保留原样。本导航分支只为两个首页和新增导航页更新了文件清单。

| 要做什么 | 从哪里进入 | 范围与提示 |
| --- | --- | --- |
| 重现已发布 v0.2.0 | [正式发布](https://github.com/SHIN09-git/null-cone-quantum-gravity-verification/releases/tag/v0.2.0) · [复现指南](phase2/REPRODUCIBILITY.md) | 第 5.2 节的有限截断核验、反例和条件推导。要逐字节匹配发布记录，请用发布标签、CPython 3.12.10、固定依赖和 `--compare`。不能据此断言物理闭合或四维状态空间已经得到证明。 |
| 复跑数学和数值检查，不要求日志逐字相同 | 在发布标签的根目录运行下面的命令 | 在固定依赖下执行相同科学断言，省略 `--compare`；否则解释器补丁版本变化就可能导致环境清单不同。 |
| 查看 Lean 4 候选版 v0.3.0-rc.1 | [候选版 Release](https://github.com/SHIN09-git/null-cone-quantum-gravity-verification/releases/tag/v0.3.0-rc.1) · [固定提交的定理范围和复编](https://github.com/SHIN09-git/null-cone-quantum-gravity-verification/blob/d2021a05c55554032f4e1e3c5272756366b8d54c/phase3/README.md) · [假设](https://github.com/SHIN09-git/null-cone-quantum-gravity-verification/blob/d2021a05c55554032f4e1e3c5272756366b8d54c/phase3/ASSUMPTIONS.md) | 复编指定算符模型的反例、若干迹与收敛定理及标量微扰推导，不把物理闭合和局域四维引力假设当作 Lean 已证。依赖版本以候选包为准。 |

```sh
python -B reproduce.py --phase 2 --out ../null-cone-phase2-run
```

在默认分支另有保持截断秩和 Gaussian 质量一致的[等秩截断补篇](phase2/supplements/equal_rank/README.md)，不要把补篇混进旧发布包的逐字节复跑。候选版与后续补篇均应按自己的证据范围阅读。

# 五列四子棋在任意有限高度上都是和棋

从五列空盘开始，无论有多少行，双方都有不败策略。高度可以是零。每一步在一列落子，棋子落到该列最低的空格。横、竖或斜向先连成四子的一方获胜。

[中文论文](paper/zh/five_columns_draw_zh.pdf) · [英文论文](paper/en/five_columns_draw_en.pdf) · [正式版本 v1.3.0 与证书下载](https://github.com/wugang6812/five-column-connect-four/releases/tag/v1.3.0) · [边列零拉伸与障碍伴随说明](docs/edge-companion.md)

**读证明。** 论文先讲双方怎样防守，再说明哪些局面可以归约到有限证书。正偶数高度和奇数高度各自有证明。继 `v1.1.0` 用零分片解析证明 [`C4W5.Compact.STopZero`](lean/C4W5/Compact/STopZero.lean) 取代原 `STop` 表之后，`v1.2.0` 进一步用自包含投影旁博弈证明 [`C4W5.Compact.SG5Zero`](lean/C4W5/Compact/SG5Zero.lean) 与 [`C4W5.Compact.SGZZero`](lean/C4W5/Compact/SGZZero.lean) 彻底取代了最后两张巨型长程优化表 `SG5LongPacked`（697 片）与 `SGZLongPacked`（787 片），并移除了全部 24 个旧 `CapTransfer`/`ZoneEnd` 支撑模块及 74 MB 外部原始表归档。统一定理接上两支并处理零高度，同时得到双方都无法强制获胜。另有一份独立证明处理有底无顶的五列条带。[有限高度定理](lean/C4W5/FiveColumnsUnified.lean) · [STopZero](lean/C4W5/Compact/STopZero.lean) · [SG5Zero](lean/C4W5/Compact/SG5Zero.lean) · [SGZZero](lean/C4W5/Compact/SGZZero.lean) · [无顶证明](lean/FiveColumnsInfinite_PureCore.lean) · [已有研究](https://doi.org/10.1007/978-3-319-09165-5_14)

**`v1.3.0` 伴随形式化（边列零拉伸、中心障碍与最优 5 次换列界）。** 在完整保留第一篇论文全部 1,339 个中心开局 + 拉伸证明模块的前提下（第一篇论文仍聚焦于向更宽棋盘延伸的中心拉伸路线，伴随结果将另起第二篇论文），`v1.3.0` 在 [`lean/C4W5/Edge/`](lean/C4W5/Edge/) 下新增 **48 个 Lean 4.34.0-rc2 内核验收模块**（26 个手写理论模块直接入 Git + 22 个生成证书分片打包于 `c4w5-edge-source.zip`）：
- **零拉伸边列主定理与精确分类**（[`EdgeClassification`](lean/C4W5/Edge/EdgeClassification.lean)）：边列 `B0`（镜像 `B4`）单张 $K=10$ 固定底区证书（54,997 行；6 根共 110,191 行、仅 3 片）即可**零拉伸**通杀所有偶数高度 $H \ge 12$，并内核证出精确充要分类 `IsDraw (2*m) (play (emptyBoard 5) 0 .black) ↔ m ≠ 2`（仅 $H=4$ 败，其余正偶高全和）。
- **中心开局无穷障碍族**（[`ObstructionCount`](lean/C4W5/Edge/ObstructionCount.lean)）：零查表纯手工证出对一切 $m \ge 3$，中心纯跟盖封顶根中至少存在 $18m - 29$ 个互不相同的白方必胜根（$12m - 15$ 个零换列被动跟盖根 + $6m - 14$ 个单次跨列配对根）。
- **全局最优统一主动换列预算 `= 5`**（[`Optimal`](lean/C4W5/Edge/Optimal.lean)）：内核证出 `Uniform b ↔ 5 ≤ b`（实盘 $H=8$ 全开局 4 次换列不足的下界 + 全正偶高 5 次换列足够的上界）。
- **最小 Mealy 商自动机极小性与零表直证**（[`MealyKernel`](lean/C4W5/Edge/MealyKernel.lean)、[`DirectClaims`](lean/C4W5/Edge/DirectClaims.lean)）：内核证明 49,869 态紧致机与 77,223 态 5-换列机的逐态迹可区分性与可达性，并零表直证 5 个原 `CompactZone` 子根至 $H \ge 6$。[伴随形式化说明](docs/edge-companion.md) · [v1.3.0 验收回执](receipts/EDGE_V130_ACCEPTANCE.json) · [v1.3.0 公开复验](https://github.com/wugang6812/five-column-connect-four/actions/runs/47833902784)

**自己验证。** 在 x86-64 Linux 上安装 Git、Python 3.11 或以上及 elan，从仓库根目录运行以下两行。第一行准备锁定版本的数学库；第二行核验全部 1,387 个源码哈希与 1,313 个缓存对象，在本机从源码冷编译全部 74 个核心理论与入口模块（含全部 7 个 `STopZero`、17 个 `SG5Zero`/`SGZZero` 理论模块、26 个 `C4W5.Edge` 伴随理论模块、游戏规则与最终统一定理），并核对全部 14 个公开声明的类型和公理。

```sh
python3 scripts/verify.py deps
python3 scripts/verify.py quick
```

需要从零独立编译全部 1,387 个项目证明时，把第二行的 `quick` 换成 `full`。运行 `python3 scripts/check_tables.py` 可在不调用 Lean 的情况下独立验证 `SG5Zero`、`SGZZero` 与 `tools/edge/` 的纯标准库可执行策略和中心障碍计数。离线用法与完整说明见[复现说明](docs/reproduction.md)。

**核对数字（`v1.2.0`）。** `SG5Zero`（60 片，112,900 条投影记录，197/258 决策节点）与 `SGZZero`（77 片，144,249 条投影估值，249 决策节点）合计仅 **137 片、0 条显式终止见证**（由内核实时 `B/C/L/D` 四类解析退场接管），较 `v1.1.0` 的 `SG5` + `SGZ5R`（1,484 片、1,708,021 行策略、493,172 条终止见证）削减 **90.8%** 分片并消除全部显式终止见证（`SG3` 另计）。项目模块总数由 `v1.0.0` 的 3,204 个、`v1.1.0` 的 3,002 个锐减至 **1,339 个**（退役 1,829 个旧模块，新增 166 个 `SG5Zero`/`SGZZero` 模块）。[SG5Zero/SGZZero 验收回执](receipts/SG5_SGZ_ZERO_ACCEPTANCE.json) · [STopZero 验收回执](receipts/STOP_ZERO_ACCEPTANCE.json) · [证书清单](certificates/sources.json) · [v1.2.0 公开复验](https://github.com/wugang6812/five-column-connect-four/actions/runs/47757590414)

双语论文沿用稿件署名 GPT、Claude、Gemini，采用 CC BY 4.0。项目原创程序与 Lean 源码采用 MIT 许可。[引用信息](CITATION.cff) · [独立维护的一至四列项目](https://github.com/wugang6812/narrow-connect-four)

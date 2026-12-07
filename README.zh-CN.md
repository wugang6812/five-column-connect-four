# 五列四子棋在任意有限高度上都是和棋

从五列空盘开始，无论有多少行，双方都有不败策略。高度可以是零。每一步在一列落子，棋子落到该列最低的空格。横、竖或斜向先连成四子的一方获胜。

[第一篇中文论文](paper/zh/five_columns_draw_zh.pdf) · [第一篇英文论文](paper/en/five_columns_draw_en.pdf) · [第二篇中文论文（边列开局与零拉伸，图解版）](paper/zh/five_columns_edge_zh.pdf) · [正式版本 v1.3.1 与证书下载](https://github.com/wugang6812/five-column-connect-four/releases/tag/v1.3.1) · [边列零拉伸与障碍伴随说明](docs/edge-companion.md)

**读证明。** 第一篇论文先讲双方怎样防守，再说明哪些局面可以归约到有限证书。正偶数高度和奇数高度各自有证明。继 `v1.1.0` 用零分片解析证明 [`C4W5.Compact.STopZero`](lean/C4W5/Compact/STopZero.lean) 取代原 `STop` 表之后，`v1.2.0` 进一步用自包含投影旁博弈证明 [`C4W5.Compact.SG5Zero`](lean/C4W5/Compact/SG5Zero.lean) 与 [`C4W5.Compact.SGZZero`](lean/C4W5/Compact/SGZZero.lean) 彻底取代了最后两张巨型长程优化表 `SG5LongPacked`（697 片）与 `SGZLongPacked`（787 片），并移除了全部 24 个旧 `CapTransfer`/`ZoneEnd` 支撑模块及 74 MB 外部原始表归档。统一定理接上两支并处理零高度，同时得到双方都无法强制获胜。另有一份独立证明处理有底无顶的五列条带。[有限高度定理](lean/C4W5/FiveColumnsUnified.lean) · [全高度零拉伸定理](lean/C4W5/Edge/ZeroStretchUnified.lean) · [STopZero](lean/C4W5/Compact/STopZero.lean) · [SG5Zero](lean/C4W5/Compact/SG5Zero.lean) · [SGZZero](lean/C4W5/Compact/SGZZero.lean) · [无顶证明](lean/FiveColumnsInfinite_PureCore.lean) · [已有研究](https://doi.org/10.1007/978-3-319-09165-5_14)

**第二篇论文与伴随形式化（`v1.3.0`–`v1.3.1`：边列零拉伸、中心障碍、按高度精确预算与 Mealy 极小性）。** 在完整冻结第一篇论文全部 `1,339` 个模块及双语原稿、并完整冻结 `v1.3.0` 全部 `48` 个伴随模块与 `c4w5-edge-source.zip` 的前提下，`v1.3.1` 发布第二篇图解版中文论文（[`paper/zh/five_columns_edge_zh.pdf`](paper/zh/five_columns_edge_zh.pdf)，源码 [`paper/zh/five_columns_edge_zh.tex`](paper/zh/five_columns_edge_zh.tex)），在 [`lean/C4W5/Edge/`](lean/C4W5/Edge/) 下再新增 **61 个 Lean 4.34.0-rc2 内核验收模块**（`10` 个理论/入口模块入 Git + `51` 个生成数据/分片模块打包于 `c4w5-edge-v131-source.zip`），总项目模块达 **1,448 个**，公开端点达 **35 个**：
- **零拉伸边列主定理、精确分类与全高度零拉伸和棋**（[`EdgeClassification`](lean/C4W5/Edge/EdgeClassification.lean)、[`ZeroStretchUnified`](lean/C4W5/Edge/ZeroStretchUnified.lean)、[`ZeroStretchAudit`](lean/C4W5/Edge/ZeroStretchAudit.lean)）：边列 `B0`（镜像 `B4`）单张 $K=10$ 固定底区证书（54,997 行；6 根共 110,191 行、仅 3 片）即可零拉伸通杀所有偶数高度 $H \ge 12$，证出精确分类 `IsDraw (2*m) (B0) ↔ m ≠ 2` 以及全自然数高度单定理 `Grand.ZeroStretch.five_columns_draw_zero_stretch`。内核证明项级元命令 `#grand_deps`（见 [`reports/`](reports/)）核实其全部 163 模块、10,680 条引用声明中**拉伸引理为 0、第一篇偶数历史证书为 0**。
- **中心开局无穷障碍族与纯跟盖可达性**（[`ObstructionCount`](lean/C4W5/Edge/ObstructionCount.lean)、[`ObstructionReach`](lean/C4W5/Edge/ObstructionReach.lean)）：零查表证出对一切 $m \ge 3$ 至少存在 $18m - 29$ 个互不相同的白方必胜中心封顶根（$12m - 15$ 被动跟盖 + $6m - 14$ 单次跨列换手），并解析证明对一切 $m \ge 1$ 全部有界封顶根均可在不产生提前四连的前提下从空盘经纯跟盖合法到达（`pure_cover_no_four`、`capped_reachable`、`capped_reachable_from_empty`）。
- **全局最优（`5`）与按高度精确最优主动换列预算（`0, 2, 4, 5`）**（[`Optimal`](lean/C4W5/Edge/Optimal.lean)、[`SwitchSmallKernel`](lean/C4W5/Edge/SwitchSmallKernel.lean)、[`SmallSwitchOptimal`](lean/C4W5/Edge/SmallSwitchOptimal.lean)）：内核证出 `Uniform b ↔ 5 ≤ b`，并在 `v1.3.1` 补齐按高度精确充要刻画：跨全部 5 首着在 $H = 2, 4, 6, 8$ 的精确最优预算依次为 **`0, 2, 4, 5`**（`optimal_h2/h4/h6/h8`；$H=2$ 中央开局仅需 0 次，固定边列 `B0` 则恰好需 `1` 次 `optimal_h2_edge`）。
- **形式化 Myhill–Nerode 极小性与策略表↔Mealy 机端到端桥接**（[`MealyMinimality`](lean/C4W5/Edge/MealyMinimality.lean)、[`CursorBridge`](lean/C4W5/Edge/CursorBridge.lean)、[`QuickCursorReceipt`](lean/C4W5/Edge/QuickCursorReceipt.lean)、[`CursorReceipt`](lean/C4W5/Edge/CursorReceipt.lean)）：内核证出两台已验证策略表全部 12 根与商自动机步步观测迹相等（`compact_all_roots_trace_eq`、`five_all_roots_trace_eq`），以及任意有限确定性 Mealy 机的正式状态数下界 **$\ge 49,869$**（`compact_strategy_minimal`）与 **$\ge 77,223$**（`five_strategy_minimal`）。
- **零表直证与配套工具**（[`DirectClaims`](lean/C4W5/Edge/DirectClaims.lean)、[`tools/`](tools/)、[`reports/`](reports/)）：零表直证 5 个原 `CompactZone` 子根至 $H \ge 6$；随附 `verify_bank.py`、`mealy_quotient.py`、`cover_probe.py`、`check_dependencies.py`、`wide_caps.cpp`、`probe.cpp`、`bound_refute.cpp`、`exact_cap_tsvs/` 与 `#grand_deps` 审计报告。[伴随形式化说明](docs/edge-companion.md) · [v1.3.1 验收回执](receipts/EDGE_V131_ACCEPTANCE.json) · [v1.3.0 验收回执](receipts/EDGE_V130_ACCEPTANCE.json) · [v1.3.0 公开复验](https://github.com/wugang6812/five-column-connect-four/actions/runs/47833902784)

**自己验证。** 在 x86-64 Linux 上安装 Git、Python 3.11 或以上及 elan，从仓库根目录运行以下两行。第一行准备锁定版本的数学库；第二行核验全部 1,448 个源码哈希与 1,364 个缓存对象，在本机从源码冷编译全部 84 个核心理论与入口模块（含全部 7 个 `STopZero`、17 个 `SG5Zero`/`SGZZero` 理论模块、36 个 `C4W5.Edge` 伴随理论与入口模块、游戏规则与最终统一定理），并核对全部 35 个公开声明的类型和公理。

```sh
python3 scripts/verify.py deps
python3 scripts/verify.py quick
```

需要从零独立编译全部 1,448 个项目证明时，把第二行的 `quick` 换成 `full`。运行 `python3 scripts/check_tables.py` 可在不调用 Lean 的情况下独立验证 `SG5Zero`、`SGZZero` 与 `tools/edge/` 的纯标准库可执行策略和中心障碍计数。离线用法与完整说明见[复现说明](docs/reproduction.md)。

**核对数字（`v1.2.0`）。** `SG5Zero`（60 片，112,900 条投影记录，197/258 决策节点）与 `SGZZero`（77 片，144,249 条投影估值，249 决策节点）合计仅 **137 片、0 条显式终止见证**（由内核实时 `B/C/L/D` 四类解析退场接管），较 `v1.1.0` 的 `SG5` + `SGZ5R`（1,484 片、1,708,021 行策略、493,172 条终止见证）削减 **90.8%** 分片并消除全部显式终止见证（`SG3` 另计）。项目模块总数由 `v1.0.0` 的 3,204 个、`v1.1.0` 的 3,002 个锐减至 **1,339 个**（退役 1,829 个旧模块，新增 166 个 `SG5Zero`/`SGZZero` 模块）。[SG5Zero/SGZZero 验收回执](receipts/SG5_SGZ_ZERO_ACCEPTANCE.json) · [STopZero 验收回执](receipts/STOP_ZERO_ACCEPTANCE.json) · [证书清单](certificates/sources.json) · [v1.2.0 公开复验](https://github.com/wugang6812/five-column-connect-four/actions/runs/47757590414)

各篇论文沿用稿件署名 GPT、Claude、Gemini，采用 CC BY 4.0。项目原创程序与 Lean 源码采用 MIT 许可。[引用信息](CITATION.cff) · [独立维护的一至四列项目](https://github.com/wugang6812/narrow-connect-four)

# 五列四子棋在任意有限高度上都是和棋

从五列空盘开始，无论有多少行，双方都有不败策略。高度可以是零。每一步在一列落子，棋子落到该列最低的空格。横、竖或斜向先连成四子的一方获胜。

[中文论文](paper/zh/five_columns_draw_zh.pdf) · [英文论文](paper/en/five_columns_draw_en.pdf) · [正式版本 v1.2.0 与证书下载](https://github.com/wugang6812/five-column-connect-four/releases/tag/v1.2.0)

**读证明。** 论文先讲双方怎样防守，再说明哪些局面可以归约到有限证书。正偶数高度和奇数高度各自有证明。继 `v1.1.0` 用零分片解析证明 [`C4W5.Compact.STopZero`](lean/C4W5/Compact/STopZero.lean) 取代原 `STop` 表之后，`v1.2.0` 进一步用自包含投影旁博弈证明 [`C4W5.Compact.SG5Zero`](lean/C4W5/Compact/SG5Zero.lean) 与 [`C4W5.Compact.SGZZero`](lean/C4W5/Compact/SGZZero.lean) 彻底取代了最后两张巨型长程优化表 `SG5LongPacked`（697 片）与 `SGZLongPacked`（787 片），并移除了全部 24 个旧 `CapTransfer`/`ZoneEnd` 支撑模块及 74 MB 外部原始表归档。统一定理接上两支并处理零高度，同时得到双方都无法强制获胜。另有一份独立证明处理有底无顶的五列条带。[有限高度定理](lean/C4W5/FiveColumnsUnified.lean) · [STopZero](lean/C4W5/Compact/STopZero.lean) · [SG5Zero](lean/C4W5/Compact/SG5Zero.lean) · [SGZZero](lean/C4W5/Compact/SGZZero.lean) · [无顶证明](lean/FiveColumnsInfinite_PureCore.lean) · [已有研究](https://doi.org/10.1007/978-3-319-09165-5_14)

**自己验证。** 在 x86-64 Linux 上安装 Git、Python 3.11 或以上及 elan，从仓库根目录运行以下两行。第一行准备锁定版本的数学库；第二行核验全部 1,339 个源码哈希与 1,291 个缓存对象，在本机从源码冷编译全部 48 个核心理论与入口模块（含全部 7 个 `STopZero`、9 个 `SG5Zero` 理论/入口、8 个 `SGZZero` 理论/入口、游戏规则与最终统一定理，约 2 分钟），并核对最终三个声明的类型和公理。

```sh
python3 scripts/verify.py deps
python3 scripts/verify.py quick
```

需要从零独立编译全部 1,339 个项目证明时，把第二行的 `quick` 换成 `full`。无需下载任何外部巨表，运行 `python3 scripts/check_tables.py` 即可独立运行 `SG5Zero` 与 `SGZZero` 的自包含 Python 闭合检查器。离线用法与完整说明见[复现说明](docs/reproduction.md)。

**核对数字（`v1.2.0`）。** `SG5Zero`（60 片，112,900 条投影记录，197/258 决策节点）与 `SGZZero`（77 片，144,249 条投影估值，249 决策节点）合计仅 **137 片、0 条显式终止见证**（由内核实时 `B/C/L/D` 四类解析退场接管），较 `v1.1.0` 的 `SG5` + `SGZ5R`（1,484 片、1,708,021 行策略、493,172 条终止见证）削减 **90.8%** 分片并消除全部显式终止见证（`SG3` 另计）。项目模块总数由 `v1.0.0` 的 3,204 个、`v1.1.0` 的 3,002 个锐减至 **1,339 个**（退役 1,829 个旧模块，新增 166 个 `SG5Zero`/`SGZZero` 模块）。[SG5Zero/SGZZero 验收回执](receipts/SG5_SGZ_ZERO_ACCEPTANCE.json) · [STopZero 验收回执](receipts/STOP_ZERO_ACCEPTANCE.json) · [证书清单](certificates/sources.json) · [v1.2.0 公开复验](https://github.com/wugang6812/five-column-connect-four/actions/runs/47757590414)

双语论文沿用稿件署名 GPT、Claude、Gemini，采用 CC BY 4.0。项目原创程序与 Lean 源码采用 MIT 许可。[引用信息](CITATION.cff) · [独立维护的一至四列项目](https://github.com/wugang6812/narrow-connect-four)

# 定理到证明的对应表

[中文说明](README.zh-CN.md) · [论文](PAPER.md) · [核验日志](verification/check.txt)

除特别标出的命名空间，表中名称位于 `Rainbow.Union`。以 `Book.`、`Gem.` 或 `Graph.` 开头的名称位于 `Rainbow` 下相应的子命名空间。`any_budget`、`eventual_strong`、`book_budget`、`no_roots` 和 `fringe_layers` 直接位于 `Rainbow`。

## 如何核对主张

1. [Graph.Copy 与 Graph.Universal](Rainbow/Graph.lean)定义无向副本与从某个起点开始的保证。[Matches](Rainbow/Simultaneous.lean)将有序对数与无向边数的两倍相等。对角线永远不计。
2. [Cert 与 Robust](Rainbow/Certificate.lean)给出额外的有限条件。`mid = false` 使用 $f(k)=\sqrt{k^3/\ln k}$，`mid = true` 使用 $p(k)=k^{4/3}$。[Ceiling 与 Matched](Rainbow/Thresholds.lean)加入上界。[plus](Rainbow/Addition.lean)把两个分量放入带标记的不交和类型。
3. [Survives](Rainbow/Resilience.lean)的一个顶点映射同时保证顶点单射、避开禁用颜色和指定边、所有无向边全局异色。[adaptive](Rainbow/Adaptive.lean)中对手在染色给出后选取三类删除集合。
4. [Audit.lean](Audit.lean)打印关键定义和所有公开具名定理、引理的类型及传递公理。[Replay.lean](Replay.lean)在仅导入外部包的环境中重新递交项目声明。可在[日志](verification/check.txt)中按完整名称检索。

| 结论 | 核验要点 | Lean 证明 |
|---|---|---|
| 原题量词与复制 | 任意合法配额、全局无重色、非诱导。无向边上允许交换端点。 | [`Graph.copy_iff`](Rainbow/Graph.lean#L27) · [`Graph.universal_iff`](Rainbow/Graph.lean#L50) · [`Safe.copy`](Rainbow/Safe.lean#L17) · [`Survives.safe`](Rainbow/Resilience.lean#L18) |
| 有限条件 | 取子集后或按正整数倍同时放宽两上限后，规模条件仍成立。两档之间只用一个方向。 | [`Window.sub`](Rainbow/Certificate.lean#L44) · [`Window.stretch`](Rainbow/Certificate.lean#L54) · [`cost_stretch`](Rainbow/Certificate.lean#L63) · [`Robust.middle`](Rainbow/Certificate.lean#L79) |
| 禁色合并 | 把指定的有限个颜色归入同一不可用标签。 | [`mask_caps`](Rainbow/Certificate.lean#L90) · [`Cert.avoid`](Rainbow/Certificate.lean#L135) |
| 任意删边 | 同时处理三类删除，额外的缺边可任意分布。 | [`deletion_charge`](Rainbow/Resilience.lean#L22) · [`Cert.resilient`](Rainbow/Resilience.lean#L37) · [`resilient_joint`](Rainbow/Resilience.lean#L135) |
| 整数向量 | 配额可实现。较低尺度也可以支付对数项。 | [`any_budget`](Rainbow/AnyBudget.lean#L64) · [`eventual_strong`](Rainbow/Budget.lean#L316) · [`book_budget`](Rainbow/FanBudget.lean#L138) · [`hard_high`](Rainbow/Forcing.lean#L32) · [`hard_middle`](Rainbow/Forcing.lean#L66) · [`hard`](Rainbow/Forcing.lean#L82) |
| 统一选择顺序 | 同一向量先于染色、删点、删色、删边和目标选择。 | [`joint`](Rainbow/Forcing.lean#L90) · [`adaptive`](Rainbow/Adaptive.lean#L24) |
| 子图与不交并 | 上界沿子图包含关系传递。下界避开上一分量全部已用顶点和颜色。 | [`Fits.upper`](Rainbow/Addition.lean#L45) · [`Cert.restrict`](Rainbow/Addition.lean#L51) · [`Cert.add`](Rainbow/Addition.lean#L66) · [`Robust.add`](Rainbow/Addition.lean#L107) |
| 任意有限分割 | 无跨部边时，整体满足有限条件等价于每一部分都满足。 | [`cut_iff`](Rainbow/Components.lean#L11) · [`component_iff`](Rainbow/Components.lean#L48) · [`components`](Rainbow/Components.lean#L86) |
| 直接比较最小阈值 | 整体不超过任一部分的合法起点。指定部分的最小阈值又不超过整体的某固定倍数。 | [`minimum`](Rainbow/Components.lean#L96) |
| 两档匹配 | 两种标记分别代表三角形尺度和 $k^{4/3}$ 尺度。合并条件相当于两标记的布尔或。 | [`Matched.left`](Rainbow/Thresholds.lean#L22) · [`Matched.right`](Rainbow/Thresholds.lean#L26) · [`Matched.add`](Rainbow/Thresholds.lean#L31) · [`Matched.order`](Rainbow/Thresholds.lean#L45) · [`high_order`](Rainbow/Thresholds.lean#L66) · [`middle_order`](Rainbow/Thresholds.lean#L71) |
| 菱形的缺边处理 | 仅对完好的书脊使用相交条件。先有小色行界，后限制缺边度。 | [`Book.no_two`](Rainbow/Holes.lean#L90) · [`Book.diamond_lists`](Rainbow/Holes.lean#L125) · [`Book.small_row`](Rainbow/Light.lean#L63) · [`Book.unlisted`](Rainbow/Light.lean#L138) · [`Book.transfer`](Rainbow/Transfer.lean#L55) |
| 菱形计数 | 除旧的颜色冲突外另计缺失的书脊。计入初始删点费用。 | [`Book.select_grid`](Rainbow/Grid.lean#L24) · [`Book.Grid.cost`](Rainbow/DiamondStep.lean#L32) · [`Book.Grid.impossible`](Rainbow/DiamondStep.lean#L123) · [`Book.diamond_bound`](Rainbow/DiamondBound.lean#L44) · [`diamond_damage`](Rainbow/Damage.lean#L12) · [`diamond_cert`](Rainbow/Books.lean#L10) |
| 宝石的局部结构 | 选择带有可用连接边的辅助页。无此选择时记录一个缺边邻域。 | [`Gem.seven`](Rainbow/Hot.lean#L28) · [`Gem.join_colour`](Rainbow/Hot.lean#L127) · [`Gem.compare_spines`](Rainbow/Hot.lean#L146) · [`Gem.gem_lists`](Rainbow/Supply.lean#L43) |
| 任意页数的书 | 在可用的页中打包或得到短表。 | [`Book.pack_safe`](Rainbow/Holes.lean#L13) · [`Gem.book_lists`](Rainbow/Supply.lean#L127) |
| 中间尺度计数 | 根据当前层大小推迟高缺边度顶点，累积每条书脊的例外费用。 | [`Gem.small_row`](Rainbow/GemDegree.lean#L87) · [`Gem.unlisted`](Rainbow/Omissions.lean#L106) · [`Gem.layers`](Rainbow/GemLayers.lean#L35) · [`Gem.gem_bound`](Rainbow/GemLower.lean#L37) · [`medium_damage`](Rainbow/Damage.lean#L52) · [`book_cert`](Rainbow/Books.lean#L42) · [`gem_cert`](Rainbow/Books.lean#L45) |
| 连接已有上界 | 上界构造继承自前作。新增的是可供不交并使用的下界证书。 | [`Book.all_books`](Rainbow/BookUpper.lean#L101) · [`Gem.universal_thin`](Rainbow/Results.lean#L21) · [`diamond`](Rainbow/Books.lean#L18) · [`books`](Rainbow/Books.lean#L48) · [`gem`](Rainbow/Books.lean#L57) |
| 环与风车 | 任意固定数量和长度的花瓣，在扩展时始终避开不可用标签。 | [`no_roots`](Rainbow/Roots.lean#L58) · [`rooted_supply`](Rainbow/Flowers.lean#L124) · [`clean_petal`](Rainbow/Flowers.lean#L50) · [`clean_bouquets`](Rainbow/Flowers.lean#L101) · [`flower_robust`](Rainbow/Flowers.lean#L156) · [`flower`](Rainbow/Sparse.lean#L39) · [`wind`](Rainbow/Wind.lean#L78) |
| 伪森林与树 | 从无向邻接关系出发，分离简单环并逐个添加孤立点和叶子。 | [`Graph.orient`](Rainbow/EmbedGraph.lean#L277) · [`rings`](Rainbow/Sparse.lean#L43) · [`pseudo`](Rainbow/Sparse.lean#L64) · [`sparse`](Rainbow/Sparse.lean#L75) · [`cyclic_sparse`](Rainbow/Sparse.lean#L82) |
| 任意基图附树 | 不限制基图的边数。基图具有相应证书，扩展图也具有证书。 | [`fringe_layers`](Rainbow/Fringe.lean#L85) · [`Robust.forest`](Rainbow/Fringe.lean#L131) · [`Matched.forest`](Rainbow/Fringe.lean#L161) · [`trees`](Rainbow/Adaptive.lean#L10) |
| 反复取副本 | 乘积顶点集，边只能落在同一个份号之内。 | [`repeat_graph`](Rainbow/Applications.lean#L20) · [`many_diamonds`](Rainbow/Applications.lean#L36) · [`many_gems`](Rainbow/Applications.lean#L42) |
| 混合实例 | 菱形、风车与伪森林。宝石图、任意固定页数书、风车与伪森林。 | [`mixed_high`](Rainbow/Applications.lean#L50) · [`mixed_middle`](Rainbow/Applications.lean#L58) · [`sandwich`](Rainbow/Applications.lean#L10) |

## 取值范围

- `high_order` 与 `middle_order` 给最小阈值的存在及实际两侧界。$L$ 为正整数，先固定目标，再取充分大的颜色数。`many_diamonds` 和 `many_gems` 的副本数为任意固定正整数。
- `minimum` 使用一个固定分量的上界，并对其他每个分量的每个合法起点给出比较。这样不必先给纯树分量定义有限数值。
- 显式实例不限制一般分割定理的适用范围。判据与阈值阶之间只证明充分性，分量等价是判据本身的等价。

[空目录编译](verification/check.txt#L135) · [分量联合强迫](verification/check.txt#L400) · [最小阈值](verification/check.txt#L784) · [统一鲁棒定理](verification/check.txt#L1949) · [公理并集](verification/check.txt#L2621) · [内核重放和输入哈希](verification/check.txt#L2737)

# 查新报告与主张边界

2026 年 12 月 13 日，北京时间。实际复核范围包括问题原文、文献检索、引文服务、公开 Lean 代码和同账号历次提交。结论是**未检出覆盖本文有限判据、带缺边的关键估计及所列混合图族结论的更早同等证明**。这项判断受检索范围限制。没有确认数学结果、证明方法或形式化的全球优先权。本文未经过同行评审。

## 一、问题公开时间与量词

[Gyárfás、Pálvölgyi、Patkós、Wales，2019-03-11](https://arxiv.org/abs/1903.04380)研究三角形对应的 Gallai 染色，[Feffer、Fu、Yan，2019-10-30](https://arxiv.org/abs/1910.13623)改进了界。该时间线只给出三角形背景。

[Jun Yan 的 Warwick 报告](https://warwick.ac.uk/fac/sci/maths/people/staff/yan/distribution_of_colours_in_rainbow_h-free_colourings.pdf#page=31)封面日期为 2023-05-19。第 4 页定义限于连通图。第 31 页列出四圈和全部退化度二图的阶。未核实当时 PDF 首次上线日期，也未找到当时明确单列“不交并最小阶”猜想的证据。

[Zhuo Wu 与 Jun Yan，arXiv:2309.05606v1，2023-09-11](https://arxiv.org/abs/2309.05606)的[第 1–2 页](https://arxiv.org/pdf/2309.05606v1#page=2)是本文所用一般图问题的原始来源。定义 1.3 对图 $H$ 不加连通限制。$k$ 是正整数。取最小的 $N$，对每个 $n\ge N$、每份有序非负整数边数向量，都存在一种满足配额的无彩虹 $H$ 实现。没有起点时记无穷。彩虹要求整份子图中所有边两两异色。引理 1.4 已给子图反单调性。问题 1.5 询问有限性和增长阶。定理 1.2、1.7–1.9 分别处理三角形、森林、较高退化度和退化度二的一般界。定理 2.1 给森林方向的强迫方法。本文把其中一般问题的一个非连通子类做到了匹配上下界。具体的鲁棒判据和删边量词是本研究提出的加强。

## 二、同参数最接近的公开工作

下表按北京时间列出 QingCaiA 的固定提交。原有上界、整数配额工具、已知单个图的阶及其既有形式化都不计作本次新增结论。复用文件的版本和改动见 [NOTICE](NOTICE.md)。

| 日期与原始来源 | 已经覆盖 | 本文区别 |
|---|---|---|
| 12-12 [圈与伪森林](https://github.com/QingCaiA/rainbow-cycle-budgets/tree/f1f600d2068642ab07b578e3c26c176befe33749) | 已经有真正的非连通结果，各分量至多一圈，其中至少有一个环 | 不能把不交圈或伪森林的阶单列为新结论。本次允许菱形、书图和宝石图等越过这一限制 |
| 12-12 [共点三角形早期界](https://github.com/QingCaiA/rainbow-windmill-budgets/tree/45f0090aa2c9331c2f289942dd245c82855d8043) 与 [一般风车](https://github.com/QingCaiA/rainbow-friendship-order/tree/706e1e1bccb0d3ab5ae3b02979e114d9d438e67c) | 二叶风车及后来的任意固定叶数风车为三角形阶 | 共点与共边不同。本文验证与其他分量共用配额时可避开已用颜色和任意缺边 |
| 12-12 [退化度二分离](https://github.com/QingCaiA/rainbow-degeneracy-two/tree/a07deded2c46a91e369bf4df8b7b286421236b9c) 与 [划分障碍](https://github.com/QingCaiA/split-obstructions/tree/dba6fbaf930cb03f786b8169257bb1891f3916f7) | 存在线性阶 2-树，Split 有小型及无限障碍 | 本文不把结构划分当作必要条件，不主张所有图只有三种阶 |
| 12-13 [共边书图](https://github.com/QingCaiA/rainbow-book-quotas/tree/63770dba3aa99f14d206d3d3ae99503dfb4b5ed1) | 菱形是三角形阶，固定至少三页书为 $k^{4/3}$ 阶 | 原有相交和覆盖约束在每条书脊上使用。禁色后它们在缺失的书脊上不成立。本文另控制缺失书脊、缺失的交叉边和缺失的两页连接边 |
| 12-13 [小型 2-树及宝石图](https://github.com/QingCaiA/rainbow-triangle-trees/tree/154a10f63f0315b2ee85d79184d6afc6b8335e7e) | 宝石图为 $k^{4/3}$ 阶，局部调色板给统一上界 | 两个页顶点之间若恰是缺边，旧转向论证失效。本次允许每脊一组例外顶点，并随当前层大小重选集合 |
| 12-13 [多环仙人掌](https://github.com/QingCaiA/rainbow-cactus-order/tree/6e25c994b5a5d3b9dc554a45c0556e3dd7b4a233) | 各种环长的花束、若干细分森林上的附环、附树和若干非连通组合，另有三环链的分离 | 本文复用根供给引理。花束的不交并本身已有处理。主要新增是与非仙人掌分量的共同强迫、一般转移及删边加强 |
| 12-13 [有序划分及书图接树](https://github.com/QingCaiA/rainbow-quota-separations/tree/6eb414e5caa0d1c5fb2df77e5ce1b7cbe0cc10ae) | 至少三页书图可附树，存在满足 Split 的线性阶图 | 本文的附树引理从任意具有有限判据的图出发，同时保留不可用标签。单个书图附树的阶已有证明 |
| 12-13 [共用书脊端点](https://github.com/QingCaiA/rainbow-book-gluing/tree/25b90c5021e0eb97e23fdc9f39512eaf35f11d05) | 两个菱形共一个指定书脊端点时降至 $k^{4/3}$ 阶，另有更广的共点判据 | 本文 `many_diamonds` 中它们顶点完全不交，整份副本仍要求异色，得到三角形阶。不能把不交并规则套到粘合上 |
| 12-13 [多条二边路径](https://github.com/QingCaiA/rainbow-biclique-quotas/tree/29be077db100d260a7fe0ee16b21e1c094341501) | 两端点不相邻，$K_{2,3}$ 为三角形阶，固定 $K_{2,t}$ 在 $t\ge4$ 时为 $k^{4/3}$ 阶 | 此处书图必须包含书脊。未把无脊三页图的较高阶鲁棒性列为本文结论 |

## 三、按新主张比较

**有限判据与最小阶。** [Gorgol 和 Görlich，2017](https://doi.org/10.7494/OpMath.2017.37.4.567) 已经专门研究任意多份同一图的不交并。其反彩虹数是在固定宿主阶下，仍能规避目标的最大用色数。这里预先规定每种颜色的精确重数，研究保证所有向量都有规避实现的最小起点。上界传递已经是 Wu–Yan 引理 1.4。本文增加的是带不可用标签的有限条件对任意有限分割的双向传递，以及在有匹配上界的部件存在时对实际阈值的常数倍比较。未找到可从先前不交并反彩虹数工作直接推出这些量词的定理。

**同一向量及任意缺边。** [Glock 与 Joos，2018-02-21](https://arxiv.org/abs/1802.07700)及 [Ehard、Glock 与 Joos，2019-07-23，定理 1.3 及 1.4](https://arxiv.org/pdf/1907.09950#page=3)发展了彩虹嵌入方法。后者的相关结论使用拟随机或超正则宿主及局部有界等假设。逐色总边数不能保证每个顶点的单色度有常数上界。本文含有一个特选配额向量、所有实现、实现后自适应删点删色删边、整份不交并异色四层要求。已知选择后避开有限禁色、按颜色打包、贪心占用顶点等技巧不作独立首创主张。

**局部关键引理。** 与同账号前作的 [diamond_bound](https://github.com/QingCaiA/rainbow-book-quotas/blob/63770dba3aa99f14d206d3d3ae99503dfb4b5ed1/Rainbow/DiamondBound.lean) 和 [gem_bound](https://github.com/QingCaiA/rainbow-triangle-trees/blob/154a10f63f0315b2ee85d79184d6afc6b8335e7e/Rainbow/GemLower.lean) 对照。菱形证明先得到全局小色行界，再将缺色度与 $b$ 的乘积压到 $A$，从而控制两个尖点之间缺边的费用。宝石证明把不能伸展的合格页变成一张短颜色表和一个缺边邻域，逐层改变上限并推迟处理缺边度过大的点。未检出这两个带损伤估计的等价先例。单独的双计数、分层、调和和、叶延拓均有明确的旧方法来源。

**形式化。** [Google DeepMind 的 Wu–Yan 项目](https://github.com/google-deepmind/formal-papers-2023/tree/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606) 已经有一般界和三角形证明。复核了 [DegeneracyTwo.lean](https://github.com/google-deepmind/formal-papers-2023/blob/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606/Papers/arxiv_2309_05606/DegeneracyTwo.lean#L1408) 和 [Triangle.lean](https://github.com/google-deepmind/formal-papers-2023/blob/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606/Papers/arxiv_2309_05606/Triangle.lean#L758) 的主声明。未使用这些外部证明作本库依赖。本次形式化的增量可按 [CLAIMS.md](CLAIMS.md) 检查，不能由内核接受推出首次形式化。

## 四、检索过程与限制

- 采用英文两种拼法及中文组合检索。题名、作者、`2309.05606`、`g(H,k)`、`rainbow H-free`、`Gallai colouring`、`prescribed edge counts`、`colour distribution sequence`、`disconnected`、`disjoint copies`、`disjoint union`、`resilience`、`missing edges`、`globally bounded`、`diamond`、`gem`、`books`、`degeneracy two` 和“无彩虹图、颜色分布、逐色配额、不交并”。另查不同模型中的反彩虹数、局部有界嵌入、共点与共边条件。
- GitHub 代码 API 的 `is:public` 组合未检出已知项目，弃用该轮零结果。复核标准 `extension:lean` 查询，`rainbowColorThreshold` 返回 5 项，`"rainbow H-free" "distribution"` 和 `"2309.05606"` 各返回 6 项，均指向上述 Wu–Yan 项目。`"rainbow" "prescribed" "diamond"` 及 `"rainbow" "quota" "gem"` 的抽查结果来自法规文本。`extension:tex` 中 `"rainbow" "disjoint union" "colour distribution"` 返回零项。近期仓库可能未进入索引，因而另核对上表固定提交。
- [OpenAlex 条目](https://openalex.org/W4386655748)本次返回的被引计数为 0。被引作品列表与 Semantic Scholar 接口均返回 429。Crossref 题名查询前八项未见同题。引文信息不完整，未能排除改题论文、其他语言材料、未收录会议与学位论文、其他形式系统、并行工作和未公开结果。

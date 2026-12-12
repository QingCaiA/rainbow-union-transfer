# Attribution and licences

QingCaiA, *Rainbow disjoint unions with prescribed colour counts*, 13 December 2026. [Source repository](https://github.com/QingCaiA/rainbow-union-transfer). OpenAI Codex contributed mathematical research, Lean proofs, verification, literature searches and writing. No endorsement or peer review is implied.

Code, verification scripts and build configuration are © 2026 QingCaiA and distributed under the [MIT licence](LICENSE). The paper, README files, explanatory reports and verification transcript are © 2026 QingCaiA and distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode.en)). For the written work, credit QingCaiA, include the source and licence links and indicate changes.

## Source provenance

The following immutable releases by QingCaiA have the same MIT copyright and licence text, retained in full in [LICENSE](LICENSE). Reused analytical and combinatorial lemmas are proof dependencies. They are rebuilt from source in this repository. The written exposition of earlier arguments is adapted and extended under CC BY 4.0. The papers linked below retain their own attribution chains.

* [Rainbow cacti](https://github.com/QingCaiA/rainbow-cactus-order/tree/6e25c994b5a5d3b9dc554a45c0556e3dd7b4a233), [paper](https://github.com/QingCaiA/rainbow-cactus-order/blob/6e25c994b5a5d3b9dc554a45c0556e3dd7b4a233/PAPER.md) and [notice](https://github.com/QingCaiA/rainbow-cactus-order/blob/6e25c994b5a5d3b9dc554a45c0556e3dd7b4a233/NOTICE.md). The 53 unchanged library modules are listed below. This source also supplied the toolchain, Lake configuration, manifest, text rules and replay driver. The verifier adds a two-process limit with an optional second worker and explicit dependency batches. Flowers and Fringe adapt the petal and tree extension proofs to avoid one label, and Fringe allows an arbitrary base edge count.

~~~text
AnyBudget Bands Basic BigSpoke Blocks Bouquet Budget Counts Cross Delete
Double Embed EmbedDefs EmbedGraph EmbedRings Energy Finish Finite Frequency
Graph Grow Guard Harmonic Incidence ListBound Loads Local MassBound Medium
Observer Peel Prune Radial Rank Realize Return Root Roots Rotate Row Screen
Simultaneous SmallRow Star Threshold Trail Upper UpperCuts UpperGrowth
UpperPlan UpperPotential UpperSplit Windmill
~~~

* [Prescribed colour counts on the gem and small 2-trees](https://github.com/QingCaiA/rainbow-triangle-trees/tree/154a10f63f0315b2ee85d79184d6afc6b8335e7e), [paper](https://github.com/QingCaiA/rainbow-triangle-trees/blob/154a10f63f0315b2ee85d79184d6afc6b8335e7e/PAPER.md) and [notice](https://github.com/QingCaiA/rainbow-triangle-trees/blob/154a10f63f0315b2ee85d79184d6afc6b8335e7e/NOTICE.md). The 15 unchanged modules are Assembly, BookGraph, Charges, Exact, ExtendThin, GroupCosts, Ledger, Paired, Payments, Rectangle, Shield, Shift, Slots, Sparsity and Square. Allocate and Reserve have only trailing whitespace changes. The earlier [book project](https://github.com/QingCaiA/rainbow-book-quotas/tree/63770dba3aa99f14d206d3d3ae99503dfb4b5ed1) is included through this source.
* From the same gem snapshot, BookUpper, Packing, Results, SpineDegree, Spines and Tips retain selected pieces of the earlier proofs. FanBudget exposes additional numerical bounds. DiamondBound, DiamondStep, Frame, Grid, GridCosts, Transfer, GemDegree, GemLayers, GemLower, Hot, Omissions and Relaxed modify the list, incidence and summation methods to account for unavailable edges. Holes, Light and Supply also adapt parts of the original book embedding, packing, tip counting and gem arguments.
* [Friendship graphs](https://github.com/QingCaiA/rainbow-friendship-order/tree/706e1e1bccb0d3ab5ae3b02979e114d9d438e67c) supplied FanGraph and Four unchanged. See its [notice](https://github.com/QingCaiA/rainbow-friendship-order/blob/706e1e1bccb0d3ab5ae3b02979e114d9d438e67c/NOTICE.md) for the windmill and pseudoforest sources.
* The remaining files contain the new certificate, transfer, resilience and application results and the regenerated library and audit inventory. They use earlier conventions and proof patterns for undirected copies, thresholds, upper realization and charging. No other project's git history, toolchain installation or third-party proof checkout is included.

## External packages

Lean 4.19.0 and the nine package revisions in [lake-manifest.json](lake-manifest.json) are external to this distribution. Their licences remain in their own distributions. See [Lean](https://github.com/leanprover/lean4/blob/v4.19.0/LICENSE), [bundled notices](https://github.com/leanprover/lean4/blob/v4.19.0/LICENSES) and [mathlib](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/LICENSE). The pinned mathlib, aesop, batteries, importGraph, LeanSearchClient, plausible, proofwidgets and Qq use Apache-2.0. Cli uses MIT. No third-party implementation from the prior-art comparison is vendored.

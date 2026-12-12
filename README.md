# Rainbow disjoint unions with prescribed colour counts

[中文说明](README.zh-CN.md) · [Paper and proof guide](PAPER.md) · [Claim map](CLAIMS.md) · [Prior art](PRIORITY.md) · [Lean transcript](verification/check.txt)

**Disjoint diamonds retain the triangle order. Disjoint gems retain the four-thirds order.** The copies must use pairwise distinct colours even across components. The results allow arbitrary fixed mixtures of the following graphs, with rooted trees attached anywhere and extra forest components.

| Components of a fixed target with at least one cycle | Order of the least threshold |
|---|---|
| Diamonds, friendship graphs, bouquets of cycles of arbitrary lengths, unicyclic components and trees | $\Theta(\sqrt{k^3/\ln k})$ |
| At least one gem $P_5^2$ or book $B_t$ with $t\ge3$, together with any number of these or the preceding components | $\Theta(k^{4/3})$ |

In the [Wu–Yan problem](https://arxiv.org/pdf/2309.05606v1#page=2), the threshold $g(H,k)$ is the least $N$ for which, at every $n\ge N$, **each** nonnegative labelled vector summing to $\binom n2$ has a realization on $K_n$ avoiding a rainbow copy of $H$. The copy is non-induced. A book consists of triangles sharing an edge. In a friendship graph they share only a vertex.

## What is proved

[The transfer principle](Rainbow/Components.lean) applies to arbitrary finite pieces separated by a cut with no crossing edges. At either of two scales, a [finite forcing condition](Rainbow/Certificate.lean) holds for the union if and only if it holds for all pieces. One matching upper certificate then gives the order for the union. The result compares the actual least thresholds up to a constant and allows pieces without finite thresholds. The condition makes a statement about a host with one unavailable colour. Knowing separate asymptotic lower bounds is insufficient as an input to this proof.

[The adaptive theorem](Rainbow/Adaptive.lean) chooses one feasible vector at $n=\lfloor s(k)/L\rfloor$ for a fixed target and a fixed nonnegative integer $h$. Here $s$ is the corresponding scale above and $L$ is a positive integer independent of $k$. For every sufficiently large $k$, **every** realization still contains the full rainbow union after simultaneous deletion of up to $h n^{1/3}$ vertices, all edges of up to $h$ colours, and up to $h\binom n2/k$ arbitrary additional edges. All deletions may depend on the realized colouring. [Applications](Rainbow/Applications.lean) gives explicit least-threshold statements.

The paper separates the new missing-edge estimates, closure and common-vector results from the earlier connected cases and upper constructions. This does not classify general degeneracy-two graphs or settle the minimum rule for unrestricted components. No claim of optimal constants, optimal resilience, priority or peer review is made.

## Reproduction

Use Lean **4.19.0**, Git and Python 3.10 or newer. The [toolchain](lean-toolchain) and [manifest](lake-manifest.json) pin the release and all nine external packages. Run the following in a new checkout with Lean and Lake available on the command line.

~~~sh
lake exe cache get
python verify.py --jobs 2
~~~

With existing unmodified checkouts of all nine packages and their compiled dependencies, use `python verify.py --packages /path/to/packages --jobs 2` instead. The directory must contain the package directories named by the manifest. The default is one process. The maximum is two processes with one Lean worker each. Add `--record` to replace the shipped transcript after a successful run. No new network access is needed when the pinned toolchain and packages are available locally.

The verifier checks package revisions and tracked changes, builds all 110 project modules into a fresh temporary directory, runs [Audit.lean](Audit.lean), then runs [Replay.lean](Replay.lean). The input hashes are checked again after replay. The transcript prints the types and transitive axioms of 458 named public theorems and lemmas. The whole-library audit covers **1,785 distinct declarations** including 1,408 theorem declarations. The axiom union is `propext`, `Quot.sound` and `Classical.choice`. Three recurring equation lemmas were checked for identical types and proof terms. Replay starts from an environment containing only external imports. The pinned external packages themselves are not rebuilt or replayed by this check.

## Credit

QingCaiA, 13 December 2026. OpenAI Codex contributed research, proof design, Lean implementation, testing and writing. [MIT](LICENSE) for code and [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) for the paper and documentation. [Provenance and licences](NOTICE.md).

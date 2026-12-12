# Rainbow disjoint unions with prescribed colour counts

**QingCaiA** · 13 December 2026 · With OpenAI Codex assistance

[中文摘要](README.zh-CN.md) · [Lean index](CLAIMS.md) · [Priority and attribution](PRIORITY.md)

## Abstract

We study the least eventual order at which every prescribed vector of colour multiplicities on a complete graph admits a realization avoiding a fixed rainbow graph. We give a finite sufficient condition for transferring a lower bound through arbitrary finite disjoint unions. The condition itself is equivalent to its componentwise version. In particular the minimum-order rule holds for arbitrary fixed mixtures of friendship graphs, diamonds, books, gems, cyclic pseudoforests and trees with at least one cycle in the union. Trees can be attached to these targets. We prove a stronger common-vector statement allowing simultaneous adversarial deletion of vertices, colours and edges. The main new estimates concern the effect of missing pairs in diamond and gem forcing.

## 1. Statements

All targets considered here are finite simple graphs. A rainbow embedding is injective on vertices and on **all** edge colours up to reversal of edges. Extra host edges are permitted. For a palette of size $k\ge1$ put

$$
\mathcal W_{n,k}=\left\{w\in\mathbb N_0^k:\ \sum_i w_i=\binom n2\right\}.
$$

A realization uses colour $i$ on exactly $w_i$ edges. Define $g(H,k)$ as the least $N$ such that for every $n\ge N$ and every $w\in\mathcal W_{n,k}$ there is some realization containing no rainbow $H$. Use infinity if no such $N$ exists. This is [Wu and Yan, Definition 1.3 and Question 1.5](https://arxiv.org/pdf/2309.05606v1#page=2). Lean uses the predicate `Graph.Universal` and `IsLeast`. Infinity never enters an arithmetic operation.

Write $f(k)=\sqrt{k^3/\ln k}$ and $p(k)=k^{4/3}$. We call the corresponding finite conditions in Section 2 the $f$ and $p$ conditions. The letters denote two particular regimes in this proof. There is no exhaustiveness assumption.

**Theorem 1 (transfer).** Partition $V(H)$ into finitely many parts defining graphs $H_i$, with no crossing edge. For either regime, $H$ satisfies the finite condition if and only if every $H_i$ satisfies it. Suppose also that one fixed $H_j$ admits the corresponding eventual ceiling $\lceil c_s s(k)\rceil$, where $s=f$ or $p$, $c_f=800$ and $c_p=49152$. Then there are positive integers $L,C$ such that, for every sufficiently large $k$,

$$
s(k)/L < g(H,k) \le (c_s+1)s(k),
\qquad
g(H,k) \le \min_i g(H_i,k)\le g(H_j,k)\le Cg(H,k).
$$

A part may be edgeless or disconnected. The theorem does not deduce the finite condition from separate lower bounds on $g(H_i,k)$. See [component_iff, components and minimum](Rainbow/Components.lean).

**Theorem 2 (one vector, adaptive deletions).** Under just the finite lower conditions in Theorem 1, fix a nonnegative integer $h$. There exists a positive integer $L$ such that for every sufficiently large $k$, at $n=\lfloor s(k)/L\rfloor$ there exists a realizable vector $w\in\mathcal W_{n,k}$ with the following property. For every realization and every simultaneous choice of

- at most $h n^{1/3}$ vertices,
- at most $h$ colours, and
- at most $h\binom n2/k$ arbitrary undirected edges,

the surviving graph contains a rainbow copy of all of $H$. One may also request any of the individual parts after the deletions. The integer conditions in [adaptive](Rainbow/Adaptive.lean) are $|D|^3\le h^3n$, $|F|\le h$ and $k|Q|\le2h\binom n2$, with $Q$ symmetric and counting ordered pairs. The distribution is imposed on the original complete graph. No redistribution takes place.

[resilient_joint](Rainbow/Resilience.lean) is uniform over all targets satisfying the same numerical certificate, chosen even after the deletions. For the bounded vertex and colour deletion variant see [joint](Rainbow/Forcing.lean). For sequential choices reserve the already occupied vertices and the colours used on the selected edges. The same vector works at each step. An arbitrary earlier choice of a valid copy is allowed.

**Theorem 3 (applications).** Consider nonempty fixed finite sums of the following pieces, with at least one cycle.

1. Diamonds $B_2$, bouquets of simple cycles sharing just their root, and arbitrary pseudoforests. A friendship graph is a bouquet of triangles.
2. Books $B_t=K_2\vee\overline{K_t}$ with $t\ge3$ and gems $P_5^2$.

Allow repeated additions of isolated vertices and leaves. The order is $\Theta(f(k))$ when only the first group is used and $\Theta(p(k))$ whenever the second group occurs. Both conclusions include Theorem 2. All parameters of the target are fixed. [Explicit examples](Rainbow/Applications.lean) include $mB_2$ and $mP_5^2$ for every fixed positive $m$. The individual connected orders and the pseudoforest order are credited in [PRIORITY.md](PRIORITY.md).

## 2. A finite condition with an unavailable colour

On a vertex set $S$ of size $n$, take a symmetric labelling $c$ of pairs by a finite palette. Ignore the diagonal. Write $M_B$ for the number of ordered distinct pairs labelled in $B$. Assume

$$
1\le b\le A\le b^2,\quad M_{\{i\}}\le 2A\quad\text{for all }i,
\qquad M_{\{i\}}\le 2b\quad(i\in B),\qquad n^2\le b^3.
$$

The $p$ condition tests only the smaller collection of hosts satisfying also

$$
n\le A,\qquad An\le b^3,\qquad n^3\le b^4.
$$

Define $P(n,b,A)=b^2+A(1+\ln n)$, taking $\ln 0=0$ in Lean. Fix an arbitrary unavailable label $o\notin B$. A certificate with coefficient $r\in\mathbb N_0$ means that in **every** such host,

$$
M_B > rP(n,b,A)
\quad\Longrightarrow\quad
\text{a rainbow }H\text{ avoiding }o\text{ exists inside }S.
$$

The condition is existence of some $r$. A host can carry an arbitrary set of missing edges marked $o$, subject to the same cap. This distinction makes it possible to control the range of colours used by subsequent components. [Cert, Robust and Window](Rainbow/Certificate.lean) give the exact definitions. Every $f$ certificate passes to $p$ and restriction along any subgraph embedding preserves certificates.

### 2.1. Turning a certificate into a resilience bound

Let $D$ be the deleted vertices, $F$ the banned colours and $Q$ a symmetric set of ordered pairs. Suppose $|D|^3\le h^3n$, $|F|\le h$ and $|Q|\le2hA$. Choose any label $o$, add it to $F$, and relabel edges of these colours and edges of $Q$ by $o$. Remove those colours from $B$. Write $m=2h+1$. The new label $o$ has ordered mass at most $2(h+1)A+2hA=2mA$. All other masses can only decrease.

Restrict to $S\setminus D$ and replace $(b,A)$ by $(mb,mA)$. All the size conditions persist. Since $(|D|n)^3\le h^3n^4\le h^3 b^6$, removing vertices costs at most $2hb^2$ ordered pairs. The additional loss of small pairs is at most $2mA$. The new value of $P$ is at most $m^2P$. Consequently the original inequality with coefficient

$$
r(2h+1)^2+6h+2
$$

suffices for a surviving copy. Every edge used by the new copy has its original colour. See [Cert.resilient](Rainbow/Resilience.lean). The cheaper bounded-vertex, bounded-colour version [Cert.avoid](Rainbow/Certificate.lean) has coefficient $r(h+1)^2+4(h+1)$.

### 2.2. Addition and the minimum

Suppose $H_1,H_2$ have coefficients $r_1,r_2$. Find a copy of $H_1$ avoiding $o$. Reserve its $v$ vertices and even the colours of all pairs of its image, together with $o$. Use `Cert.avoid` with $h=v+v^2+1$ for $H_2$. This works with coefficient

$$
\max\{r_1,\ r_2(h+1)^2+4(h+1)\}.
$$

The new vertices avoid the old image and no edge of the second copy can repeat a colour from the first. The formal proof [Cert.add](Rainbow/Addition.lean) checks the two cross cases in the undirected edge test. Restricting to a part proves the reverse implication. [cut_iff and component_iff](Rainbow/Components.lean) implement finite induction directly on a partition of an arbitrary labelled graph.

Subgraph monotonicity gives the ceiling. For the lower bound one bad order suffices. Section 3 supplies one feasible vector at the floor of $s(k)/L$ all of whose realizations contain $H$. A proposed universal starting order at most this floor fails at that very order. No monotonicity at a single order is assumed. The bound for $H_j$ divided by this lower bound gives $C=(c_s+1)L$. The proof [minimum](Rainbow/Components.lean) compares $g(H,k)$ with **every** valid starting order for every part, even when some parts have no such order.

## 3. Exact budgets for both regimes

Use the earlier integer constructions in [Budget](Rainbow/Budget.lean) and [FanBudget](Rainbow/FanBudget.lean). They assign a common integer $b$ to a block of small labels and distribute the remaining edges by quotient and remainder among the other labels. All realizability statements are witnessed using [any_budget](Rainbow/AnyBudget.lean). The following details ensure a single scale is used throughout a mixed construction.

For $f$, `eventual_strong` permits arbitrary fixed coefficients of $b^2$ and $A(1+\ln n)$. Choose both equal to the required coefficient. For $p$, the strengthened `book_budget` retains $b\le A$ and $Ab\le 2n^2$. The other hypotheses imply $n^2\le An\le b^3$. For $x=n^{1/4}$ we have $1+\ln n\le4x$ and $n^2x\le b^3$ by $n^3\le b^4$. Hence $A(1+\ln n)\le8b^2$. Taking coefficient $9r+1$ in `book_budget` suffices at $p$. These calculations, including floor operations, are in [Forcing](Rainbow/Forcing.lean).

At either scale the sum of small quotas exceeds $rP$ and the ordered mass is twice this sum. Since all individual quotas are at most $A$, $\binom n2\le kA$. This proves that the edge-deletion allowance in Theorem 2 fits Section 2.1. The integer $L$ is chosen before the palette size. The vector is chosen before the realization, the deletions and the target in the uniform version.

## 4. Diamonds when an entire colour is forbidden

For $x\ne y$ with $c(x,y)\ne o$, call $z$ a valid page if $xyz$ is a rainbow triangle avoiding $o$. The page has ink set $\{c(x,z),c(y,z)\}$. In a host with no surviving rainbow diamond the ink sets on any such spine are pairwise intersecting. The ink set of one page, augmented by the spine colour and $o$, gives a list of at most four colours. For any tip $z$ distinct from the spine endpoints, either its two colours agree or at least one belongs to the list. If there is no valid page, the last two labels suffice. This is [diamond_lists](Rainbow/Holes.lean). A missing spine itself has **no** such requirement.

The following estimate incorporates the missing spines. Throughout this section assume the $f$ hypotheses and no surviving diamond.

$$
M_B \le 200000000000096 b^2 + 800000000000000000 A(1+\ln n).
$$

The proof builds on the incidence selection in [the book project](https://github.com/QingCaiA/rainbow-book-quotas/tree/63770dba3aa99f14d206d3d3ae99503dfb4b5ed1). We describe the charges needed to make every selected diamond intact.

**Initial thinning.** Every vertex $x$ has at most $24b$ neighbours on $B$-edges, even before controlling the maximum missing degree. To see why, let $U$ be these neighbours. All spines $xy$ for $y\in U$ are intact. Write $D_y$ for their lists. For $y,z\in U$, charge the diagonal, those $z$ with $c(x,z)\in D_y$, and those with $c(y,z)=c(x,y)$. Each row has at most $1+5b$ such charges. Outside the charges in both directions, $c(y,z)$ belongs to both $D_y$ and $D_z$. The two-sided bound [both](Rainbow/Spines.lean) counts at most $3|U|\cdot4b$ ordered pairs of this type by splitting colours according to list frequency, using $A\le b^2$. This proves the row bound in [Light](Rainbow/Light.lean).

Remove each vertex whose missing degree times $b$ exceeds $A$. Their number is at most $2b$ by the total missing mass. The row bound pays at most $96b^2$ for the loss. In the remaining host every missing degree is at most $b$ and, more importantly, at most $A/b$. See [diamond_damage](Rainbow/Damage.lean).

**Stars and lists.** Work in this remaining host. Bright vertices in a set $T$ have a monochromatic star of size greater than $10a$ in $T$. Counting the three ways a list can be met bounds the number of non-bright vertices by $2+90a+b$. The additional $b$ term pays for missing spines from the fixed observer, for which all tips could fail. For a fixed external vertex $x$, record the labels occurring in more than $a$ lists of spines $xz$, $z\in T$. If a tip $v$ has star colour $i$ and $c(x,v)\ne i$ is unrecorded, at least $6a$ lists contain $i$ when the missing degree is at most $a$. Indeed, out of more than $10a$ leaves one loses at most $a$ to $c(x,v)$, at most $a$ to missing spines and at most one to the observer itself. The frequency bound and the global colour cap control such tips. [Light](Rainbow/Light.lean) and [Frame](Rainbow/Frame.lean) make these deductions at two choices of $a$.

**Comparing two incidences.** First discard vertices without a star of size greater than $10b$ in the remaining host. There are at most $93b$ of them. For any subsequent $T$ of size greater than $10^7b$, take

$$
a=\lfloor |T|/10^7\rfloor,\qquad s=\lfloor A/a\rfloor+\lfloor\sqrt b\rfloor+1.
$$

If every vertex has $B$-degree greater than $2\cdot10^{10}s$ in $T$, [select_grid](Rainbow/Grid.lean) produces a set $E$ of incidences $(w,y)$ with at least $10^6ad$ entries, at most $d$ per first coordinate and $d\ge10^{10}s$. The first coordinate has a star with more than $10\cdot50000a$ leaves and the second has no star larger than $10a$ in $T$. An incidence has a small colour. Its tip lists that colour at the coarser scale, the colour is infrequent among those lists, and the row does not list it at the finer scale. The selection pays for common colours and unrecorded entries by the summed bound $3500s|T|$ in [Frame.total](Rainbow/Frame.lean).

For two incidences $(w,y),(w',y')$, the intended spine is $yy'$ and the two pages are $w,w'$. In the absence of a clash in either direction, the cross edges have the corresponding large star colours, the small colours are distinct, the large colours are distinct, and the spine colour is separate from all four. The two large star colours are available because missing degrees are at most $b$. The new clash $c(y,y')=o$ for different tips costs at most $24A$ per fixed incidence. There are at most $A/b$ such tips and each tip occurs in at most $24b$ incidences.

For clarity, one of the other clash bounds requires additional care. When a column contains at most $2A/b$ entries, the $b$-bound on one small colour controls a repetition on the spine. For a heavier column, use a star of the tip in the full remaining host. Some incidence of the column has first endpoint of degree at most $b$ in that star colour, by the global cap. The two page comparisons in [three_choices and transfer](Rainbow/Transfer.lean) force a competing tip to have degree at least $b$ in a specified star colour unless a recorded repetition has occurred. Both comparisons exclude $o$ among the candidate colours. The first discards at most $5a$ leaves by label, the second uses the bounds $4b+4b+b$ against more than $10b$ leaves. [GridCosts](Rainbow/GridCosts.lean) sums the alternatives.

The complete directed clash count per incidence is at most $30000ad$. Every pair must clash in at least one direction by the page intersection property on an intact spine. This contradicts $|E|\ge10^6ad$. See [Grid.impossible](Rainbow/DiamondStep.lean).

**Summation.** The resulting vertex deletion bound has a constant term $2\cdot10^{10}(\lfloor\sqrt b\rfloor+1)$ and an inverse-size term $4\cdot10^{17}A/|T|$. The former sums within a constant times $b^2$ by $n^2\le b^3$. The latter is harmonic. The terminal set has at most $10^7b$ vertices. [diamond_bound](Rainbow/DiamondBound.lean) and the initial thinning give the displayed estimate, hence [diamond_cert](Rainbow/Books.lean).

## 5. Books and gems at the four-thirds scale

We use an incidence estimate with a **variable missing-degree cutoff**. For every positive or zero integer $s$, allow lists $L_{xy}$ of size at most $q$, lists $J_{xz}$ of size at most two, and vertex sets $Z_{xy}$ of size at most $s$. On an intact spine $xy$, consider a tip $z$ distinct from both endpoints, with missing degree at most $s$ and $z\notin Z_{xy}$. Require one of the following.

- $c(x,z)=c(y,z)$.
- At least one of these two colours lies in $L_{xy}$.
- $c(x,y)$ belongs to both $J_{xz}$ and $J_{yz}$.

The lists and sets may depend on $s$. This is [Supply](Rainbow/Relaxed.lean).

**Books.** Without a surviving $B_t$, on each intact spine a maximal collection of valid pages with pairwise disjoint ink sets has size less than $t$ for $t\ge1$. Its colours, the spine colour and $o$ suffice. Thus $q=2(t-1)+2$ works with empty exceptions. The Lean proof in [book_lists](Rainbow/Supply.lean) also handles $t=0$ directly.

**Gems.** Fix a valid page $z$ on $xy$. Call it flexible if after banning any six additional colours one can choose a valid page $w$ with both inks outside this set and $zw$ intact. In a gem-free surviving graph the following consequences hold.

1. For a flexible $z$ and a valid $w$ with disjoint inks and intact $zw$, the colour of $zw$ must equal $c(x,y)$. If it differs, choose a further page avoiding the colours needed by the proposed path. Trying the two orders of $z,w$ forces $c(z,w)$ into $\{c(x,z),c(x,w)\}$. Interchanging $x,y$ forces it into the disjoint set $\{c(y,z),c(y,w)\}$.
2. If $z$ is flexible on both $xy$ and $xu$, the colour $c(x,u)$ belongs to $\{c(x,y),c(y,z)\}$. Choose an auxiliary page $w$ on the first spine and a page $t$ on the second, avoiding previously specified inks. The first consequence determines $zw$ and $zt$. Otherwise the apex $z$ and path $t,x,w,y$ give seven distinct available colours. The [seven-edge verification](Rainbow/Hot.lean) checks vertex injectivity as well.

For each incident pair $xz$ use one witnessing flexible spine to define the two-element list $J_{xz}$ from consequence 2. If all eligible valid pages of $xy$ are flexible, these lists suffice along with $o$ and the spine colour. Otherwise select **one** non-flexible eligible page $v$. Its obstruction is a set of at most six colours. Add $c(x,v)$ to handle $v$ itself. Any other valid page missing that list must be adjacent to $v$ by a missing edge. Take $Z_{xy}$ to be the missing neighbourhood of $v$, of size at most $s$. This proves [gem_lists](Rainbow/Supply.lean) with $q=10$, allowing slack.

**The estimate.** Suppose the list condition holds on each induced subset. Remove vertices of missing degree greater than $b$. Total ordered loss is at most $4b^2$ because at most $2A/b$ vertices are removed and $An\le b^3$. In the remainder the row argument with cutoff $b$ gives small degree at most $(5q+16)b$ and at most $3+(2q+3)10a+2b$ non-bright vertices at scale $a$. The two $b$ charges cover missing spines at an observer and exceptional tips in $Z_{xy}$. See [GemDegree](Rainbow/GemDegree.lean).

Keep $S$ as the full remaining host, $T$ as the current layer, $M=200(q+1)$. Stop if $|T|\le Mb$. Otherwise set $a=\lfloor |T|/M\rfloor$ and **choose the lists anew** at $s=\lfloor A/a\rfloor+1$. Postpone vertices of missing degree greater than $s$ in $S$. At most $2a$ such vertices occur. Process the other bright vertices $W$ in $T$, leaving at most $|T|/4$ vertices for recursion. For an observer $x\in S$, record colours present on more than $a$ lists $L_{xz}$ for $z\in T$.

Here is the new exception count. At most $2Ms$ tips occur in more than $a$ of the sets $Z_{xz}$, by summing their sizes over $z$ and using $|T|\le2Ma$. For any other unrecorded small edge $xv$ with $v\in W$, compare the more than $10a$ leaves of a star at $v$ against the lists on spines from $x$. At most $a$ leaves give missing spines, at most $a$ give the exceptional tip $v$, and at most one equals $x$. If the small label and star label are both unrecorded they each cost at most $a$ more leaves. The remaining alternative involves both incident lists. Except when a colour frequent in $J_{zv}$ also has degree greater than $a$ at $x$ into $T$, this costs at most $2a$ leaves. The exceptional observer count for fixed $v$ is bounded by applying the global cap to each such frequent colour.

More precisely, writing $|T|\le ma$, the three totals for a recorded star colour, an exceptional observer and a frequently exceptional tip sum to at most $|S|m(q+5)s$. This is [unlisted](Rainbow/Omissions.lean). It is important here that the exceptional-set allowance follows $A/a$ at the current scale.

[GemLayers](Rainbow/GemLayers.lean) accumulates the lists into sets of length at most $\ell$ with $\ell^2 b\le16(Mq)^2|S|$. If $U$ is the terminal set then $|U|\le Mb$. With $K=100M^3$, the accumulated number $e$ of ordered small pairs $xy$ with $y\notin U$ and the colour missing from the accumulated list at $x$ satisfies

$$
 b(|S|+b)e\le |S|K(A|S|).
$$

Thus $e\le Kb^2$. For edges listed at both ends the two-sided estimate and $|S|^3\le b^4$ give at most $24Mq b^2$ ordered pairs. Charging incidences at $U$ by the row bound and allowing both directions for omissions finishes the estimate

$$
M_B \le \big(24Mq+2(M(5q+16)+K)+1+4\big)b^2.
$$

The last four units restore the first missing-degree deletion. See [gem_bound](Rainbow/GemLower.lean), [medium_damage](Rainbow/Damage.lean) and [Books](Rainbow/Books.lean). This yields certificates both for every fixed book and for the gem.

## 6. Flowers, forests and upper bounds

The proof for flowers starts with [the earlier rooted-cycle obstruction](https://github.com/QingCaiA/rainbow-cactus-order/blob/6e25c994b5a5d3b9dc554a45c0556e3dd7b4a233/Rainbow/Roots.lean). A root has supply at level $h$ if, after excluding any at most $h$ other vertices and $h$ colours, it supports each requested cycle length from 3 to $h$. The contrapositive mass estimate `no_roots` has the form $R_h b^2+T_h A(1+\ln n)$ when no vertex has supply. It is imported with proof.

Use $h=2|V(H)|+3$. If at most $h$ roots have supply at level $h+1$, delete them. This costs at most $2hb^2$ ordered pairs by the size bound. No new supply can arise under restriction. Hence coefficient $R_{h+1}+T_{h+1}+2h$ guarantees more than $h$ roots. Map all bouquet centres injectively to these vertices. At each petal retain the images of all older vertices, exclude the previous colours and explicitly include $o$ in the forbidden palette. [Flowers](Rainbow/Flowers.lean) keeps both injectivity assertions as well as avoidance of $o$. [Wind](Rainbow/Wind.lean) verifies the labelling of the standard friendship graph.

For an arbitrary certified base, present its edges once each, in any orientation, and fix a construction by adding leaves or isolated vertices. Let $u$ be twice the final number of vertices plus the initial edge count plus three. Peel $u$ layers of low colour degree, using [peel](Rainbow/Peel.lean). At most $40u^2b^2$ of the small ordered pairs are lost per layer. Increase the base coefficient by $40u^3$ and place it in the innermost layer. Use the successive outer layers to extend one vertex at a time. The exclusion set for a leaf contains all occupied colours and $o$. To insert an isolated vertex one only needs a new point. The positive remaining mass supplies a seed even for an empty base. The [forest extension](Rainbow/Fringe.lean) works in either regime and [trees](Rainbow/Adaptive.lean) gives the undirected form.

A pseudoforest is handled by orienting its cycles and its attached rooted forests. The formal statement [sparse](Rainbow/Sparse.lean) starts from ordinary adjacency, symmetry, looplessness and the requirement that every induced subgraph have at most as many edges as vertices. [Graph.orient](Rainbow/EmbedGraph.lean) constructs the presentation. Apply addition to the disjoint cycles and the forest lemma to the remaining vertices.

Finally, the inherited cut construction excluding every rainbow cycle gives the $f$ ceiling for these cyclic pieces. The [book construction](Rainbow/BookUpper.lean) excludes all books with at least three pages at $12288p(k)$. The [local palette construction](Rainbow/Results.lean) excludes a gem at $49152p(k)$ for $k\ge4096$. For a mixture use the latter coefficient also for the book ceiling. The [sum rule](Rainbow/Thresholds.lean) combines these facts with the implication from the $f$ condition to the $p$ condition. This proves Theorem 3.

## 7. Scope and verification

The certificate is sufficient for the lower bound. No converse from the asymptotic order to the certificate is proved. Identifying vertices of different pieces lies outside the disjoint-union rule. The deletion guarantees are sufficient, with no optimality assertion. Constants for individual targets can be large. The new claims concern fixed targets, not targets growing with $k$.

The mathematical proof files are under [Rainbow](Rainbow/). The explanatory text draws on the earlier QingCaiA proofs identified in [NOTICE.md](NOTICE.md). All numerical inequalities used as proof obligations are checked within Lean. The [transcript](verification/check.txt) records the proof inputs, declaration audit and kernel replay. The results have not been peer reviewed.

---
title: A near-cubic lower bound on the extension complexity of the spanning tree polytope
---

```{include} ../_generated/provenance/spanning-tree-xc-lower-bound.md
```

:::{note}
This entry formalizes results of the paper *A Near-Cubic Lower Bound on the Extension
Complexity of the Spanning Tree Polytope* by Nico Pelleriti and Sebastian Pokutta
[@pelleriti2026near]: the [near-cubic lower bound](#near-cubic) (Theorem 1.1) and its form
for one row size after deleting tight rows (Theorem 1.2), the double-broom bound
(Theorem 1.3), the uniform cap on positive rectangles of the subtour slack matrix
(Theorem 4.10), the nonnegative-rank lower bound for the full slack matrix (Corollary 4.12),
the self-scaled bounds (Propositions 5.1 and 5.2), and the transfer to graph minors with the
[sparse-graph consequences](#sparse-graphs) (Lemma A.1 and Corollary A.2).
The numbering follows the second arXiv version; the first, titled *A Superquadratic Lower
Bound on the Extension Complexity of the Spanning Tree Polytope*, had the double-broom bound
as its main theorem. The [refinement to three logarithms](#three-log) and the
[sharper covering bounds](#sharp-layers) are subsequent additions, not statements of the
paper.
:::

The spanning tree polytope of $K_n$ has extension complexity
[](#def-extended-formulations-core-xc) **between $\Omega(n^3/(\ln n)^3)$ and $O(n^3)$**.
The upper bound is classical [@martin1991using]. For formulations that respect vertex
relabeling, $\binom n3$ inequalities are necessary ([](#cor-spanning-tree-symmetric-ef-exact-lp),
see @pokutta2026approximate). The new lower bounds fix the polynomial exponent at three
**without symmetry**. The [first one](#near-cubic) loses seven logarithms and holds from
$\ln n\ge10^4$ on; its [refinement](#three-log) loses three, but only from an astronomically
large threshold on. Whether the logarithmic loss can be removed remains open.

One row size suffices. The [proof](near-cubic.md) chooses a tree after seeing the proposed
factorization. In this one column, omitting a vertex and omitting two adjacent vertices
impose incompatible requirements on the same numerical factors. In contrast, the separate
[double-broom argument](#sharp-layers) determines the fractional rectangle covering number
up to a factor $1+o(1)$, at the smaller order $n^2\ln n$.

## Statements

Throughout, $P_n$ is the spanning tree polytope
[](#def-extended-formulations-core-spanning-tree-polytope) of $K_n$, and the full slack matrix
$M_n$ [](#def-spanning-tree-min-split-matrix) has a row for every subtour inequality
$x(E(S))\le|S|-1$ with $2\le|S|\le n-1$ and for every nonnegativity inequality, and a column for
every spanning tree $T$; the subtour entries are $M_n(S,T)=|S|-1-|E(T)\cap E(S)|$
[@edmonds1971matroids]. Write $A_n$ for the subtour part and $A_{n,s}$ for its restriction
to rows of cardinality $s$, keeping all tree columns.

(near-cubic)=
## The near-cubic bound

```{prf:definition} Integer threshold
:label: def-spanning-tree-xc-lower-bound-near-cubic

For $L=\ln n\ge10^4$, put
$$
  R(n)=\left\lfloor\frac{n^3}{10^{90}L^7}\right\rfloor+1.
$$
```

```{prf:theorem} Unrestricted extension complexity
:label: thm-spanning-tree-xc-lower-bound-near-cubic

For $n>0$ and $L=\ln n\ge10^4$, $\operatorname{xc}(P_n)\ge R(n)$. Equivalently, every
real linear extension of $P_n$ with $r$ inequalities satisfies
$$
  r>\frac{n^3}{10^{90}L^7}.
$$
```

```{prf:corollary} Ordinary edge coordinates and explicit real matrices
:label: cor-spanning-tree-xc-lower-bound-matrix

Under the same hypotheses, let $E_n$ be the set of unordered pairs of **distinct** vertices.
If, in $\mathbb R^{E_n}$,
$$
  \{Py+t:y\in\mathbb R^d,\ Ay\le b,\ Ey=h\}
  =\operatorname{conv}\{\chi^T:T\text{ is a spanning tree of }K_n\},
$$
then $A$ has more than $n^3/(10^{90}L^7)$ rows. The matrices and vectors are real, and $d$
and the number of equations are arbitrary. The extension need not be bounded.
```

```{prf:corollary} No fixed power saving
:label: cor-spanning-tree-xc-lower-bound-power

For every $\varepsilon,C>0$, all sufficiently large $n$ and every extension of $P_n$ with
$r$ inequalities, $C n^{3-\varepsilon}<r$.
```

```{prf:theorem} One linear-size layer separates nonnegative rank from the self-scaled bound
:label: thm-spanning-tree-xc-lower-bound-linear-layer

For $n>0$, $\ln n\ge10^4$ and **every** integer $n/16\le s\le n/8$,
$$
\begin{aligned}
 R(n)&\le\operatorname{rank}_+(A_{n,s})\le\operatorname{rank}_+(A_n)
       \le\operatorname{rank}_+(M_n)\le\operatorname{xc}(P_n),\\
 \tau_+(A_{n,s})&\le\mathrm e\,n(n-1).
\end{aligned}
$$
```

```{prf:theorem} Deleting tight rows
:label: thm-spanning-tree-xc-lower-bound-residual

Under the same hypotheses, choose any $m$ spanning trees $T_1,\ldots,T_m$ with $4m\le s$.
Delete from $A_{n,s}$ every row $S$ for which $T_i[S]$ is connected for at least one $i$.
The remaining matrix, still with **all** tree columns, has nonnegative rank at least $R(n)$.
```

```{prf:proof} of [](#thm-spanning-tree-xc-lower-bound-residual) and [](#thm-spanning-tree-xc-lower-bound-linear-layer)
:nonumber:

In each chosen tree, at most $n/s$ vertices meet all connected $s$-sets. Indeed, root the
tree and repeatedly pick a remaining connected $s$-set whose top vertex is deepest. Its top
vertex belongs to every remaining set intersecting it, so record the vertex and discard all
such sets. The picked sets are disjoint. Removing the recorded vertices for all $m$ trees
leaves at least $3n/4$ vertices, and every $s$-set there survives. The
[numerical argument](near-cubic.md) proves the rank bound on this restriction, with tree
columns still spanning all of $K_n$.

Take $m=0$ for the layer result. Restrict factorizations to submatrices and use
[](#lem-spanning-tree-xc-lower-bound-bridge) and
[](#prop-spanning-tree-xc-lower-bound-layer-self-scaled).
```

```{prf:proof} of [](#thm-spanning-tree-xc-lower-bound-near-cubic), [](#cor-spanning-tree-xc-lower-bound-matrix) and [](#cor-spanning-tree-xc-lower-bound-power)
:nonumber:

Taking $s=\lfloor n/8\rfloor$ in [](#thm-spanning-tree-xc-lower-bound-linear-layer)
gives the extension bound. Restoring the zero diagonal coordinates used in the formal
definition of $P_n$ is linear and costs no inequalities. Finally $(\ln n)^7=o(n^\varepsilon)$
for every $\varepsilon>0$.
```

For example, $s=\lfloor n/8\rfloor$ permits $\lfloor n/32\rfloor$ arbitrary trees.
The proof uses branching trees, not a restriction to trees of radius two.
The [clique-minor consequences](#sparse-graphs) include a lower bound of order
$N^{3/2}/(\ln N)^7$ on explicit subcubic graphs with $N$ vertices.

(three-log)=
## Three logarithms

A refinement of the same approach loses only three logarithms. Its explicit threshold
$\ln\ln n\ge500000$ is astronomically large, so for all $n$ of practical size the
[near-cubic bound](#near-cubic) is the stronger statement.

```{prf:definition} Three-log threshold
:label: def-spanning-tree-xc-lower-bound-three-log

For $\ln\ln n\ge500000$, put
$$
  R_3(n)=\left\lfloor\frac{n^3}{10^{430}(\ln n)^3}\right\rfloor+1.
$$
```

```{prf:theorem} Unrestricted extension complexity, three logarithms
:label: thm-spanning-tree-xc-lower-bound-three-log

For $n>0$ with $\ln\ln n\ge500000$, $\operatorname{xc}(P_n)\ge R_3(n)$. Equivalently, every
real linear extension of $P_n$ with $r$ inequalities satisfies
$$
  r>\frac{n^3}{10^{430}(\ln n)^3}.
$$
```

```{prf:corollary} Explicit real matrices
:label: cor-spanning-tree-xc-lower-bound-three-log-matrix

If $\ln\ln n\ge500000$, then in the setting of [](#cor-spanning-tree-xc-lower-bound-matrix)
the matrix $A$ has more than $n^3/(10^{430}(\ln n)^3)$ rows.
```

```{prf:corollary} Order $n^3/(\ln n)^3$
:label: cor-spanning-tree-xc-lower-bound-three-log-asymptotic

For all sufficiently large $n$, every extension of $P_n$ with $r$ inequalities satisfies
$r>n^3/(10^{430}(\ln n)^3)$. In particular $\operatorname{xc}(P_n)=\Omega(n^3/(\ln n)^3)$.
```

```{prf:theorem} One row size after deleting tight rows
:label: thm-spanning-tree-xc-lower-bound-three-log-residual

Let $\ln\ln n\ge500000$ and let $s$ be an integer with $n/16\le s\le n/8$. Choose any $m$
spanning trees $T_1,\ldots,T_m$ with $4m\le s$, and delete from $A_{n,s}$ every row $S$ for
which $T_i[S]$ is connected for at least one $i$. The remaining matrix, with **all** tree
columns, has nonnegative rank at least $R_3(n)$.
```

```{prf:theorem} The same layer and the self-scaled bound
:label: thm-spanning-tree-xc-lower-bound-three-log-layer

Under the same hypotheses on $n$ and $s$, $\operatorname{rank}_+(A_{n,s})\ge R_3(n)$, while
$\tau_+(A_{n,s})\le\mathrm e\,n(n-1)$.
```

```{prf:proof} of [](#thm-spanning-tree-xc-lower-bound-three-log-residual) and [](#thm-spanning-tree-xc-lower-bound-three-log-layer)
:nonumber:

The deletion argument is the one for [](#thm-spanning-tree-xc-lower-bound-residual): at
least $3n/4$ vertices remain on which every $s$-set survives. On these rows the
[three-log argument](three-log.md) excludes every nonnegative factorization with at most
$n^3/(10^{430}(\ln n)^3)$ terms. For the layer take $m=0$, and use
[](#prop-spanning-tree-xc-lower-bound-layer-self-scaled) for the self-scaled bound.
```

```{prf:proof} of [](#thm-spanning-tree-xc-lower-bound-three-log), [](#cor-spanning-tree-xc-lower-bound-three-log-matrix) and [](#cor-spanning-tree-xc-lower-bound-three-log-asymptotic)
:nonumber:

Take $s=\lfloor n/8\rfloor$ and $m=0$, and use [](#lem-spanning-tree-xc-lower-bound-bridge).
The matrix form follows as for [](#cor-spanning-tree-xc-lower-bound-matrix), and the
threshold holds for all sufficiently large $n$.
```

The argument has a limit of its own: the explicit conditions under which it excludes a
factorization with $r$ terms imply $r(\ln n)^3<n^3$, for every choice of its parameters. So the
same bookkeeping cannot lose fewer than three logarithms. This is `ThreeLog.Criteria.ceiling` in
`NearCubic/Three/Ceiling.lean`; it is a statement about the proof, not about extension
complexity.

## The original double-broom bound

```{prf:definition} Explicit bound
:label: def-spanning-tree-xc-lower-bound-explicit-bound

For a natural number $n$ let
$$
\beta(n)\ =\ \Bigl\lfloor\frac1{25}\binom n2\Bigl(\Bigl\lfloor\tfrac14\log_2n\Bigr\rfloor-3\Bigr)\Bigr\rfloor ,
$$
where the inner difference is read as $0$ if it is negative. For $n\to\infty$ this is
$(\tfrac1{200}+o(1))\,n^2\log_2n$.
```

```{prf:theorem} Superquadratic extension complexity, explicit form
:label: thm-spanning-tree-xc-lower-bound-explicit

For every $n\ge2^{20}$, every extended formulation of $P_n$ has at least $\beta(n)$ inequalities:
$\operatorname{xc}(P_n)\ge\beta(n)$.
```

```{prf:theorem} Superquadratic extension complexity
:label: thm-spanning-tree-xc-lower-bound

There is an absolute constant $c>0$ such that $\operatorname{xc}(P_n)\ge\lceil c\,n^2\log n\rceil$
for all sufficiently large $n$.
```

```{prf:lemma} Nonnegative rank and extension complexity
:label: lem-spanning-tree-xc-lower-bound-bridge

For $n\ge3$, the nonnegative rank [](#def-extended-formulations-core-nonneg-rank) of $M_n$ is at
most $\operatorname{xc}(P_n)$.
```

The original rank lower bound uses a weighted rectangle argument. A *double broom* with spine $a$–$t$–$b$ is
a spanning tree in which the *hubs* $a$ and $b$ are adjacent to the *middle vertex* $t$ and every
other vertex is a leaf of $a$ or of $b$. For $0<p\le\frac1{16}$, the *planted experiment* $\Pi_p$
chooses an ordered triple $(a,b,t)$ of distinct vertices uniformly at random and gives every other
vertex independently one of three labels: $\mathsf P$ (leaf of $a$) with probability $\frac12$,
$\mathsf S$ (leaf of $b$, in the row) with probability $p$, and $\mathsf Q$ (leaf of $b$, not in the
row) with probability $\frac12-p$. It plants the row $S$ consisting of $a$, $b$ and the vertices
with label $\mathsf S$ together with the corresponding double broom $T$; the planted entry has
slack $M_n(S,T)=1$. The *levels* are $p_j=2^{-j}$ for $4\le j\le j_1=\lfloor\frac14\log_2n\rfloor$,
and the weighting is $\mu=\binom n2\sum_j\Pi_{p_j}$, of total mass $\binom n2(j_1-3)$. A *positive
rectangle* is a pair of a set $\mathcal A$ of subtour rows and a set $\mathcal B$ of spanning trees
with $M_n(S,T)>0$ for all $S\in\mathcal A$ and $T\in\mathcal B$.

```{figure} ./images/planted-entry.svg
:name: fig-spanning-tree-xc-lower-bound-planted
:alt: A double broom with spine a, t, b drawn thick: the hubs a and b are joined through the middle vertex t. Four leaves on the left belong to a (label P, probability 1/2). Leaves on the right belong to b: three of them, drawn thick, have label S (probability p) and lie in the row S, which is the shaded box around a, b and these three leaves; the others have label Q (probability 1/2 - p). A rounded frame around a, t, b and all leaves of b marks the large ground X, the vertices without label P.
:width: 100%

A planted entry $(S,T)$ of $\Pi_p$. The vertices with label $\mathsf P$ are leaves of $a$; all
other vertices are leaves of $b$, and those with label $\mathsf S$ form the row $S$ (shaded)
together with the two hubs. Hence $T[S]$ consists of the isolated vertex $a$ and a star at $b$
(thick), and $M_n(S,T)=1$. The large ground $X$ (frame) consists of all vertices without label
$\mathsf P$.
```

```{prf:theorem} Uniform rectangle cap
:label: thm-spanning-tree-xc-lower-bound-cap

For every $n\ge2^{20}$ and every positive rectangle $\mathcal A\times\mathcal B$, the $\mu$-mass of
the planted entries in $\mathcal A\times\mathcal B$ is less than $25$.
```

```{prf:corollary} Superquadratic nonnegative rank
:label: cor-spanning-tree-xc-lower-bound-rank

For every $n\ge2^{20}$, the nonnegative rank of $M_n$ is at least $\beta(n)$.
```

## Proofs of the bridge and double-broom bound

```{prf:proof} of [](#lem-spanning-tree-xc-lower-bound-bridge)
:nonumber:

The rows of $M_n$ are the slacks of the affine functions $x\mapsto|S|-1-\sum_{e\in E(S)}x_e$ and
$x\mapsto x_e$ at the incidence vectors of the spanning trees, so $M_n$ is a slack matrix
[](#def-extended-formulations-core-slack-matrix) with nonnegative entries. For $n\ge3$ the path
$0-1-\dots-(n-1)$ and its relabeling by the transposition of $0$ and $1$ are spanning trees with
different incidence vectors. The lower bound through slack matrices
[](#thm-extended-formulations-core-slack-lower-bound) applies, and the convex hull of the incidence
vectors is $P_n$.
```

````{prf:proof} of [](#thm-spanning-tree-xc-lower-bound-cap)
:nonumber:

Fix a positive rectangle with row set $\mathcal A$. A planted entry in it must avoid every row of
$\mathcal A$ that is connected in the planted double broom
([](#fig-spanning-tree-xc-lower-bound-zeros)): (Z1) rows containing $a$, $b$ and $t$; (Z2) rows
through $a$ inside the leaves of $a$ together with $t$; and (Z3) rows through $b$ inside the
*large ground* $X$ of all vertices without label $\mathsf P$, with $a$ removed. Apart from $a,b,t$,
the set $X$ is uniformly random at every level, and the vertices with label $\mathsf S$ form a
$2p$-random subset of it.

```{figure} ./images/connected-rows.svg
:name: fig-spanning-tree-xc-lower-bound-zeros
:alt: Three copies of a double broom with spine a, t, b, each with a shaded region. (i) A row containing a, b and t. (ii) A row containing a, inside a, its leaves and t. (iii) A row containing b, inside b, its leaves and t.
:width: 100%

The three kinds of rows $A$ that are connected in a double broom; here $P$ consists of $a$ and its
leaves, and $Q$ of $b$ and its leaves. A positive rectangle that contains the planted entry has no
such row of the planted tree: these are the conditions (Z1)–(Z3).
```

1. *Decoupling.* Given the row and the spine, avoiding the rows on the side of $a$ is a decreasing
   event in the set of leaves of $a$, and avoiding the rows inside $X$ is an increasing one. By
   Harris' inequality [@harris1960lower] the two events may be evaluated on two independent copies
   of the leaf set. This gives a second, independent *small ground* $G$
   ([](#fig-spanning-tree-xc-lower-bound-grounds)).

   ```{figure} ./images/two-grounds.svg
   :name: fig-spanning-tree-xc-lower-bound-grounds
   :alt: Two overlapping ellipses: the small ground G on the left and the large ground X on the right. The vertex a lies in X but not in G; t and b lie in both. A shaded region in the overlap U = G ∩ X contains the rest Y = S \ {a} of the row. Two outlined curves mark rows that a capture must avoid: one through a inside {a} ∪ (G \ Y), forbidden by (Z2), and one through b inside X \ {a}, forbidden by (Z3).
   :width: 75%

   The two grounds after decoupling. The small ground $G$ consists of $b$, $t$, the vertices with
   label $\mathsf S$ and one copy of the leaves of $a$; the large ground $X$ consists of all vertices
   outside the other copy. The first hub $a$ lies in $X\setminus G$, and the rest $Y=S\setminus\{a\}$
   of the row lies in $U=G\cap X$. A capture requires that $\mathcal A$ has no row through $a$ inside
   $\{a\}\cup(G\setminus Y)$ (condition (Z2)) and no row through $b$ inside $X\setminus\{a\}$
   (condition (Z3)); the outlined curves indicate such forbidden rows.
   ```
2. *Implications on the large ground.* Let $D_b(X)$ be the set of vertices other than $b$ that lie
   in every row of $\mathcal A$ through $b$ inside $X$, and $E_b(X)$ the set of vertices of $X$ in
   no such row. On a captured entry, $a\in D_b(X)\subseteq S$, $t\in E_b(X)$ and
   $S\cap E_b(X)=\emptyset$. These sets do not depend on the level
   ([](#fig-spanning-tree-xc-lower-bound-implications)).

   ```{figure} ./images/implications.svg
   :name: fig-spanning-tree-xc-lower-bound-implications
   :alt: A frame X containing several vertices and three shaded ellipses, the rows through b inside X. The vertices b and a lie in all three ellipses; their common part other than b is D_b(X), which contains a. The vertex t lies in none of the ellipses and belongs to E_b(X).
   :width: 55%

   Implications on the large ground. The shaded sets are the rows of $\mathcal A$ through $b$ inside
   $X$, one of which is the planted row $S$. Their common elements other than $b$ form $D_b(X)$, which
   must contain the first hub $a$; the vertices of $X$ in none of them form $E_b(X)$, which must
   contain $t$. Both sets depend only on $X$ and $b$, not on the level.
   ```
3. *Links on the small ground.* For a fixed first hub, the rows that pass the test on the side of
   $a$ form an intersecting family on $G\cap X$. Call the *link density* of a second hub $b$ the
   probability, for a $q$-random set avoiding $E_b(X)$, of forming such a row together with $b$;
   here $q\le4p$. Two links are cross-intersecting after projection to a common ground, and
   cross-intersecting families satisfy $\mu_q(\mathcal P)\mu_q(\mathcal Q)\le(q/(1-q))^2$. Hence at
   most one hub has link density above $3q$.
4. *Regular hubs.* Call $b$ regular if $|D_b(X)|\ge2$, or if its link density is at most $3q$. In
   the first case the second implied label must lie in the row; in the second case the link is
   sparse. Either way, with $e=|E_b(X)|$ and $x=|X|$, the probability of a capture with a regular
   hub, given $X$ and $b$, is at most
   $$
   \frac{6\cdot2p\cdot e\,(1-2p)^{e-1}}{(x-1)(x-2)} .
   $$
   Since $e$ does not depend on the level and $y\,e(1-y)^{e-1}\le2\bigl((1-\tfrac y2)^e-(1-y)^e\bigr)$,
   the sum over the dyadic levels telescopes to at most $12/((x-1)(x-2))$, whose mean is at most
   $48/((n-1)(n-2))$ ([](#fig-spanning-tree-xc-lower-bound-levels)).

   ```{figure} ./images/dyadic-levels.svg
   :name: fig-spanning-tree-xc-lower-bound-levels
   :alt: A plot over the level index i from 1 to 12 of the kernel e y (1-y)^(e-1) at y = 2^(-i), for e = 8, 64 and 512. Each curve is a bump of height about 0.37 centred at i = log2 e (at 3, 6 and 9) and close to zero elsewhere.
   :width: 90%

   The kernel $e\,y(1-y)^{e-1}$ at the dyadic densities $y=2^{-i}$, for three values of $e=|E_b(X)|$.
   For each $e$ the kernel is of constant order only for $y\approx1/e$, and its sum over all $i$ is at
   most $2$. A rectangle is therefore effective at essentially one scale, while the planted entries
   spread their mass evenly over $\Theta(\log n)$ scales.
   ```
5. *Exceptional hubs.* Otherwise $D_b(X)=\{a\}$ and the link of $b$ is dense. The pairs $\{v,w\}$
   with $D_v(X)=\{w\}$ form a graph on $X$. A row respects $m$ disjoint such implications with
   probability at most $e^{-7pm/4}$, so a maximum matching of this graph has $O(\log n/p)$ edges or
   captures are negligible; its endpoints cover all edges. Hence $a$ or $b$ lies in a set of
   $O(\log n/p)$ vertices, and by step 3 there is at most one exceptional $b$ for each $a$. This
   contributes $O(\log n/(p^2n^3))$ per level ([](#fig-spanning-tree-xc-lower-bound-cover)).

   ```{figure} ./images/implication-graph.svg
   :name: fig-spanning-tree-xc-lower-bound-cover
   :alt: Three small examples of directed graphs on vertices of X. An arrow from v to w means D_v(X) = {w}. Matching edges are drawn thick, and their endpoints, the set C(X), are circled; every arrow has an endpoint in C(X).
   :width: 85%

   The graph of the implications with a single implied label: an arrow $v\to w$ means
   $D_v(X)=\{w\}$. A maximum matching is drawn thick, and its endpoints are circled; every arrow has
   an endpoint among them. A row inside $X$ must be closed under all arrows. If the matching is large
   this is unlikely; otherwise its endpoints are few, and an exceptional pair of hubs must use one of
   them.
   ```

Multiplying by $\binom n2$ and summing gives at most
$24n/(n-2)+50\sqrt n\ln n/(n-2)+o(1)<25$ for $n\ge2^{20}$.
````

```{prf:proof} of [](#cor-spanning-tree-xc-lower-bound-rank)
:nonumber:

The supports of the rank-one terms of a nonnegative factorization of $M_n$, restricted to the
subtour rows, are positive rectangles that cover all planted entries. By
[](#thm-spanning-tree-xc-lower-bound-cap) each of them carries mass at most $25$, while the total
mass is $\binom n2(\lfloor\frac14\log_2n\rfloor-3)$; this is the weighted covering bound
[](#thm-extended-formulations-core-weighted-cover) in the language of factorizations.
```

```{prf:proof} of [](#thm-spanning-tree-xc-lower-bound-explicit) and [](#thm-spanning-tree-xc-lower-bound)
:nonumber:

Combine [](#cor-spanning-tree-xc-lower-bound-rank) with
[](#lem-spanning-tree-xc-lower-bound-bridge).
```

## Binomial moments

The proof of the cap in the accompanying manuscript averages over the sizes of random sets with the
following elementary estimates. The formal proof counts the outcomes of the experiments directly
and does not need them; they are formalized separately.

```{prf:lemma} Binomial moments
:label: lem-spanning-tree-xc-lower-bound-binomial

Let $Z$ be a binomial random variable with parameters $N$ and $\gamma$, where $0<\gamma\le1$, and
let $s\in\mathbb R$. Then $\mathbb E[s^Z]=(1-\gamma+\gamma s)^N$,
$$
\mathbb E\Bigl[\frac1{(Z+1)(Z+2)}\Bigr]\le\frac1{(N+1)(N+2)\,\gamma^2}
\qquad\text{and}\qquad
\mathbb E\Bigl[\frac1{(Z+1)(Z+2)(Z+3)}\Bigr]\le\frac1{(N+1)(N+2)(N+3)\,\gamma^3} .
$$
```

```{prf:proof} of [](#lem-spanning-tree-xc-lower-bound-binomial)
:nonumber:

The first identity is the binomial theorem. For the second,
$\binom Nk\frac1{(k+1)(k+2)}=\binom{N+2}{k+2}\frac1{(N+1)(N+2)}$, so the expectation equals
$\frac1{(N+1)(N+2)\gamma^2}\sum_{k=0}^N\binom{N+2}{k+2}\gamma^{k+2}(1-\gamma)^{N-k}$, and the sum
consists of terms of the binomial expansion of $(\gamma+(1-\gamma))^{N+2}=1$. The third bound is
analogous.
```

## The self-scaled bound

The self-scaled bound $\tau_+$ [](#def-extended-formulations-core-self-scaled) of
@fawzi2015self takes the values of the entries into account, unlike the rectangle covering
number. For the subtour slack matrix it has the same order.

```{prf:definition} Subtour slack matrix
:label: def-spanning-tree-xc-lower-bound-subtour-matrix

The *subtour slack matrix* $M_n^\circ$ is the subtour part of $M_n$: it has a row for every subtour
inequality, $2\le|S|\le n-1$, a column for every spanning tree $T$, and the entries
$M_n^\circ(S,T)=|S|-1-|E(T)\cap E(S)|$.
```

```{prf:theorem} The self-scaled bound, upper bound
:label: thm-spanning-tree-xc-lower-bound-self-scaled-upper

For every $n\ge2$,
$$
\tau_+(M_n^\circ)\ \le\ n(n-1)\,H_{n-2} ,
$$
where $H_k=\sum_{d=1}^k\frac1d$ is the $k$-th harmonic number.
```

```{prf:theorem} The self-scaled bound, lower bound
:label: thm-spanning-tree-xc-lower-bound-self-scaled-lower

For every $n\ge2^{20}$,
$$
\tau_+(M_n^\circ)\ \ge\ \frac1{25}\binom n2\Bigl(\Bigl\lfloor\tfrac14\log_2n\Bigr\rfloor-3\Bigr) .
$$
```

```{prf:corollary} The self-scaled bound is of order n² log n
:label: cor-spanning-tree-xc-lower-bound-self-scaled

There are absolute constants $0<c\le C$ such that
$c\,n^2\log n\le\tau_+(M_n^\circ)\le C\,n^2\log n$ for all sufficiently large $n$.
```

```{prf:proof} of [](#thm-spanning-tree-xc-lower-bound-self-scaled-upper) and [](#thm-spanning-tree-xc-lower-bound-self-scaled-lower)
:nonumber:

The lower bound is the weighted bound [](#thm-extended-formulations-core-self-scaled-weighted)
for the planted entries with the weights $\mu$: every positive rectangle captures mass less than
$25$ [](#thm-spanning-tree-xc-lower-bound-cap), and the total mass is
$\binom n2(\lfloor\frac14\log_2n\rfloor-3)$.

For the upper bound, root a tree $T$ at a vertex $o\in S$. Then $M_n(S,T)$ is the number of
$j\in S\setminus\{o\}$ whose neighbor $p_o(j)$ on the path to $o$ lies outside $S$. For $o\ne j$
and a nonempty mask $D$ that avoids $o$ and $j$, the rows $S\ni o,j$ with $S\cap D=\emptyset$ and
the trees with $p_o(j)\in D$ form a rectangle on which $M_n\ge1$; its indicator matrix is a
dominated rank-one term, with the weight $1/(|D|\binom{n-1}{|D|})$. If $p_o(j)\notin S$, the masks
that count it are $D=\{p_o(j)\}\cup D'$ with $D'\subseteq[n]\setminus(S\cup\{p_o(j)\})$, of total
weight
$$
\sum_{d=0}^{m}\binom md\frac1{(d+1)\binom{n-1}{d+1}}\ =\ \frac1{|S|},\qquad m=n-1-|S| ,
$$
so the sum over the roots $o\in S$ gives $M_n(S,T)$ exactly. The masks of one pair $(o,j)$ have
total weight $\sum_{d=1}^{n-2}\binom{n-2}d\big/\bigl(d\binom{n-1}d\bigr)\le H_{n-2}$. The weight
$1/(d\binom{n-1}d)=\int_0^1s^{d-1}(1-s)^{n-1-d}\,ds$ is that of a mask in which every vertex other
than $o$ and $j$ lies independently with probability $s$, averaged with the density $(1-s)/s$.
```

The weights $1/(d\binom{n-1}d)$ and the identity for their sums appear in the lower bound of
Aprile and Cslovjecsek on the size of class covers [@aprile2018some, Theorem 3.26]. Kaibel and
Averkov used class covers to cover the support of $M_n^\circ$ by $O(n^2\log n)$ rectangles
[@aprile2018some, Theorem 3.29]; the rectangles of the proof above are contained in theirs.

(sparse-graphs)=
## Consequences for sparse graphs

```{prf:definition} Spanning tree polytope of a graph
:label: def-spanning-tree-xc-lower-bound-graph-tree-polytope

For a finite connected graph $G$, let $P_{\rm ST}(G)$ be the convex hull of the incidence vectors
of its spanning trees. As for $P_n$, coordinates of unordered pairs that are not edges of $G$
are identically zero.
```

```{prf:lemma} Transfer through graph minors
:label: lem-spanning-tree-xc-lower-bound-minor-face

If $G$ and $H$ are finite connected graphs and $H$ is a minor of $G$, then $P_{\rm ST}(H)$ is
affinely isomorphic to a face of $P_{\rm ST}(G)$. In particular,
$\operatorname{xc}(P_{\rm ST}(H))\le\operatorname{xc}(P_{\rm ST}(G))$.
```

```{prf:proof} of [](#lem-spanning-tree-xc-lower-bound-minor-face)
:nonumber:

Take disjoint connected branch sets for $H$ in $G$. While some vertex is uncovered,
connectivity gives an edge from a covered vertex to an uncovered one. Adjoin the latter to the
branch set at the covered end. The branch sets now partition $V(G)$.

Fix a spanning tree inside each branch set and let $F$ be the union of their edges. Choose one
representative edge of $G$ per edge of $H$, forming a set $R$. Take the face defined by
$x_e=1$ for $e\in F$ and $x_e=0$ for $e\notin F\cup R$. These equations define a face because
$0\le x_e\le1$ throughout $P_{\rm ST}(G)$. Every spanning tree of $H$ lifts to a spanning tree
of $G$ by taking its representatives and $F$. Conversely, contracting $F$ in a spanning tree
of this face gives a spanning tree of $H$. Thus projection onto $R$ maps the face onto
$P_{\rm ST}(H)$; the inverse fills in the fixed coordinates. The fixing equations add no
inequalities to any extension, so the extension complexity cannot increase.
```

```{prf:corollary} Near-cubic bound in the clique-minor order
:label: cor-spanning-tree-xc-lower-bound-near-minor

If a finite connected graph $G$ contains a $K_t$ minor with $t>0$ and $\ln t\ge10^4$, then
$\operatorname{xc}(P_{\rm ST}(G))\ge R(t)$.
```

```{prf:corollary} Near-three-halves bound in the number of vertices
:label: cor-spanning-tree-xc-lower-bound-near-sqrt

For every $b>0$, if a connected graph $G$ on sufficiently many vertices $N$ contains a
$K_t$ minor with $t\ge b\sqrt N$, then
$$
 \operatorname{xc}(P_{\rm ST}(G))\ge
 \left\lfloor\frac{b^3 N\sqrt N}{10^{90}(\ln N)^7}\right\rfloor+1.
$$
```

```{prf:proof} of [](#cor-spanning-tree-xc-lower-bound-near-minor) and [](#cor-spanning-tree-xc-lower-bound-near-sqrt)
:nonumber:

Apply [](#lem-spanning-tree-xc-lower-bound-minor-face) and
[](#thm-spanning-tree-xc-lower-bound-near-cubic). For the second result take
$N\ge\lceil(\exp(10^4)/b)^2\rceil$. Use $t^3\ge b^3N\sqrt N$ and $\ln t\le\ln N$;
the disjoint nonempty branch sets give $t\le N$.
```

The original result also applies at a smaller threshold:

```{prf:corollary} Clique-minor lower bound
:label: cor-spanning-tree-xc-lower-bound-clique-minor

If a finite connected graph $G$ contains $K_t$ as a minor and $t\ge 2^{20}$, then
$\operatorname{xc}(P_{\rm ST}(G))\ge\beta(t)$.
```

```{prf:proof} of [](#cor-spanning-tree-xc-lower-bound-clique-minor)
:nonumber:

Apply [](#lem-spanning-tree-xc-lower-bound-minor-face) and
[](#thm-spanning-tree-xc-lower-bound-explicit) to $K_t$.
```

```{prf:corollary} Clique minors of order at least a constant times $\sqrt N$
:label: cor-spanning-tree-xc-lower-bound-minor-n-log-n

For each $b>0$, there are constants $c_b>0$ and $N_b$ such that if a connected graph $G$ on
$N\ge N_b$ vertices contains a $K_t$ minor with $t^2\ge bN$, then
$\operatorname{xc}(P_{\rm ST}(G))\ge\lceil c_bN\log N\rceil$.
```

```{prf:proof} of [](#cor-spanning-tree-xc-lower-bound-minor-n-log-n)
:nonumber:

For sufficiently large $N$, the hypothesis makes $t$ large enough for
[](#thm-spanning-tree-xc-lower-bound). Also $t^4\ge b^2N^2\ge N$ when $N\ge1/b^2$, so
$\log t\ge\tfrac14\log N$. Combine this with $t^2\ge bN$ and the transfer lemma.
```

### Two explicit families

```{prf:corollary} Once-subdivided cliques
:label: cor-spanning-tree-xc-lower-bound-subdivision

For the graph obtained by subdividing each edge of $K_k$ once, the spanning tree polytope has
extension complexity $\Omega(N\log N)$ in the number of vertices $N=k+\binom{k}{2}$.
```

```{prf:proof} of [](#cor-spanning-tree-xc-lower-bound-subdivision)
:nonumber:

Assign each subdivision vertex to one of the endpoints of its original edge. This gives a
spanning model of a $K_k$ minor. Since $N\le2k^2$, the square-root clique-minor bound applies.
```

The **crossbar** $X_k$ for $k\ge1$ has two layers of a $k\times k$ array. Keep only the row edges in the
first layer, the column edges in the second, and the rungs joining the two copies of each cell.
There are $N=2k^2$ vertices, and the maximum degree is at most three. The construction uses the
row-and-column minor model for the double grid from @wood2011clique (Section 3), without needing
the other grid edges.

```{prf:corollary} Crossbars
:label: cor-spanning-tree-xc-lower-bound-crossbar

The spanning tree polytopes of $X_k$ have extension complexity $\Omega(N\log N)$ in their
number of vertices $N=2k^2$.
```

```{prf:proof} of [](#cor-spanning-tree-xc-lower-bound-crossbar)
:nonumber:

For branch set $i$, take row $i$ of the first layer and column $i$ of the second, joined by
the diagonal rung. For $i\ne j$, the rung at $(i,j)$ joins branch sets $i$ and $j$. This gives
a $K_k$ minor. The square-root clique-minor bound applies with $b=1/2$.
```

```{prf:corollary} Three-log bound in the clique-minor order
:label: cor-spanning-tree-xc-lower-bound-three-log-minor

If a finite connected graph $G$ contains a $K_t$ minor with $t>0$ and $\ln\ln t\ge500000$,
then $\operatorname{xc}(P_{\rm ST}(G))\ge R_3(t)$.
```

```{prf:corollary} Square-root clique minors, three logarithms
:label: cor-spanning-tree-xc-lower-bound-three-log-sqrt

For every $b>0$, if a connected graph $G$ on sufficiently many vertices $N$ contains a $K_t$
minor with $t\ge b\sqrt N$, then
$$
 \operatorname{xc}(P_{\rm ST}(G))\ge
 \left\lfloor\frac{b^3 N\sqrt N}{10^{430}(\ln N)^3}\right\rfloor+1.
$$
```

```{prf:proof} of [](#cor-spanning-tree-xc-lower-bound-three-log-minor) and [](#cor-spanning-tree-xc-lower-bound-three-log-sqrt)
:nonumber:

As for the near-cubic bound, with [](#thm-spanning-tree-xc-lower-bound-three-log) in place of
[](#thm-spanning-tree-xc-lower-bound-near-cubic). For the second result take
$N\ge\lceil(\exp(\exp(500000))/b)^2\rceil$, so that $t\ge\exp(\exp(500000))$.
```

```{prf:corollary} Stronger bounds for both explicit families
:label: cor-spanning-tree-xc-lower-bound-near-families

For $k>0$ and $\ln k\ge10^4$, both the crossbar $X_k$ and the once-subdivided $K_k$ have
spanning tree polytopes of extension complexity at least $R(k)$.
```

The same branch sets give this by [](#cor-spanning-tree-xc-lower-bound-near-minor). Both
families therefore give $\Omega(N^{3/2}/(\ln N)^7)$ since $N\le2k^2$. The explicit
lower bound $\beta(k)$ also holds for $k\ge2^{20}$.

```{prf:corollary} Three logarithms for both explicit families
:label: cor-spanning-tree-xc-lower-bound-three-log-families

For $k>0$ with $\ln\ln k\ge500000$, both the crossbar $X_k$ and the once-subdivided $K_k$ have
spanning tree polytopes of extension complexity at least $R_3(k)$.
```

The same branch sets give this by [](#cor-spanning-tree-xc-lower-bound-three-log-minor), and
hence $\Omega(N^{3/2}/(\ln N)^3)$ for both families.

### Graph-class and probabilistic consequences

The following deductions use the checked transfer above. The separator and expansion
arguments and the cited random-graph and expander theorems are not formalized here.

**A single class answers four linear-size questions.** Every $m$-vertex subgraph of a crossbar
has a half-balanced separator of size at most $3\sqrt m$. For $m\ge1$, set
$L=\lceil\sqrt m\rceil$ and remove a row residue class modulo $L$ containing at most $m/L$
vertices. The remaining strips have at most $L-1$ rows and no edges between strips. If any
vertices remain, order them strip by strip and by column within each strip. Remove the column
slice of the median vertex in its strip, at cost at most $2(L-1)$. The vertices before and after
this slice each number at most $m/2$ and have no edges between them.

The class of all subgraphs of the $X_k$ also has bounded density and polynomial expansion. In a
radius-$r$ shallow minor model, each branch set lies above at most $(2r+1)^2$ cells, hence has at
most $6(2r+1)^2$ outgoing edges. This bounds the density of every $r$-shallow minor in the class.
Together with the subcubic degree bound and [](#cor-spanning-tree-xc-lower-bound-crossbar), this
answers negatively the four questions of @aprile2021smaller (Section 5) on linear extension
complexity under strongly sublinear separators, bounded expansion, bounded maximum degree, and
bounded density. It does **not** refute their Conjecture 14 for proper minor-closed classes: the
crossbars have clique minors of unbounded order.

**Random regular graphs.** For fixed $d\ge3$, a uniformly random simple labelled $d$-regular graph
on $N$ vertices is connected with high probability [@wormald1981asymptotic] and has a clique minor
of order $\Omega(\sqrt N)$ with high probability [@fountoulakis2009minors, Theorem 1], as
$N\to\infty$ through $dN$ even. Its spanning tree polytope therefore has extension complexity
$\Omega(N^{3/2}/(\ln N)^7)$ with high probability by
[](#cor-spanning-tree-xc-lower-bound-near-sqrt). The case $d=3$ answers the specific random-cubic question
of @aprile2021smaller (Section 5); [](#cor-spanning-tree-xc-lower-bound-subdivision) answers their
other test case.

**Expansion-sensitive bound.** Write $h_s(G)=\min_{1\le |S|\le s}|\partial_G S|/|S|$, where
$\partial_G S$ is the edge boundary, and $h(G)=h_{N/2}(G)$. For $0<\varepsilon<1/2$ and $N,d$
sufficiently large in terms of $\varepsilon$, suppose $G$ has maximum degree at most $d$ and
both $h(G)\ge\varepsilon d$ and $h_{\varepsilon N}(G)\ge(1/2+\varepsilon)d$.
@krivelevich2021complete (Theorem 1.1) gives a clique minor of order
$\Omega_\varepsilon(\sqrt{Nd/\log d})$, so the transfer gives
$\operatorname{xc}(P_{\rm ST}(G))=\Omega_\varepsilon((Nd/\log d)^{3/2}/(\ln N)^7)$.
With only the global expansion hypothesis and $d\ge3$, their Theorem 1.2 and the same transfer
give $\Omega_\varepsilon(N^{3/2}/(\ln N)^7)$ for sufficiently large $N$.

(sharp-layers)=
## Sharper bounds and a single row size

The dyadic argument above mixes many row sizes. Is the logarithm a cost of covering them
simultaneously? For fractional covers, yes. For integral covers and nonnegative rank, **one
size already suffices**. The [companion proof](sharp.md) explains the common tree construction
and the two different counting arguments. In this section $L=\ln n$ and all logarithms are natural.

```{prf:definition} Trees of radius at most two
:label: def-spanning-tree-xc-lower-bound-radius-two

A tree has radius at most two if some vertex is at distance at most two from every vertex.
```

Write $A_n=M_n^\circ$ for the subtour matrix and $A_{n,s}$ for its restriction to rows
$|S|=s$. A superscript $\le 2$ restricts either matrix to trees of radius at most two.
Write $\operatorname{rc}(A)$ for the integral rectangle covering number
[](#def-extended-formulations-core-rectangle-cover-number) of the support. A *fractional cover*
assigns nonnegative weights to finitely many positive rectangles so that each positive entry
receives total weight at least one. Its cost is the sum of the weights.

### Fractional covers of the whole matrix

```{prf:definition} Global bound
:label: def-spanning-tree-xc-lower-bound-sharp

Put $B(n)=\binom n2(L-60\ln L-105)$.
```

```{prf:theorem} The leading term of the fractional covering number
:label: thm-spanning-tree-xc-lower-bound-sharp-fractional

For all sufficiently large $n$, every fractional cover of $A_n^{\le 2}$ costs at least $B(n)$,
and $A_n$ has a fractional cover of cost at most $\binom n2 H_{n-2}$.
```

```{prf:proof} of [](#thm-spanning-tree-xc-lower-bound-sharp-fractional)
:nonumber:

For the lower bound we sample the cover to get a multicover, then add auxiliary stars to
our double brooms. For each spine, the zeros in its column restrict the rectangles that can
cover a planted row. Summing over planting probabilities charges a candidate vertex the
reciprocal of the number of possible middle vertices. The [counting argument](sharp.md)
proves the resulting lower bound.

For the upper bound take an unordered pair $u,v$ and a nonempty mask $D$ outside that pair.
Use rows containing both endpoints and avoiding $D$, and trees whose $u$–$v$ path hits $D$.
This is a positive rectangle. Give it weight $1/(d\binom{n-2}d)$ for $d=|D|$.
If $T[S]$ is disconnected, at least $|S|-1$ pairs are in different components. For each,
fix one vertex of its path outside $S$. The total weight of masks avoiding $S$ and containing
that vertex is
$$
\sum_{d=1}^{n-|S|}\frac{\binom{n-|S|-1}{d-1}}{d\binom{n-2}d}=\frac1{|S|-1}
$$
by the same binomial identity as in [](#thm-spanning-tree-xc-lower-bound-self-scaled-upper).
This covers the entry. Each pair costs $H_{n-2}$; Lean uses both orientations with half weight.
```

Restriction preserves a cover, so both fractional covering numbers are
$(1+o(1))\binom n2\ln n$. This sharpens the leading lower coefficient in
[](#def-spanning-tree-xc-lower-bound-explicit-bound) by a factor $100\ln 2$, without changing the order.

```{prf:corollary} Self-scaled lower bound
:label: cor-spanning-tree-xc-lower-bound-sharp-self-scaled

For all sufficiently large $n$, $\tau_+(A_n)\ge B(n)$.
```

```{prf:corollary} Nonnegative rank and unrestricted extension complexity
:label: cor-spanning-tree-xc-lower-bound-sharp-rank-xc

For all sufficiently large $n$, each of $\operatorname{rank}_+(A_n)$,
$\operatorname{rank}_+(M_n)$ and $\operatorname{xc}(P_n)$ is at least $\lceil B(n)\rceil$.
```

```{prf:proof} of [](#cor-spanning-tree-xc-lower-bound-sharp-self-scaled) and [](#cor-spanning-tree-xc-lower-bound-sharp-rank-xc)
:nonumber:

In a dominated decomposition $A_n=\sum_i w_i R_i$, each $R_i$ is nonnegative, rank at most
one and bounded entrywise by $A_n$. At a positive entry the weights of the atoms meeting it
must sum to at least one. Their supports therefore give a fractional cover of the same cost,
which we restrict to the shallow columns. Take the infimum and use
[](#thm-extended-formulations-core-self-scaled-le-nonneg-rank), row restriction, and
[](#lem-spanning-tree-xc-lower-bound-bridge).
```

### Integral covers on one layer

```{prf:definition} Single-layer bound
:label: def-spanning-tree-xc-lower-bound-layer

Write $s=k+2$ and put $D(n,k)=\binom n2(\ln k-34\ln L-105)$.
```

```{prf:theorem} One row size, even on shallow trees
:label: thm-spanning-tree-xc-lower-bound-single-layer

For all sufficiently large $n$ and **every** integer $k$ with $L^{40}\le k\le n/L^{20}$,
$$
\left\lceil D(n,k)\right\rceil\le \operatorname{rc}(A_{n,k+2}^{\le 2})
\le \operatorname{rank}_+(A_{n,k+2}^{\le 2}).
$$
```

```{prf:proof} of [](#thm-spanning-tree-xc-lower-bound-single-layer)
:nonumber:

Fix the tree before choosing the $k$ extra vertices. If the candidate list is too short and
the error probabilities are small, delete the listed vertices and use Harris' inequality
[@harris1960lower] to find an uncovered $k$-set. Summing the resulting inequalities over
deletion thresholds, rather than over row sizes, gives the logarithm. See the
[single-layer argument](sharp.md#fixed-size-deletion). The rank inequality is
[](#thm-extended-formulations-core-rectangle-cover-bound).
```

```{prf:corollary} Polynomial row sizes
:label: cor-spanning-tree-xc-lower-bound-polynomial-layer

For every fixed $0<\alpha<1$ and all sufficiently large $n$,
$$
\operatorname{rank}_+(A_{n,\lfloor n^\alpha\rfloor}^{\le 2})
\ge \left\lceil\binom n2(\alpha L-34\ln L-107)\right\rceil .
$$
```

```{prf:corollary} The full leading lower bound from one layer
:label: cor-spanning-tree-xc-lower-bound-large-layer

For $s=2+\lfloor n/L^{20}\rfloor$ and all sufficiently large $n$,
$$
\begin{aligned}
\left\lceil\binom n2(L-54\ln L-106)\right\rceil
 &\le \operatorname{rc}(A_{n,s}^{\le 2})\le \operatorname{rank}_+(A_{n,s}^{\le 2})\\
 &\le \operatorname{rank}_+(A_n)\le \operatorname{rank}_+(M_n)\le \operatorname{xc}(P_n).
\end{aligned}
$$
```

```{prf:proof} of [](#cor-spanning-tree-xc-lower-bound-polynomial-layer) and [](#cor-spanning-tree-xc-lower-bound-large-layer)
:nonumber:

In the first case $k=\lfloor n^\alpha\rfloor-2$ is eventually in the stated interval and
$\ln k\ge\alpha L-2$. In the second, $k=\lfloor n/L^{20}\rfloor$ gives
$\ln k\ge L-20\ln L-1$. Apply [](#thm-spanning-tree-xc-lower-bound-single-layer), restrict
factorizations to submatrices, and use [](#lem-spanning-tree-xc-lower-bound-bridge).
```

```{prf:proposition} A quadratic self-scaled bound on every layer
:label: prop-spanning-tree-xc-lower-bound-layer-self-scaled

For all $2\le s<n$, even with all tree columns, $\tau_+(A_{n,s})\le \mathrm e\,n(n-1)$.
```

```{prf:proof} of [](#prop-spanning-tree-xc-lower-bound-layer-self-scaled)
:nonumber:

Use the rooted rectangles from [](#thm-spanning-tree-xc-lower-bound-self-scaled-upper).
For each ordered pair of distinct endpoints, draw a mask by including each vertex independently
with probability $q=1/s$. Discard masks meeting the endpoints and divide the remaining weights by
$sq(1-q)^s$. Each escaping parent is counted with weight $1/s$ per root, so the sum is exactly
the slack. The cost per pair is $(1-q)^2/(sq(1-q)^s)=(1+1/(s-1))^{s-2}\le\mathrm e$.
```

Thus fractional covers and the self-scaled bound both have quadratic upper bounds on layers
whose nonnegative rank is superquadratic. A uniform $O(n^2)$ nonnegative factorization per
layer is impossible. The nonnegative rank at a fixed small size such as $s=3$ remains open.

## Remarks

The support of $M_n$ can be covered by $O(n^2\log n)$ positive rectangles
[@khoshkhah2018combinatorial], so the rectangle covering number, and the fractional one, are of
order $n^2\log n$. Thus neither covering number can yield the near-cubic bound. Aprile noted that this leaves room for an $\Omega(n^2\log n)$ lower bound by
rectangle covering [@aprile2018some, Section 3.6]. By [](#cor-spanning-tree-xc-lower-bound-self-scaled) the same holds for the self-scaled
bound, which also sees the values of the entries. In the **original** double-broom experiment,
the levels cannot go below density $n^{-1/2}$ while retaining a constant cap: for $m$ disjoint pairs of vertices, the rows
that contain exactly one pair and no other vertex of the pairs form a positive rectangle that
captures mass of order $1/(np^2)$ at density $p\approx1/m$.

## Formalization

The numerical result is stated in `NearCubic/Statement.lean`. `NearCubic/Results.lean` proves
the uniform layer, deletion, extension, ordinary matrix and power bounds. `NearCubic/Minors.lean`
transfers them to graphs. The [proof guide](near-cubic.md) maps the construction and the
numerical inequality to their Lean modules. The three-log refinement is stated in
`NearCubic/ThreeLogStatement.lean` and proved in `NearCubic/ThreeLogResults.lean`, from the
modules in `NearCubic/Three/`. These build on the shared lemmas in `NearCubic/Branching/` and
on an intermediate development with five logarithms in `NearCubic/Five/`; the
[second guide](three-log.md) describes them.

The original statements are in `Statement.lean`, stated with the extension complexity and the spanning tree
polytope of the core entry and the full slack matrix of the entry on the nonnegative rank of the
spanning-tree slack matrix. `Bridge.lean` proves [](#lem-spanning-tree-xc-lower-bound-bridge). The
directory `Cap/` contains the proof of the uniform cap, ported to this archive from a stand-alone
formalization: the product witness and its total mass (`Witness.lean`, `Levels.lean`), the
decoupling (`Bias.lean`, `Plant.lean`), the bound for regular hubs (`RegularTotal.lean`), the link
lemma (`CrossBiased.lean`, `DenseLink.lean`), the exceptional hubs (`ExceptionalCover.lean`,
`Charges.lean`) and the assembly (`FullLower.lean`). The directory `Proof/` contains four files
shared with the first, longer formalization of the bound: the weighted rank bound, the planted
tree, and the matching lemma.

For sparse graphs, `MinorStatement.lean` defines branch-set models and the graph-specific
spanning tree polytope. `MinorModel.lean` grows a model to cover the graph, `MinorTrees.lean`
checks the spanning tree correspondence, and `Minor.lean` proves the face isomorphism and
extension-complexity monotonicity. `Crossbar.lean` and `Subdivision.lean` verify the explicit
models, vertex counts, and the crossbar's maximum degree. `SparseGraphs.lean` proves the
explicit and asymptotic lower bounds.

The follow-up uses `Sharp/Matrices.lean` and `Sharp/Fractional.lean` for the restrictions and
fractional covers. `Sharp/SharpStatement.lean` gives the statements; `Sharp/Refinements.lean`
proves them from the two counting arguments and the mask constructions. The
[companion page](sharp.md) maps the steps to the intermediate modules. In particular, the
fractional lower bound quantifies over all finite covers as follows:

```{literalinclude} ../../lean/Lemmata/SpanningTreeXcLowerBound/Sharp/Fractional.lean
:language: lean
:start-after: namespace Lemmata.SpanningTreeXcLowerBound
:end-before: end Lemmata.SpanningTreeXcLowerBound
```

```{literalinclude} ../../lean/Lemmata/SpanningTreeXcLowerBound/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{literalinclude} ../../lean/Lemmata/SpanningTreeXcLowerBound/Minor.lean
:language: lean
:start-after: -- DOCS_BEGIN_MINOR
:end-before: -- DOCS_END_MINOR
```

```{include} ../_generated/verification/spanning-tree-xc-lower-bound.md
```

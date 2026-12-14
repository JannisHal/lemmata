---
title: Tighter bounds for maximum-ratio augmentation
numbering:
  headings: false
---

```{include} ../_generated/provenance/tighter-mra-bounds.md
```

:::{note}
This entry accompanies Antoine Deza and Sebastian Pokutta's preprint [@deza2026maximum].
The arXiv record is titled *Maximum-Ratio Augmentation on 0/1-polytopes*, while the PDF is
headed *Tighter Bounds for Maximum-Ratio Augmentation*. Result numbers below refer to that
v1 PDF.
:::

Maximum-ratio augmentation selects an improving point in $S\subseteq\{0,1\}^n$ to
maximize the objective gain divided by Hamming distance from the current point.
A complete run stops when there is no positive gain; a prefix need not end at an optimum.

## Exact augmentation

```{prf:proposition} Unique product prefixes
:label: prop-tighter-mra-bounds-product
:enumerator: 2.1

Suppose two prescribed prefixes of $T$ and $U$ moves have a unique maximizer at every
step. A positive rescaling of the second factor's objective allows their prescribed
moves to interleave into a uniquely maximizing product prefix of length $T+U$,
before taking any further step in either factor. The prefix endpoints need not be optimal.
```

The ordinary part of Proposition 2.1 needs no rescaling: `product_prefix` gives an
ordinary prefix of the same length at the concatenated cost, and `product_walk` merges
complete runs. Exact ratio ties are allowed in those two results.

```{prf:proposition} Large-dimensional examples
:label: prop-tighter-mra-bounds-large
:enumerator: 3.3

For $n\ge2^{14}$ an arithmetic instance admits a run of at least $n^{3/2}/10$ moves.
Every complete run on that same set, with the same objective and starting point,
makes at least $n^{3/2}/20$ moves.
```

```{prf:proposition} The full arithmetic family under ties
:label: prop-tighter-mra-bounds-half
:enumerator: 3.5

For $m\ge12$, on the printed set $S_m=\{x^0,\ldots,x^{T_m}\}$ with the printed objective
$c_m$, every complete run from $x^0$ makes at least $T_m/2$ moves, where $T_m=90m^3-3m$.
```

```{prf:proposition} Strict all-ties lower bound
:label: prop-tighter-mra-bounds-ties
:enumerator: 3.6

For every $n\ge1$, a binary instance has a starting point from which every complete MRA
run takes more than $n^{3/2}/128$ moves. The formal instance has a nonzero integer cost
and a complete unique-move witness.
```

### Why can't the algorithm jump ahead?

A point in the arithmetic family has a **code block** and a **binary counter**.
The code bits carry zero objective weight; changing them makes a move longer in
Hamming distance. Within each stage, successive points splice more of the next
code into the block. The counter gives each listed step the same gain $G$ within
that stage, but the counter's weights are divided by four at the next stage.
The code keeps distant stages far apart while the counter limits the gain from
jumping to them.

At the start for $m=12$, the one-, two-, and three-step jumps gain $G,2G,3G$
and change $27,54,83$ bits, respectively. The first two tie for best ratio;
the third loses. Try **Take +2 (tie)**, or compare **Finish with +1** and
**Finish using ties** after resetting the stage. Near the end of a stage, compare
the next point to the first point past the endpoint. The explorer computes exact
ratios for selected competitors from the article's actual binary points; the
rail shows their order, not a geometric projection. The proof covers *all* competitors.

```{anywidget} ./widgets/arithmetic.mjs
{"m": 12}
```

No maximizing move can skip a stage endpoint, and within a stage it advances by
at most two indices. There are $30m^2-1$ stages, each with $3m$ listed steps, so even
choosing the longest maximizing jump every time takes $(30m^2-1)\lceil 3m/2\rceil$
moves. Since the dimension is $90m^2+\lfloor\log_2 m\rfloor+1$, this is why the
lower bound grows as the dimension to the power $3/2$.

```{prf:theorem} Dimension-only upper bound
:label: thm-tighter-mra-bounds-upper
:enumerator: 4.3

For $n\ge2$, every exact MRA run takes at most $(3/2)n^2\ln n$ moves. Lean proves this for
real objectives and every tie choice, even for prefixes.
```

```{prf:proposition} Coefficient budget
:label: prop-tighter-mra-bounds-budget
:enumerator: 4.4

For $n\ge1$ and integers $0\le\kappa\le n$, a binary instance with nonzero integral cost
$\lVert c\rVert_\infty\le2^\kappa$ admits a complete run of strictly more than
$n\sqrt{\kappa}/86$ moves.
```

```{prf:proposition} Grid bounds
:label: prop-tighter-mra-bounds-grid
:enumerator: 4.5

Let $A_k(n)$ and $A_k(n,\kappa)$ be the extremal counts on subsets of $\{0,\ldots,k\}^n$,
the latter with the nonzero integer cost budget above.
For integers $n\ge2$, $k\ge1$, and $0\le\kappa\le n$,

$$
\frac{n^{3/2}}{86}<A_k(n)\le\frac32(kn)^2\ln(kn),\qquad
\frac{n\sqrt{\kappa}}{86}<A_k(n,\kappa)\le\lceil kn\kappa\ln 2\rceil+kn.
$$
```

## Weak threshold oracles

```{prf:proposition} Replay by a weak oracle
:label: prop-tighter-mra-bounds-replay
:enumerator: 5.1

At each scale $\mu>0$, a weak oracle may return any point whose ratio is strictly
larger than $\mu$, and must report failure if none exists. The scale is retained after
acceptance and halved on failure. From any positive initial scale, some weak choices
can replay any prescribed exact prefix. This is not a guarantee about all weak choices.
```

```{prf:proposition} Weak-oracle upper bound
:label: prop-tighter-mra-bounds-weak-upper
:enumerator: 5.2

Let $n\ge2$ and $0<\mu_0$ with $\lVert c\rVert_\infty\le2\mu_0$. With
$C=2^{n-1}n^{(3n-2)/2}$, every such weak prefix has at most
$\lceil2n\ln C\rceil+n\le5n^2\ln n$ accepted moves. Failures and halvings are not counted.
```

:::{admonition} Stronger than the paper
:class: tip

- The witness for [Proposition 3.6](#prop-tighter-mra-bounds-ties) has a unique
  maximizer at every move from the designated start.
- The [coefficient-budget bound](#prop-tighter-mra-bounds-budget) is strict and includes
  $\kappa=0$.
- [Weak-oracle replay](#prop-tighter-mra-bounds-replay) works from any positive initial
  scale. The [upper bound](#prop-tighter-mra-bounds-weak-upper) allows any positive
  $\mu_0\ge\lVert c\rVert_\infty/2$, not just the equality used in the paper.
:::

**Differences from the paper.** The proof of [Theorem 4.3](#thm-tighter-mra-bounds-upper)
does not use the computed small-dimensional maxima. It bounds runs by the size of the
cube for $n=2,3$ and uses coefficient compression for $n\ge4$.

## Coverage

In addition to the results above, the library checks the literal arithmetic construction
of Theorem 3.1, the $3n/2$ witness of Proposition 2.2, the $1/86$ bound of Proposition 3.4
in all positive dimensions, and the coefficient compression of Proposition 4.2. The
ArgMax checks cover the obstruction at the first move of the arithmetic example and the
one-move-per-scale bound of Remark 5.3. The weak-oracle bounds count accepted moves,
not failed queries or halvings.

The small-dimensional maximality claims in Table 1 are not formalized. The transfer to
True Steepest-Edge assumes edge attainment and the identification of nondegenerate pivots
with maximum-ratio edge moves; simplex bases are not formalized.

```{literalinclude} ../../lean/Lemmata/MaximumRatioAugmentation/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/tighter-mra-bounds.md
```

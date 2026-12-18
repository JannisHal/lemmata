---
title: Exponential lower bounds for linear and semidefinite formulations and their approximations via bounded independence
---

```{include} ../_generated/provenance/bounded-independence-lower-bounds.md
```

:::{note}
This entry presents the results of two papers by Nico Pelleriti and Sebastian Pokutta:
the main paper, *Exponential lower bounds for linear and semidefinite formulations and their
approximations via bounded independence* [@pelleriti2026exponential], and the companion (PCP)
paper, *Formulation-preserving PCPs and lower bounds for approximate linear programs*
[@pelleriti2026formulation]. The entry states the results and explains the ideas behind them.
The proofs are in the Lean formalization and, in prose, in the papers. Theorem numbers without a
qualifier refer to the main paper; those of the companion paper are marked as such. Both papers are
being submitted to arXiv; their arXiv identifiers will be added here once they are available.
:::

How large must a single linear or semidefinite program be if it is to approximate **every**
instance of an optimization problem well? For exact optimization, Yannakakis's factorization
theorem [@yannakakis1991expressing] reduces this question to the nonnegative rank of a slack
matrix, and exponential lower bounds are known for the correlation, cut, TSP and perfect
matching polytopes [@fiorini2015exponential; @rothvoss2013matching]. For *approximate*
formulations the slack matrices typically have no zero entries at all, and the known
exponential bounds come from degree lower bounds for hierarchies, embedded into many instances
[@chan2016approximate; @lee2015lower; @kothari2021approximating; @kothari2026exponential].

This entry gives a direct technique. It bounds the **nonnegative rank and the positive
semidefinite rank simultaneously**, it works with **one fixed instance structure** (one fixed
graph, one fixed system of equations), and it reaches problems that are **not constraint
satisfaction problems**, such as TSP and matroid optimization. It rests on a local-versus-global
phenomenon: the instances and the selected solutions are encoded by strings that look uniformly
random on every small set of coordinates, and yet the slack of each selected solution is
negative at its own string, a global feature that no small factorization can reproduce from
local information.

## Results at a glance

### The technique

| Result | What it says | Main paper |
|---|---|---|
| [Rank lower bound](#thm-bounded-independence-lower-bounds) | The core of the technique. If the row strings and the column strings are $2d$-wise uniform and every column is a polynomial of degree at most $d$ whose noisy value at the column's own string is at most $-\delta$, then both ranks are exponential: $\delta e^{c_1 d(1-\rho)^{3/2}}\le c_2\min\{\operatorname{rank}_+M,(\operatorname{rank}_{\rm psd}M)^2\}$. | Main Thm 1, Thm 3.1 |
| [Approximation theorem](#thm-bounded-independence-lower-bounds-approximation) | The key that makes the rank lower bound work. After noise, a positive semidefinite matrix-valued function on the cube is close to a positive semidefinite polynomial of degree $d$, with error exponentially small in $d$. Applied to the factors of a small factorization, it shows that they cannot make the separating matrix very negative. | Thm 3.4 |
| [Shifted Hamming matrices](#cor-bounded-independence-lower-bounds-hamming) | One of the first outcomes of the technique: $\operatorname{ham}(u_x,v_y)/m-\eta$ has both ranks $\exp(\Omega(d\eta^{3/2}))$ for $2d$-wise uniform strings. | Cor 3.6 |
| [Selected solutions](#thm-bounded-independence-lower-bounds-selected) | It suffices that the slack of one selected solution per column string is a sum of $k$-juntas; all other solutions are unrestricted. | Thm 4.2 |
| [Products of cones](#cor-bounded-independence-lower-bounds-blocks) | As a corollary, the bounds also hold for formulations over products of cones: block-diagonal semidefinite formulations with blocks of orders $r_i$ obey them with $1+\sum_i r_i^2$ in place of the size, and second-order cone formulations with $1+q+4D$. | Cor 4.4 |

### Sources of bounded independence and the base instance

| Result | What it says | Main paper |
|---|---|---|
| [Linear maps](#lem-bounded-independence-lower-bounds-linear) | If no $t$ rows of $A$ sum to zero, then $b+Ay$ is $t$-wise uniform. | Lemma 5.1 |
| [Sparse matrices](#lem-bounded-independence-lower-bounds-regular) | Random and explicit sparse matrices are independent through a constant fraction of their size. | Lemmas 5.2, 5.3 |
| [Reed–Solomon strings](#lem-bounded-independence-lower-bounds-rs) | Serialized evaluations of random polynomials of degree $<k$ are $k$-wise uniform. | Lemma 5.4 |
| [Base instance](#thm-bounded-independence-lower-bounds-base) | Max-E3-LIN-2 with one fixed sparse system matrix: certifying a constant fraction of violated equations needs size $\exp(\Omega(m))$. | Main Thm 2, Thm 6.1, Cor 6.2 |

### Applications

All bounds below hold for linear and for semidefinite formulations. Here $n$ is the number of
variables and $N$ the number of vertices, cities or elements.

| Problem | Factor | Lower bound | Strongest earlier lower bound |
|---|---|---|---|
| [Max-E3-LIN-2](#thm-bounded-independence-lower-bounds-csp), one fixed system matrix | every factor $<2$ | $\exp(\Omega(n))$ | SDP $\exp(\Omega(n/\log^2 n))$, scopes vary [@kothari2026exponential] |
| [Max-3-SAT](#thm-bounded-independence-lower-bounds-csp), fixed scopes | every factor $<8/7$ | $\exp(\Omega(n))$ | as for Max-E3-LIN-2 |
| [Stable set](#thm-bounded-independence-lower-bounds-stable), one bounded-degree graph, zero-one weights | every fixed factor | $\exp(\Omega(N))$, explicit graphs | LP $N^{\Omega(\log N/\log\log N)}$ [@bazzi2019small] |
| [Stable-set and knapsack polytopes](#thm-bounded-independence-lower-bounds-stable) | exact | $\exp(\Omega(N))$, explicit; the Sparse Graph Conjecture [@braun2016average] | LP $2^{\Omega(N/\log N)}$ [@goos2018extension] |
| [Vertex cover](#thm-bounded-independence-lower-bounds-csp), one bounded-degree graph | every factor $<7/6$ | $\exp(\Omega(N))$ | LP $N^{\Omega(\log N/\log\log N)}$ [@bazzi2019small] |
| [Symmetric $(1,2)$-TSP](#thm-bounded-independence-lower-bounds-tsp) | $1.0088$ | $\exp(\Omega(N))$ | none above factor one |
| [Graphic TSP](#thm-bounded-independence-lower-bounds-tsp), subcubic and cubic | $1.00588$ and $1.00353$ | $\exp(\Omega(N))$ | none above factor one |
| [Matroids](#thm-bounded-independence-lower-bounds-matroids) with a polynomial-time oracle | maximization $<2$; minimization, every factor; exact | $\exp(\Omega(N/((\log N)^{5/2}(\log\log N)^3)))$, explicit | existence by counting [@rothvoss2013some] |

For TSP these are, to our knowledge, the first lower bounds for approximate formulations. On
the side of upper bounds, the subtour elimination relaxation has polynomial size and integrality
gap at most $3/2-10^{-7}$ for metric TSP [@gupta2026recursive] and at most $89/64$ on graphic
instances [@gupta2026approximating].

### Gap amplification

| Result | What it says | Companion paper |
|---|---|---|
| [Proofs of proximity](#thm-bounded-independence-lower-bounds-pcpp) | Every language with a polynomial-size existential circuit has a proof of proximity whose tests read one input bit and six proof bits. | Thm 2.1 |
| [Exact pullback](#lem-bounded-independence-lower-bounds-pullback) | A slack identity with a nonnegative remainder of rank $r$ turns a formulation of the target into one of the source with $r$ more inequalities. | Lemma 3.1 |
| [Gap amplification](#thm-bounded-independence-lower-bounds-amplification) | A shrinking gap $\delta$ to a common language becomes a constant gap on unweighted equations, with an exact slack identity and a polynomial remainder. | Thm 4.1 |
| [Shrinking gaps](#cor-bounded-independence-lower-bounds-shrinking) | Fixed hosts of unweighted quadratic checks with a constant gap need linear and semidefinite formulations of size $\exp(\Omega(m^{41/44}))$. | Cor 5.2 |
| [Metric TSP via amplification](#thm-bounded-independence-lower-bounds-amplified-tsp) | A constant factor $\alpha_0>1$ needs size $\exp(N^{\Omega(1)})$. This is weaker than the [direct result](#thm-bounded-independence-lower-bounds-tsp), factor $1.0088$ with size $\exp(\Omega(N))$, but it is a nice application of gap amplification. | Thm 9.1 |
| [Further targets](#thm-bounded-independence-lower-bounds-targets) | Independent set, clique, vertex cover, set cover, hitting set and Max-3-SAT at constant factors. These bounds are weaker than the direct ones, since gap amplification weakens the size lower bounds, but they are cleaner: they follow directly from gap amplification, as an alternative approach. | Thm 10.1 |
| [Characterization](#thm-bounded-independence-lower-bounds-characterization) | Exactly the matrices with an affine feature representation admit a strong local gap reduction. | Thm 6.2 |
| [Precision profiles](#prop-bounded-independence-lower-bounds-precision) | Every strong local gap reduction gives one-sided approximations of the slack with nonnegative rank $n^{O(1+\log(1/\varepsilon))}$, polynomial in $1/\varepsilon$ on fixed lists. | Props 7.1, 7.2 |
| [Limits of approximation](#thm-bounded-independence-lower-bounds-profile) | The converse fails: matrices with small approximate nonnegative rank, at fixed relative accuracy or along a whole precision profile, can still admit no strong local gap reduction, by an information obstruction. | Lemma 7.3, Thms 7.4, 7.5 |
| [Block mixtures](#thm-bounded-independence-lower-bounds-mixtures) | Mixtures of clipped normalized distances on several blocks of a verifiable language reduce to constant-gap unweighted quadratic costs. | Thm 8.1 |

## Key ideas

**Selecting a submatrix.** A formulation of size $q$ gives a factorization of size $q+1$ of
every matrix obtained from its slack matrix by selecting sound instances and solutions, scaling
rows by nonnegative factors and adding nonnegative constants to rows. We therefore choose a
submatrix: one sound instance per row string and one *selected solution* per column string. In
the polyhedral language of @braun2015approximation, this is the passage to a smaller pair of an
inner and an outer set.

**Local versus global.** The running example is the shifted Hamming matrix
$M_{xy}=\operatorname{ham}(u_x,v_y)/m-\eta$. Without the shift its nonnegative rank is at most
$2m$. Column $y$ is the restriction to the row strings of the degree-one polynomial
$z\mapsto\operatorname{ham}(z,v_y)/m-\eta$, which is negative at $z=v_y$, a point that the rows
do not see. If the row strings and the column strings look random on every set of $2d$
coordinates, no small factorization can reproduce this.

**A separating matrix.** We pair $M$ with the noise kernel truncated at degree $d$,
$\mathcal K(x,y)=\sum_{|S|\le d}\rho^{2|S|}\chi_S(\phi(x))\chi_S(\psi(y))$. Bounded
independence turns the average of $\mathcal K M$ into the average noisy value of the columns at
their own strings, which is negative; for every matrix of small rank the same average is only
slightly negative. For nonnegative rank this is the hyperplane separation bound of
@rothvoss2013matching, proved here without rectangles, and the same proof bounds the positive
semidefinite rank.

**Positivity after noise.** The proof needs that a factor, smoothed by noise, stays close to a
positive semidefinite polynomial of low degree. Truncation destroys positivity; the
approximation theorem restores it at the price of an error that is still exponentially small in
$d$, building on @kothari2026exponential.

**Gap amplification.** The companion paper turns a gap that shrinks with the instance size into
a constant gap, while preserving exact slack identities, so that lower bounds transfer to
formulations. Proofs of proximity [@bensasson2006robust; @dinur2007pcp] make a common language
enforceable by local tests, which keeps the input bits available for a separate price
comparison.

## Reading guide

- [The technique](method.md): formulations, the rank lower bound, the approximation theorem,
  selected solutions and products of cones.
- [Sources and the base instance](base-instance.md): bounded independence from sparse linear
  maps and from polynomial interpolation, and Max-E3-LIN-2 with a fixed system matrix.
- [Applications](applications.md): constraint satisfaction, stable set, TSP and matroids.
- [Gap amplification](amplification.md): proofs of proximity, the amplifier and its
  applications, the characterization of gap reductions and its limits, and block mixtures.

The formal proofs for expander families and the zig-zag product reuse 44 modules adapted from
the OpenAI mathematics repository through a Lean port of the hardness of Max-3-SAT. The
[attribution notice](NOTICE.txt) records the source revisions, and these modules retain their
[Apache license](LICENSE-APACHE.txt).

```{include} ../_generated/verification/bounded-independence-lower-bounds.md
```

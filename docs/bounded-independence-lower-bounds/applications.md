---
title: Applications
---

Every application follows the [pattern of selected solutions](#thm-bounded-independence-lower-bounds-selected).
We encode instances by row strings and selected solutions by column strings taken from one of
the [sources](base-instance.md). We show that every solution has a large objective value on the
instances given by the row strings, so that these instances are sound for the guarantees we
test. And we choose, for every column string, one solution with a small objective value on its
own instance whose slack on all instances is a sum of $k$-juntas of the instance's string.

| Application | Row and column strings | Normalized slack $F_y(z)$ of the selected solution | Juntas |
|---|---|---|---|
| Constraint satisfaction | $\mathbf 1_D+Ax$ and $Ay$ | $\operatorname{ham}(z,Ay)/m-\eta$, the running example | $k=1$ |
| Stable set at every factor | $u+Ax$ and $Ay$, blocks of $k$ equations | $\frac12-\frac1b\#\{\text{blocks }J\text{ with }z_J=(Ay)_J\}$ | block size $k$ |
| Metric and graphic TSP | $b_0+Ax$ and $Ay$, layered | cost of the selected tour on the metric $D_z$, shifted and scaled | constant |
| Matroids | serialized Reed–Solomon codewords | average inner-code distance of the symbols, minus $\eta$ | $h$ bits |

## Constraint satisfaction

The constraint satisfaction problems are a direct application of the
[base instance](#thm-bounded-independence-lower-bounds-base): their slack matrices are positive
multiples of its shifted Hamming matrix.

```{prf:theorem} Constraint satisfaction on one fixed system matrix
:label: thm-bounded-independence-lower-bounds-csp

(Main Theorem 3, Appendix A) For each of the following problems and each guarantee or factor in
the stated range there are $\kappa,L>0$ and, for all sufficiently large $n$, a system matrix $A$
with $Ln$ equations on $3n$ variables such that the problem requires linear and semidefinite
formulations of size at least $\exp(\kappa n)$.

1. Max-E3-LIN-2 with system matrix $A$, the right-hand sides varying, with guarantees $(c,s)$ for
   all $\frac12<s\le c<1$; hence at every factor $1\le\alpha<2$.
2. Max-3-SAT with zero-one weights on the $8Ln$ clauses that can be written on the scopes of the
   equations, each with exactly three literals, with guarantees $(c,s)$ for all
   $\frac78<s\le c<1$; hence at every factor $1\le\alpha<8/7$.
3. Maximum-weight stable set with zero-one weights on the conflict graph of the system, a fixed
   graph on $8Ln$ vertices of maximum degree at most $8+24L$, at every factor $1\le\alpha<2$.
4. Minimum-weight vertex cover with zero-one weights on the same graph, at every factor
   $1\le\alpha<7/6$; the same holds for set cover with sets of frequency two and for hitting all
   pairs of a fixed family.
```

The thresholds $2$ and $8/7$ are those at which @kothari2026exponential prove semidefinite lower
bounds of order $\exp(\Omega(n/\log^2n))$ for instances whose scopes vary; they are tight, since
one linear program in the local-assignment variables reaches them on every system. With one fixed
system matrix, the reduction of @feige1996interactive gives a graph with $8Ln$ vertices instead of
about $n^3$, so the exponent stays linear in the number of vertices.

## Stable set and knapsack

Grouping a constant number of equations into blocks makes the agreement of whole blocks rare.
This gives every fixed factor.

```{prf:theorem} Stable set at every fixed factor
:label: thm-bounded-independence-lower-bounds-stable

(Main Theorem 4, Theorems B.1 and B.3) For every fixed $\alpha\ge1$ there are $c>0$ and $D$ such
that for every sufficiently large $N$ some graph on $N$ vertices of maximum degree at most $D$
requires linear and semidefinite formulations of size at least $\exp(cN)$ for maximum-weight
stable set within factor $\alpha$, even with zero-one weights. At $\alpha=1$, odd subdivisions of
sparse graphs prove the Sparse Graph Conjecture of @braun2016average, and there are knapsack
polytopes with $m$ items whose linear and semidefinite extension complexities are
$\exp(\Omega(m))$.
```

The graphs come from a fixed recipe built from explicit expanders; the paper shows that they,
and the knapsack instances, can be constructed deterministically in polynomial time.

The stable-set polytopes of these graphs are explicit $0/1$-polytopes of dimension $N$ whose
linear and semidefinite extension complexities are $\exp(\Omega(N))$. Most $0/1$-polytopes have
this property, by counting [@rothvoss2013some; @briet2015existence], but to our knowledge no
explicit example was known; @goos2018extension obtained $2^{\Omega(N/\log N)}$ for linear
formulations on explicit bounded-degree graphs.

## Metric and graphic TSP

A metric assigns a cost to every pair of cities, and every cyclic order of the cities is feasible
for every metric. A tour constructed from an assignment may depend on the instance, and then its
point does not define a column of a slack matrix, the obstacle identified by @braun2019affine.
Selected solutions remove it: we choose one tour for every column string and evaluate it
unchanged on all metrics. Parity gadgets realize the equations of a layered system in a metric.

```{prf:theorem} Metric and graphic TSP
:label: thm-bounded-independence-lower-bounds-tsp

(Main Theorem 5, Theorem C.1) For each of the following versions of TSP there is $c>0$ such that,
for every sufficiently large number $N$ of cities, every linear or semidefinite formulation of
size less than $\exp(cN)$ fails to approximate it within the stated factor: symmetric $(1,2)$-metrics in which every
city has at most four neighbors at distance one, factor $1.0088$; shortest-path metrics of
connected graphs of maximum degree three, factor $1.00588$; and of connected cubic graphs, factor
$1.00353$ for even $N$.
```

The graphic bounds hold also for distances truncated at two, and the graphs may be required to be
bridgeless subgraphs of one fixed graph of maximum degree four. To our knowledge these are the
first lower bounds for approximate formulations of TSP. They complement the upper bounds of the
subtour elimination relaxation, which has polynomial size and integrality gap at most
$3/2-10^{-7}$ for metric TSP [@gupta2026recursive] and at most $89/64$ on graphic instances
[@gupta2026approximating]. On the algorithmic side, @buhai2026approximation obtained a
polynomial-time $(4/3-\varepsilon)$-approximation for graphic TSP; since the subtour relaxation
has integrality gap at least $4/3$ on graphic instances, their analysis compares with an optimal
tour.

## Matroids

The greedy algorithm optimizes every linear objective over a matroid with one independence query
per element. Nevertheless:

```{prf:theorem} Explicit matroids
:label: thm-bounded-independence-lower-bounds-matroids

(Main Theorem 6, Theorem D.1) There are matroids $M_N$ on $N$ elements, for every sufficiently
large $N$, with independence decided by explicit tests, such that for every fixed $1\le\alpha<2$ every linear or semidefinite formulation of
maximum-weight bases or independent sets within factor $\alpha$ has size
$$
\exp\Big(\Omega_\alpha\Big(\frac{N}{(\log N)^{5/2}(\log\log N)^3}\Big)\Big).
$$
The same holds for minimum-cost bases at every fixed factor, and for exact extensions of the base
and independence polytopes. At factor two a linear program with $2N+1$ inequalities suffices.
```

The paper shows that the matroids and their independence tests can be computed in deterministic
polynomial time.

The matroids are elementary split matroids [@berczi2023hypergraph], defined by caps on the
intersections with *centers*, sets of elements that come from a Reed–Solomon code whose symbols
are written in a smaller alphabet by an inner code. The field indexes the centers; it does not
represent the matroid. For $d\ge2$ the matroids have $U_{2,4}$ minors, are neither binary nor
regular, are not representable over any field with at most $d$ elements, and are not paving
(Proposition D.11). Exponential extension complexity of some matroid polytopes follows from
counting [@rothvoss2013some], and explicit examples have been asked for [@aprile2022extended; @ferroni2025face]; regular
matroids admit small extended formulations [@aprile2022regular].

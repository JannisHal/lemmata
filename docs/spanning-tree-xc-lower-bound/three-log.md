---
title: Three logarithms
---

The [refined bound](index.md#three-log) follows the plan of the
[near-cubic proof](near-cubic.md). Fix a proposed factorization of the surviving rows of one
size, choose one tree after seeing it, and compare rows of that column which omit one or two
adjacent vertices of a fixed core. The exact slacks have a surplus that the products cannot
match. This page describes what changes. All estimates are explicit, and the threshold
$\ln\ln n\ge500000$ serves only to separate the absolute constants. Write $L=\ln n$ and
$a=L^{1/50}$, so that $L^3=a^{150}$.

## Longer arms and a weighted surplus

The core again has a path of centers $c_1,\ldots,c_k$, now with $k=\lceil a^{54}\rceil$, but
every center carries a longer arm
$$
  c_i - x_{i,t} - \cdots - x_{i,0} - A_i ,\qquad t=2+\lceil(\ln a)/4\rceil .
$$
There are $m\le a^{55}$ core positions. The endpoints $A_i$ are never omitted; the other
positions form the interior $I$ with edge set $E$. For a vertex $v\in I$ let $d_v$ be its
degree in the core minus one. As before, omitting $v$ gives slack $d_v$, and omitting both ends
of an edge $vw\in E$ gives slack $d_v+d_w-1$.

Direct the edges of $E$ towards $c_1$, and give the edge leaving $x_{i,h}$ the weight
$R^{-\max(0,t-1-h)}$ with $R=10^{150}$; edges between centers get weight one. Write $w_e$ for
these weights and put $\alpha_v=d_vw_v$, where $w_v$ is the weight of the edge leaving $v$
(one at the centers), except that $\alpha_v=0$ at the tips $x_{i,0}$. Then
$$
  \sum_{v\in I}\alpha_vd_v=P+1-kR^{1-t},\qquad
  P=\sum_{vw\in E}w_{vw}(d_v+d_w-1)\le5m,
$$
and $kR^{1-t}\le1/4$. Indeed, the unweighted surplus is one, and each change of weight along an
arm cancels between the two slacks at its lower end, except at the tips. So the tips no longer
need to be paid for: a single omission at a tip has coefficient zero. See `Three/Gap.lean` and
`Three/Weight.lean` (`ThreeLog.weighted_gap`).

The rows are completions. On a pool of $3s$ surviving vertices choose disjoint sets $F$ and
$W$ of $s$ vertices each; all core vertices lie in $F$. Every $X\subseteq F$ is completed to an
$s$-row by a fixed choice of $s-|X|$ vertices of $W$, and averages are taken over a uniformly
random $X$ with prescribed core part. The completion map may be chosen after seeing the row
factors.

## Two systems of support rules

As in the [near-cubic proof](near-cubic.md), each product stores rules that complete a request
to a row of its support inside a random mask of rate $7/8$ plus a few added vertices, with a
main rule and alternatives for the active omitted vertices. There are now two such systems.

| system | density threshold $\gamma$ | fixed bits $b$ | failure rate $\rho$ | inactive mass $\nu$ |
| --- | --- | --- | --- | --- |
| ordinary | $n^{-2000}$ | $K=\lceil10^4L\rceil$ | $a^{110}/n$ | $n^{-1000}$ |
| higher cutoff | $L^{-100}$ | $Q=\lceil1000\ln L\rceil$ | $a^{60}/n$ | $L^{-80}$ |

The block-interchange argument uses $d=\lfloor n/a^{57}\rfloor$ pairs of blocks. If $j$
coordinates are fixed across the successful bit strings, a failure at a success has probability
at most $j/d$ over the distinguished index; if $j>b$, the fraction of successes times this bound
is at most $(b+1)2^{-b}/d$. Because the tail is also divided by $d$, the number $b$ of fixed
bits may be much smaller than the number $K$ of added vertices, and the higher cutoff can use
$b=Q$. Loads are charged per vertex and pruned at $\delta=n^2/(10^{400}L)$; this removes at most
$s$ vertices of the pool. Inactive omissions have mass at most $n^{-500}$ in the ordinary system.
At the higher cutoff, at most an $L^{-40}$ fraction of the products have to fall back on the
ordinary system. See `Three/Locks.lean`, `Three/Repair.lean` and `Three/Stock.lean`.

## Three numerical tests

The comparisons of [Fourier lists](near-cubic.md) are applied to completed functions, in three
versions per product.

| version | function | cutoff | final precision | price if unsuccessful |
| --- | --- | --- | --- | --- |
| ordinary | normalized row factor | $n^{-500}$ | $10m$ | $20480m\sigma$ |
| fine | clipped scales | $\sigma=L^{-10}$ | $10m$ | $288/u$ |
| coarser | clipped scales | $\sigma$ | $u=a^{24}$ | $1$ |

The clipped functions are $\min(1,2^\ell f/(8n))$ for $0\le\ell\le m$. Seeing a coefficient,
one can choose a scale with restoration factor at most eight and no clipping loss on singletons;
on double omissions a loss only helps. Each version uses one list at the fixed precision $R$ and
one at its final precision, built from the same strong sets. Tiny masked means are controlled
without a factor $2^m$ (`Three/Rare.lean`), and `Three/Calm.lean` gives a strong set $D$ of at
most three core vertices: changing a bit outside $D$ changes the conditional mean by a factor at
most $1+1/50$, and at most $1+1/(50v)$ at precision $v\in\{R,p\}$ if no listed extension of $D$
through that bit lies in the core, up to $80$ times the cutoff.

## One tree for all products

Core positions are drawn independently and collisions are paid for. A listed pair at consecutive
arm positions $x_{i,h},x_{i,h+1}$ with an active lower vertex $x_{i,h}$ needs a connected support
row. This row omits $A_i$ and $x_{i,0},\ldots,x_{i,h}$, may or may not contain $x_{i,h+1}$,
contains all other core positions, and contains no free vertex owned by branch $i$; inactive
lower vertices are handled by their small mass. A free vertex is given to a branch only if it avoids that branch's mask, the
auxiliary sets and the switched repairs of the listed active pairs there. Choosing the remaining
vertices of an arm along a walk among the admissible vertices keeps each branch available with
probability at least $1000^{-(t+3)}$, independently across branches, so some free vertex lacks an
owner with probability at most $2s(1-1000^{-(t+3)})^k\le1/8$ (`Three/Opening.lean`,
`Three/Owners.lean`). Each product $j$ is charged a failure price $e_j$, and
`Three/Fees.lean` and `Three/Expense.lean` show that one experiment yields a tree with
$\sum_je_j<1$, including collisions, auxiliary exclusions and owners.

## The contradiction

For each product use the first successful version. With $g(J)$ its mean over completions with
core part $I\setminus J$,
$$
 \sum_v\alpha_vg(\{v\})\le\Bigl(1+\frac1{500m}\Bigr)\sum_{vw\in E}w_{vw}\,g(\{v,w\})
   +80nm\tau+\frac{e_j}4 ,
$$
spending only edges from $D$ to its complement, so that no edge is used twice
(`Three/Score.lean`, `Three/Protect.lean`, `Three/Switch.lean`). Multiplying by the right
coefficients and summing, the left side is at least $P+3/4$, while the right side is below it,
since $P\le5m$, $80rnm\tau\le1/4$ and $\sum_je_j<1$ (`Three/Finite.lean`). The public statements
are assembled in `Three/Lower.lean`, `Three/XC.lean` and `ThreeLogResults.lean`.

## Why three logarithms

`ThreeLog.Criteria.ceiling` (`Three/Ceiling.lean`) shows that the explicit conditions of this
argument force $r(\ln n)^3<n^3$ for every choice of their parameters. Roughly, the cutoff forces
$L\le3q$ for the moment parameter $q$; the ordinary witnesses and the inactive omissions force
$\gamma\rho\le1$ and $K\ge L$; and the pair rate, the load condition and pruning together give
$10^9rKq^2\le s^3$. Going further requires changing a part of the argument, for instance the
accounting of simultaneous support witnesses.

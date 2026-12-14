---
title: Comparing omissions in one tree column
---

The [near-cubic bound](index.md#near-cubic) concerns exact nonnegative factorizations.
Covering positive entries is easier: the whole subtour support has a cover of size
$O(n^2\log n)$ [@khoshkhah2018combinatorial]. What does a factorization have to do that a
cover does not? In a fixed tree column $T$, the **same** coefficient $v_j(T)$ multiplies the
row function $f_j$ at every row. We will compare weighted sums of entries in one such column.
The true slacks differ by one unit more than the factors can supply.

This page explains the proof in `NearCubic/`. We start with the numerical contradiction,
then explain how the tree is chosen. The tree depends on the proposed factorization; the
argument is not a rank lower bound for a one-column matrix.

## The tree and the unit difference

Write $L=\ln n\ge10^4$, $n/16\le s\le n/8$. The [deletion argument](index.md#near-cubic)
leaves a set of at least $3n/4$ vertices on which every $s$-set is a row. Within this set take
$H$ of size $2s+d$, with $d=\lfloor n/(10^6L)\rfloor$. Assume there are
$r\le n^3/(10^{90}L^7)$ nonnegative products. On $s$-sets in $H$ we have
$$
  |S|-1-|E(T[S])|=\sum_{j=1}^r f_j(S)v_j(T).
$$
Normalize each nonzero left function by its maximum on these rows and absorb that maximum in
$v_j$. At a maximizing row every term is bounded by the slack, so $0\le v_j(T)\le n$.
Replace a zero product by two zero functions. Extend $f_j$ by zero to all other sets, and
write $\mathcal A_j=\{S:f_j(S)>0\}$. A single connected $T[S]$ with $S\in\mathcal A_j$
forces $v_j(T)=0$ (`Normalize.lean`).

Take $k=\lceil100L\rceil$, a set $F\subseteq H$ of size $2s$, and distinct labels in $F$
for the following $4k$ core vertices:

- arrange the centers $c_1,\ldots,c_k$ in a path;
- at each center add the path $c_i$–$y_i$–$x_i$–$A_i$;
- attach each remaining vertex of $F$ to one of the endpoints $A_i$, and each vertex outside
  $F$ to $c_1$.

Let $B$ be the core, $I=B\setminus\{A_1,\ldots,A_k\}$ and $E$ the $3k-1$ edges inside $I$.
For $p\in I$ put $d_p=\deg_I(p)-1+\mathbf1_{\{p\text{ is an }x_i\}}$. Start with the
whole core and any subset of the free leaves in $F$. This is a connected row whenever its
size is $s$. Omitting $p$ gives slack $d_p$ and omitting adjacent $p,q$ gives slack
$d_p+d_q-1$, in each case on reaching size $s$. The common edge is lost only once.
Put $P=\sum_{pq\in E}(d_p+d_q-1)$. Counting incidences gives
$$
 \sum_p d_p=4k-2,\qquad
 \sum_p d_p^2-P=|E|-\sum_p d_p+k=1,\qquad 0\le P\le15k.
$$
These are the tree and slack calculations in `Tree.lean`, `Slack.lean` and `Gap.lean`.

Use a uniform subset $Z$ of $F\setminus B$ and write
$$
 g_j(J)=\mathbb E_Z f_j((B\setminus J)\cup Z),\qquad
 M_m=\Pr[\operatorname{Bin}(2s-4k,1/2)=s-4k+m].
$$
Do **not** condition on the row size. The zero extension contributes the factor $M_{|J|}$
when we reconstruct the slack. In particular $g_j(\varnothing)=0$ if $v_j(T)>0$.

## What the chosen tree must do

Set $\tau=n^{-500}$ and $\eta=1/(500k)$. We choose one tree for which, for every $j$ with
$v_j(T)>0$,

$$
 \sum_{p\in I}d_p g_j(\{p\})\le
 (1+\eta)\sum_{pq\in E}g_j(\{p,q\})+(4k-2)\tau .
$$ (eq-spanning-tree-xc-lower-bound-omissions)

Multiply by $v_j(T)$ and sum over $j$. Reconstructing the single and double omissions yields
$$
 (P+1)M_1\le (1+\eta)P M_2+r(4k-2)n\tau.
$$
The ratio $M_2/M_1=(s-1)/(s-4k+2)$ is at most $1+\eta$.
For $m=s-4k+1$, getting exactly $m$ heads on $2m$ fair coins and then $4k-2$ tails shows
$M_1\ge2^{-(4k-2)}/(2m+1)\ge n^{-405}$. Thus the additive term is at most $M_1/4$.
But $((1+\eta)^2-1)P<1/4$. The two errors cannot account for one extra unit. See
`Mass.lean`, `Bin.lean` and `Sum.lean`.

## Comparing the contribution of one product

The construction below supplies each $f_j$ with two lists of subsets of $F$,
$\mathcal L_j\subseteq\mathcal W_j$. For the chosen labels, the members of $\mathcal W_j$
inside $B$ use at most three labels in total, and no triple of $\mathcal L_j$ in $B$
contains an edge of $E$. Fix $j$ with $v_j(T)>0$ and omit its subscript.

There is a set $D\in\mathcal L$ inside $B$ such that changing an omission at a single
$v\notin D$ gives $g(J)\le1.02g(J')+\tau$. The multiplier improves to $1+\eta$ if no list
member $Y\in\mathcal L$ satisfies $D\cup\{v\}\subseteq Y\subseteq B$. One further property
is needed: if $\{x_i,y_i\}\in\mathcal L$ then $g(\{x_i\})\le\tau$.

For each $p$ with $g(\{p\})>\tau$ we must have $p\in D$, by comparison with the empty
omission. Use only its edges $pq$ with $q\notin D$. This uses no edge twice.

1. If $p=x_i$, the edge to $y_i$ admits the improved comparison: any list member extending
   $D$ through $y_i$ would have to be exactly the forbidden exceptional pair.
2. Otherwise, if an incident edge lies inside $D$, then $D$ is that edge. Every one of the
   remaining $d_p$ edges admits the improved comparison, since a triple containing the
   internal edge is forbidden.
3. If all $d_p+1$ incident edges are available, average the coarse comparisons and multiply
   by $d_p$. Since $1.02d_p\le d_p+1$, this costs at most the sum of their double omissions
   plus $d_p\tau$.

Summing gives [](#eq-spanning-tree-xc-lower-bound-omissions) (`Cross.lean`, `Score.lean`,
`Factor.lean`). We explain next how to meet the hypotheses simultaneously.

## Preparing support witnesses before choosing the core

For an exceptional pair, we will try to make some row in $\mathcal A_j$ connected, forcing
$v_j(T)=0$. The row must contain the $a=4k-3$ core positions other than $x_i,y_i,A_i$ and
omit $x_i,A_i$. One cannot simply choose an independent row for each factor: the leaves
have to attach to endpoints in **one** tree.

Start with a pool $G$ of size between $2s$ and $2s+d$. For any family $\mathcal B$ of
$s$-sets of $G$ of density $\beta\ge n^{-2000}$, there is a rule adding at most
$K=\lceil10^4L\rceil$ labels to a rate-$7/8$ product mask $R$ on $[n]$. It sees the mask
but not the independent uniform $a$-set $C$ of $G$. With failure probability at most
$\rho/2$, where $\rho=10^{14}L^2/n$, it gives
$$
 C\subseteq S\subseteq C\cup R\cup D(R)\quad\text{for some }S\in\mathcal B.
$$
Additions are confined to the union of the family. Here are the two ingredients.

- Take a uniform $m$-set $U$ of $G$ with $m=s+da+a$, a uniform $s$-set $S$ in $U$ and an
  independent request $C$. The probability that $S\in\mathcal B$ but no member of
  $\mathcal B$ lies between $C$ and $U\cup C$ is at most $\beta K/d+2^{-K}$.
  To see why, form $d$ disjoint pairs of blocks of size $|C\setminus S|$, one in
  $S\setminus C$ and one in $U\setminus(S\cup C)$. Choose the new row by swapping the
  blocks in any subset of pairs. Move $C\setminus S$ to the opposite block at a random
  index (swap it with the outside block there **before** the block swaps). Follow by a
  uniform relabeling, which restores the original distribution after averaging. For fixed
  relabeling, a miss at an index forces that bit to be constant over the successful rows
  of this cube. Either there are fewer than $K$ fixed bits, or at most a $2^{-K}$ fraction
  of rows succeed (`Blocks.lean`, `Orbit.lean`, `Shadow.lean`).
- Weight $U$ by its internal density of successful rows. Since $K/d\le\rho/16$ and
  $(n+1)2^{-K}\le\beta\rho/16$, at least a $\beta/2$ fraction of all $U$ miss at most a
  $\rho/4$ fraction of requests. Call them good and put $b(R)=\min_{U\text{ good}}|U\setminus R|$.
  A two-rate product inequality gives $\Pr_p[b=0]\,\mathbb E_{7/8}2^b\le1$ at
  $p=m/|G|\le3/4$. Induct on the bits: the section probabilities $a_0\le a_1$ and means
  $b_1\le b_0\le2b_1$ satisfy $a_i b_i\le1$. The product of mixtures is largest at $p=3/4$;
  its cross terms are at most $10/32$ since $x=a_1b_0\le2$, $y=a_0b_1\le1$, $xy\le1$
  imply $3x+7y\le10$. The diagonal terms cost at most $22/32$. The binomial mode at $m$
  gives $\Pr_p[b=0]\ge\beta/(2(|G|+1))$, so $b>K$ costs at most $\rho/4$. Add the missing
  labels of a closest good set that occur in the family (`Distance.lean`, `Rules.lean`).

Start at $G=H$. Activate a label $x$ for $j$ whenever its omitted family (rows of
$\mathcal A_j$ inside $G$ missing $x$) reaches the density threshold. Store its rule, using the
first stored rule for $j$ as the default. If the default adds $x$, switch to the rule stored
for $x$. The selected additions $D_{jx}(R)$ avoid $x$; the witness itself need only avoid
$x$ **when $C$ and $R$ do**. Their union $P_j(R)$ over active labels has size at most $K(K+1)$.

Prune labels $z$ with $\sum_j p_{jz}>\delta=n^2/(10^{60}L^4)$, where
$p_{jz}=\Pr[z\in P_j(R)]$. These loads only increase, and $rK(K+1)\le d\delta$ pays for
at most $d$ removals. Repeat until no new activation is needed. Stored witnesses remain valid
in the original support. The **count** of missed requests cannot increase under restriction,
and $\binom{2s+d}a/\binom{2s}a\le2$. Thus the two possible rules together cost at most
$2\rho$ on any final $2s$-set $F$ in the pool. Choose such an $F$ where every inactive
omitted family has uniform cube probability at most $n^{-1000}$: averaging over $F$ bounds the
sum of those probabilities by $rn\cdot n^{-2000}$ (`Bank.lean`, `Prune.lean`, `Pool.lean`).

## Two lists from the numerical values

On the fair cube on $F$, put $q=\lceil1000L\rceil$, $\theta=1/(8q)$, $w=1/(8k)$ and
$\xi=\theta w^2$. At a starting set $D$ and an assignment on $D$, zero out inconsistent inputs
of $f_j$, obtaining $h$ with mean $\mu$. Skip the assignment if $2^{4k}\mu\le\tau$. Otherwise
$\mu\ge4^{-q}$, and the Walsh coefficients satisfy
$$
 \sum_U\theta^{|U|}\widehat h(U)^2\le16\mu^2.
$$
Indeed, the two-point inequality $((a+b)^{2q}+(a-b)^{2q})/2\le(a^2+8qb^2)^q$ iterates
using the triangle inequality in $L^q$. For the polynomial with coefficients
$\theta^{|U|}\widehat h(U)$, its squared $L^{2q}$ norm is at most the displayed left side
$M$, and its inner product with $h$ is $M$. Splitting at height $2\sqrt M$ gives
$M\le2\sqrt M(\mu+4^{-q})$ (`Branching/Moment.lean`).

Start with the empty set. At starts of sizes $0,1,2$ in order, add $D\cup U$ for nonempty
$U$ disjoint from $D$ if $1000|\widehat h(U)|>\mu$. From this family of strong sets, at
starts of size at most three, do **one** finer step with $10^4k$ in place of $1000$ to form
$\mathcal L_j$. From the same strong starts include also the sets passing the threshold
$10^4k|\widehat h(U)|>\mu w^{|U|}$ to obtain $\mathcal W_j\supseteq\mathcal L_j$.
Squaring the thresholds and using the weighted estimate gives
$$
 \sum_{Y\in\mathcal L_j}\theta^{|Y|}\le10^{40}L^2,\qquad
 \sum_{Y\in\mathcal W_j}\xi^{|Y|}\le10^{41}L^2.
$$
Only the last step costs a factor of order $k^2$ (`Branching/Lists.lean`, `Num.lean`, `Lists.lean`).

Choose a largest strong set $D$ inside the core. For a non-skipped assignment, Fourier
inversion on $B\setminus D$ gives the core mean, with a factor $2^{|D|}$ to undo the zeroing.
The coefficients outside the wide list contribute at most $\mu/(10^4k)$ before this factor,
as $(1+w)^{4k}-1\le1$. The remaining terms use at most three labels, hence at most eight
terms, each at most $\mu/1000$ by maximality. For the improved comparison, terms containing
the changed bit are each at most $\mu/(10^4k)$; the others cancel. The mean is at least
$0.982\cdot2^{|D|}\mu$ and the difference at most $0.018\cdot2^{|D|}\mu$ (another factor
$1/(10k)$ in the improved case). A skipped assignment costs at most $\tau$ (`Ratio.lean`).

## A simultaneous choice, without conditioning away collisions

Sample the $4k$ core positions independently and uniformly in $F$. A fixed $u$-set occurs
among $h$ positions with probability at most $(h/|F|)^u$. The list costs above bound the
probability of a listed pair at $x_i,y_i$ by $\alpha_2=10^{52}L^4/n^2$ and a listed triple at
specified positions by $\alpha_3=10^{58}L^5/n^3$. To exclude four labels in the wide list,
first exclude a contained member of size at least four, then four labels from the union of
its members of size at most three. That union has size at most $3\cdot10^{41}L^2/\xi^3$.
Together these failures cost at most $\alpha_4=10^{306}L^{48}/n^4$ per factor.

For each branch independently given the labels, draw a rate-$7/8$ mask $R_i$ off $x_i,A_i$.
This conditioning costs at most $64$. At a listed pair active at $x_i$, request the other
$a$ positions, excluding $x_i,y_i,A_i$. Before conditioning the mask, given the pair, a
full-size request is uniform in $F$ and $A_i$ is still uniform. Pay for a missed full-size
request or an added $A_i$, at cost at most $64(2\rho+K/|F|)$ given the pair. On a distinct
draw, containment now ensures that the witness omits both $x_i$ and $A_i$.

Forbid $z\in F$ to attach to $A_i$ if $z\in R_i$ or $z\in P_j(R_i)$ for any factor with a
listed pair there. The conditional probability is at most $7/8+64\sum_j\mathbf1_{\{\text{pair listed for }j\}}p_{jz}$.
These bounds depend on disjoint pairs of sampled positions, so they average independently,
each to at most $7/8+64\alpha_2\delta\le15/16$. Put $b=2s$. Including collisions, the total
failure probability is at most
$$
 \frac{(4k)^2}{b}+r\alpha_4+12rk^2\alpha_3+
 64rk\alpha_2(2\rho+K/b)+b(15/16)^k<1.
$$
The threshold $L\ge10^4$ gives $n\ge10^{320}L^{50}$; each term is below $1/8$.
See `Select.lean`, `Costs.lean` and `Expense.lean`.

Choose any permitted attachment for each free vertex. An active exceptional witness contains
all centers, all other branches and possibly $y_i$. Its free leaves attach to present
endpoints, and its vertices outside $F$ attach to $c_1$. Thus it is connected. With $v_j(T)>0$
only an inactive exception is possible, and then $g_j(\{x_i\})\le2^{4k}n^{-1000}\le\tau$.
This proves the last property needed for [](#eq-spanning-tree-xc-lower-bound-omissions).
`Tight.lean`, `Actual.lean`, `Finite.lean` and `Lower.lean` assemble the contradiction;
`XC.lean`, `Results.lean` and `Minors.lean` give the [consequences](index.md#near-cubic).

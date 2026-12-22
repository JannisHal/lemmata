---
title: Exponential lower bounds for metric and graphic TSP formulations
---

```{include} ../_generated/provenance/tsp-formulation-bounds.md
```

A tour can be encoded once and priced against many different distance matrices.
How small can a linear or semidefinite formulation be if its optimum must approximate
the cheapest tour for **every** one of those matrices? For general symmetric metrics,
our strongest reported lower bound requires exponential size through factor
**$1.022088$**. The comparison below distinguishes that result from the bounds
proved here under additional restrictions on the distances.

Even when each city has at most four unit-distance neighbors and all other
cities are at distance two, we prove an exponential lower bound through factor
$1.008994$. The improvement over [](#thm-bounded-independence-lower-bounds-tsp)
comes from a counting argument. In the construction of @pelleriti2026exponential, flipping a
whole interval of switches affects only two links at its ends. A minimum must
withstand *all* these flips. One bit of memory per list suffices to enforce the
resulting constraints.

## What the lower bounds measure

For $N$ cities let $\pi$ be a permutation in visit order. For an instance $i$ with
price matrix $D_i$, put

$$
  L_i(\pi)=\sum_{j=0}^{N-1}D_i\bigl(\pi(j),\pi((j+1)\bmod N)\bigr),
  \qquad \mathrm{OPT}_i=\min_\pi L_i(\pi).
$$

```{prf:definition} Common formulation lower bound
:label: def-tsp-formulation-bounds-model

For a family $D=(D_i)_{i\in I}$, write $\operatorname{Requires}(D,c,a)$ if the
following holds for every $1\le\alpha\le a$. Take one feasible region $K$, one
point $p_\pi\in K$ for each visit order, and one affine function $w_i$ per instance,
with

$$
  w_i(p_\pi)=L_i(\pi) \quad\text{for all }i,\pi,\qquad
  w_i(x)\ge \mathrm{OPT}_i/\alpha \quad\text{for all }i,\ x\in K.
$$

Then an LP needs at least $\lceil e^{cN}\rceil$ inequalities, and a real SDP
needs matrix order at least $\lceil e^{cN}\rceil$. Both allow an arbitrary
finite-dimensional ambient space and free affine equations.
```

These are [](#def-extended-formulations-core-fc-lp) and
[](#def-extended-formulations-core-fc-sdp) with minimization sign $-1$, soundness
$\mathrm{OPT}$ and completeness $\mathrm{OPT}/\alpha$. The feasible region and
encoded points may depend on the family and on $\alpha$, but not on $i$.
The objective may depend on $i$ in any way. This is not a running-time bound or a
claim about an LP built separately for one instance.

## Computational hardness versus formulation size

For symmetric metric TSP, the reported common LP and real SDP bound is
**$1.022088$**, compared with a computational hardness threshold of
$96552/95131$. The gap above one is about $1.48$ times as large:
$(1.022088-1)/(96552/95131-1)\approx1.48$. This does **not** imply
NP-hardness at $1.022088$.

The columns answer different questions:

- **Computational threshold $r$.** Unless $\mathrm{P}=\mathrm{NP}$, no
  polynomial-time algorithm guarantees any fixed $1\le\alpha<r$ against
  the optimum tour. The exact fractions, not the rounded decimals, set the
  strict thresholds.
- **Common LP/SDP endpoint $a$.** For every $1\le\alpha\le a$, including
  the endpoint, the size lower bound is exponential and unconditional.
  The reported column includes results from a separate, unpublished formulation
  draft. The last column gives the endpoints proved in this entry.

| TSP family | Best cited $r$ | Reported $a$ | This entry $a$ |
| --- | ---: | ---: | ---: |
| Symmetric metric | $96552/95131\approx1.014937$ | **$1.022088$** | $1.008994$ |
| $(1,2)$, at most four unit neighbors | $403/402\approx1.002488$ | **$1.008994$** | $1.008994$ |
| Graphic, maximum degree at most four | $30560/30357\approx1.006687$ | **$1.015855$** | $1.005995$ |
| Graphic, subcubic | $247525/246104\approx1.005774$ | **$1.015855$** | $1.005995$ |
| Graphic, cubic | $1153/1152\approx1.000868$ | **$1.010570$** | $1.003597$ |

The first four computational thresholds are from the December 2026 manuscript
of @vule2026parity, Theorem 4.1 and Proposition G.1. The cubic threshold is
from @karpinski2015approximation, Theorem 5.4. The binary and degree-four
rows also apply without their degree restrictions, by inclusion. The graphic
rows use full shortest-path distances in connected **unweighted** graphs.
The formulation witnesses are already bridgeless. The degree-three extension
of the metric theorem uses **weighted** edges, not cubic graphic distances.

**A further cubic consequence.** The cited cubic threshold can be improved to
$61729/61526\approx1.003299$ by modifying the subcubic construction of
@vule2026parity, Appendix G. This is a deduction from that construction, not
its stated theorem. The Lean results are the graph and walk reduction
[](#prop-tsp-formulation-bounds-diamond) and the numerical separation
[](#lem-tsp-formulation-bounds-diamond-gap). They do not assert NP-hardness.

With $J$ checkers and $m$ rows, the graph has $N=8(J+m)$ vertices. Exactly
$D=2J+2m=N/4$ have degree two: vertices $4,7$ in each checker and the four
interior vertices of each stem joining a pair of rows. All others have degree
three. The graph is bridgeless: every internal checker or row edge lies on a
cycle, and contracting these gadgets leaves a connected multigraph of even
degrees. This bridgelessness observation follows from Figure 4 rather than
from the statement of Proposition G.1. Replacing the degree-two vertices by
diamonds takes linear time in the size of the graph.

At precision $k$, the YES walk in Appendix G has length $N+O(m/k)$. Checker
paths and satisfied stems have odd multiplicities at the replaced vertices;
doubled joining edges do not change parity. Only the stems of the $u$ failed
rows can require four-cycles, at most $2u=O(m/k)$ extra traversals. The NO
lower bound before replacement is $N+m/2-O(m/k)$. Since $J/m=27921/2842$,
the new limiting ratio is

$$
  1+\frac{m/2}{N+3D}=1+\frac47\frac{1421}{246104}=\frac{61729}{61526}.
$$

For any fixed factor strictly below this ratio, a sufficiently large constant
$k$ separates the cases. This uses the source hardness and polynomial-time
construction of the manuscript, not a formulation lower bound.

## Formulation bounds proved here

```{prf:theorem} Sparse binary metrics and unrestricted metrics
:label: thm-tsp-formulation-bounds-sparse

There are $c>0$ and $N_0$ such that for every $N\ge N_0$,
$\operatorname{Requires}(D,c,1.008994)$ holds for each of the following families:

- all symmetric metrics on $N$ cities with off-diagonal distances in $\{1,2\}$
  and at most four neighbors at distance one per city;
- all symmetric real metrics on $N$ cities.
```

For the graphic bounds a **host** $B$ is a fixed simple graph on the $N$ labeled
cities. Write $\mathcal W(B)$ for its connected, bridgeless spanning subgraphs
$G$ of maximum degree at most three such that every edge of $B$ has endpoints at
unweighted graph distance at most eleven in $G$. In the cubic case require every
vertex of $G$ to have degree exactly three.

```{prf:theorem} Full and capped graphic distances
:label: thm-tsp-formulation-bounds-graphic

There are $c>0$ and $N_0$ such that for every $N\ge N_0$ and each admissible
row of the table there is one host $B$ of maximum degree at most four with
$\mathcal W(B)\ne\varnothing$.

| Graph class | Admissible orders | Factor $a$ |
| --- | --- | ---: |
| Bridgeless subcubic | All | $1.005995$ |
| Bridgeless cubic | Even | $1.003597$ |

For this host, $\operatorname{Requires}(D,c,a)$ holds for the full shortest-path
metrics $D_G=d_G$, $G\in\mathcal W(B)$, and, for every real $t\ge2$, for the
family $D_G=\min\{t,d_G\}$ on the same graphs. The minimum is entrywise.
```

The cap is applied **after** computing distances. At $t=2$ an edge costs one and
every other off-diagonal pair costs two. In particular, even a formulation designed
for this particular host and cap must have exponential size.

```{prf:theorem} A fixed price rule for each pair
:label: thm-tsp-formulation-bounds-repricing

With the same quantifiers on $c,N_0,N$, graph class and host as in
[](#thm-tsp-formulation-bounds-graphic), the conclusion holds for every graph
family $\mathcal Q\supseteq\mathcal W(B)$ and every collection of functions
$r_{uv}=r_{vu}$ satisfying

$$
    \min\{2,x\}\le r_{uv}(x)\le x \qquad(x\ge0).
$$

Use the matrices $D_G(u,v)=r_{uv}(d_G(u,v))$ for $G\in\mathcal Q$. Each rule
is fixed across graphs. No triangle inequality is assumed for these matrices.
On disconnected graphs the distance between unreachable vertices is taken to be
zero, as in Mathlib; only the connected subfamily is needed for the bound.
```

```{prf:corollary} Finite families with one exponent
:label: cor-tsp-formulation-bounds-finite

There are common constants $c>0$ and $N_0$ such that at every $N\ge N_0$ each
of the following promises has a finite nonempty family $D$ satisfying
$\operatorname{Requires}(D,c,a)$: integer metrics and sparse binary metrics,
both at $a=1.008994$, and the two graph classes above at their respective factors
and admissible orders. Each graph family uses full distances on subgraphs of one
host, with the same degree and detour bounds as above.
```

```{prf:proof} of [](#cor-tsp-formulation-bounds-finite)
:nonumber:

Take the smaller exponent and the larger size threshold in
[](#thm-tsp-formulation-bounds-sparse) and [](#thm-tsp-formulation-bounds-graphic).
A sparse binary metric is determined by the set of its unit pairs; taking all
off-diagonal distances equal to two shows nonemptiness. This same finite family
witnesses the integer-metric claim. The host families are nonempty and finite
because the graphs are simple. Enumerating a family just reindexes the objectives.
```

## Counting minimum-score assignments

Use the paired construction of Appendix C of @pelleriti2026exponential.
There are $m=10^6u$ parity checks, with $u>0$. Each check has one slot of each of
three colors. In one color the $m$ slots form $u$ lists of $\ell=500000$ successive
pairs. Each pair is a switch carrying a bit. A check is *flagged* if its three
bits have the wrong parity. A link between consecutive switches on a list is
*broken* if their bits differ. The score is the number of flags plus the number
of broken links.

For each target parity string choose a minimum-score assignment. Among ties
minimize the sum of $\ell-i$ over breaks entering positions $i$, numbered from
zero. On one list let $r_i$ count flags in the pair at position $i$, and let $b_i$
indicate a break entering that position, with $b_0=b_\ell=0$.
Flipping the interval $[i,j)$ changes $2(j-i)$ distinct check slots in this
color, one per affected check. The score change is at most

$$
  2-2b_i-2b_j+2\sum_{k=i}^{j-1}(1-r_k).
$$

It is nonnegative. When $b_i=1$ the flip would remove this break and add at
most a later one, so the change must be strictly positive. Using the evenness
of the displayed upper bound gives

$$
  2b_i+b_j+\sum_{k=i}^{j-1}(r_k-1)\le1 \qquad (0\le i<j\le\ell).
$$

At position $j$, let $s_j$ be the maximum of zero and the left sides without
$b_j$, over $i<j$. Thus $s_j+b_j\le1$. Starting from $s_0=0$, the load
$s_j+2b_j+r_j$ is at most two and $s_{j+1}$ equals one exactly at load two.
Indeed $s_j$ and $b_j$ cannot both be positive, so their contributions combine
by addition when taking the new maximum. Allowing an extra possible break at
the first position only increases the count.

```{prf:lemma} Third moment on one list
:label: lem-tsp-formulation-bounds-moment

Give an unflagged slot or intact incoming link weight $41$, and a flagged slot
or broken incoming link weight $6$. For a sequence $x$ of $\ell$ pairs of flags,
let $w(x)$ be the product of the slot weights. Let $X(x)$ be the sum of products
of incoming-link weights over all runs of the load rule starting at zero, with
either final state allowed. For every $\ell\ge0$,

$$
   \sum_x w(x)X(x)^3 \le 2\cdot 202118086^\ell.
$$
```

```{prf:proof} of [](#lem-tsp-formulation-bounds-moment)
:nonumber:

For a suffix write $(X,Y)$ for the two sums starting from states zero and one.
The empty suffix has values $(1,1)$. Prepending one pair gives:

| Flags on pair | New values | Slot weight including choices |
| ---: | --- | ---: |
| $0$ | $(41X+6Y,41X)$ | $41^2$ |
| $1$ | $(41X,41Y)$ | $2\cdot41\cdot6$ |
| $2$ | $(41Y,0)$ | $6^2$ |

Put $T=202118086$ and
$P(X,Y)=10^6X^3+385036X^2Y+49931XY^2+16910Y^3$.
Subtract the weighted sum of $P$ on the three new pairs from $T P(X,Y)$.
Expanding gives

$$
  460723X^3+9828646X^2Y+38900558XY^2+161412140Y^3\ge0.
$$

Iterate this inequality and use $10^6 X^3\le P(X,Y)$ and $P(1,1)\le2\cdot10^6$.
```

For a fixed flag set $I$ let $W_c(I)$ be the product of $X$ over the lists of
color $c$. The inequality $3\prod_c W_c\le\sum_c W_c^3$ lets us count one color
at a time. Within one color the lists partition all the checks. Thus, weighting
flags only once, the third-moment lemma gives at most $(2T^\ell)^u$ for the
weighted sum of the products of the three colors' link counts.

Flags, breaks and the $3u$ initial switch bits determine the target. There are
$5m/2$ weighted positions, including the first incoming links, which are intact
in an actual description. If every target admitted score at most $215886u$,
comparison of the weights of the chosen descriptions with the total would give

$$
   2^{10^6u}41^{2284114u}6^{215886u}\le 2^{3u}(2T^{500000})^u.
$$

The integer inequality $4T^{250000}<2^{500000}41^{1142057}6^{107943}$,
raised to $2u$, contradicts this. Hence some target forces score strictly
above $215886u$. Adding the parities of a consistent assignment preserves the
minimum score: flip the corresponding entire lists, which creates no new breaks.

## From the count to formulations

```{prf:proof} of [](#thm-tsp-formulation-bounds-sparse) and [](#thm-tsp-formulation-bounds-repricing)
:nonumber:

The paired construction supplies a binary matrix $A$ for which $Ay$ and the
translate $b+Ax$ by the target just found are uniform on every set of at most
$2d$ coordinates, with $d$ linear in $N$. The hard instances use $b+Ax$.
For each $y$ the construction selects a tour $C_y$ cheap at $Ay$. We need
lower bounds for **all** tours on the hard instances, but locality only for the
prices of the selected tours. This is the distinction in
[](#thm-bounded-independence-lower-bounds-selected).

**Binary metrics.** With the girth parameter $10^8$, the paired decoder gives
cost at least $N+215886u/2$ for every tour on a hard instance. Here
$12m\le N\le12m+u$. The selected tour costs at most $N+7.03u$ at its own
string, including joins and padding. Thus the hard cost is at least
$\alpha\beta N$ for $\alpha\le1.008994$ and $\beta=1.0000007$, while the
selected cost is at most $\gamma N$ with $\gamma=1.0000006$. Each binary
leg price depends on a bounded number of string coordinates. Setting the
diagonal to zero does not change any tour price. Restriction to this family
proves the unrestricted metric claim as well.

**Graphs.** The original fixed-host construction uses two copies. Retain the
edges of an arbitrary tour that belong to the graph, and contract the stretched
pieces. The resulting edges are subtour-free, and contraction does not increase
the sum of missing degrees. Each copy decodes an assignment whose score is
charged to that sum. The two scores therefore force at least $2\cdot215886u$
missing degrees. Each nonedge accounts for two of them, so even the cost
clipped at two is at least $N+215886u$. The original cycle assembly gives a
selected tour with full cost at most $1.0000008N$ at its own string. The size
bounds are $km\le N\le(k+0.001)m$ for $k=36$ and $60$, respectively.
In each row of the table, $(a\cdot1.000001-1)(k+0.001)<0.215886$.
Thus take $\beta=1.000001$ and $\gamma=1.0000008$. The padding construction
covers all sufficiently large admissible orders without changing the graph
promises.

For every pair the rule bounds preserve both estimates: clipped cost is a
lower bound and full cost an upper bound. On its own graph each selected leg
has length at most two. The detour promise bounds its length on every other
graph of the construction by $22$. Exploring the corresponding bounded-radius
neighborhood in the host reads only a bounded number of bits, since every edge
test does. Applying a fixed $r_{uv}$ to this distance cannot require another
bit. This last step would not follow merely from pointwise bounds on a price
chosen afresh for each graph.

**Rank and size.** In either construction let $M$ be the uniform bound on
selected leg prices. At a string $z$ use the normalized column
$F_y(z)=(L_z(C_y)/N-\beta)/M$. It is a nonnegative rescaling of the
minimization slack plus a nonnegative row offset on hard inputs. The leg
terms have total oscillation at most one, and at $Ay$ the value is at most
$-(\beta-\gamma)/M$. The selected-solutions bound now gives exponential size
for both models. Enlarging the instance family cannot reduce the required size.

**Visit orders and equations.** The circuit proof counts both orientations of
an undirected edge. A listing induces a circuit by conjugating the cyclic shift;
conversely the degree-two and subtour conditions give a single cycle and hence a
listing. These choices do not use prices. The circuit sum is exactly twice the
listing cost. Finally, translate the free affine subspace by one encoded order
and work in its direction space. This changes neither the number of LP rows nor
the matrix order of the pencil. The finite minimum is attained, so a lower bound
on every feasible objective is the circuit guarantee used in the reduction.
```

```{prf:proof} of [](#thm-tsp-formulation-bounds-graphic)
:nonumber:

In [](#thm-tsp-formulation-bounds-repricing) take $\mathcal Q=\mathcal W(B)$.
Choose either $r_{uv}(x)=x$ or $r_{uv}(x)=\min\{t,x\}$ uniformly over pairs.
Both satisfy the bounds for every $t\ge2$. The common cap preserves the triangle
inequality because $x\mapsto\min\{t,x\}$ is nondecreasing and subadditive on
nonnegative arguments.
```

## From subcubic to cubic graphs

Here the cost is the full unweighted shortest-path distance. A **diamond** is
$K_4$ minus an edge. Call the two nonadjacent vertices its poles.

```{prf:proposition} Diamond replacement
:label: prop-tsp-formulation-bounds-diamond

Let $G$ be a finite connected simple graph in which every vertex has degree
two or three. Write $D$ for the number of degree-two vertices. Replace each
of them by a diamond, attaching its two old edges at different poles.
The resulting graph $H$ is connected, simple and cubic, has $|V(G)|+3D$
vertices, and is bridgeless if $G$ is bridgeless.

Every closed spanning walk in $H$ gives one in $G$ shorter by at least $3D$.
Conversely, let $W$ be any closed spanning walk in $G$. Let $b(W)$ count
degree-two vertices at which **both** incident edge multiplicities are even,
including zero. There is a closed spanning walk in $H$ of length exactly
$|W|+3D+b(W)$. For any labelings of the cities, the permutation optima satisfy

$$
  \mathrm{OPT}(G)+3D \le \mathrm{OPT}(H) \le |W|+3D+b(W).
$$
```

```{prf:proof} of [](#prop-tsp-formulation-bounds-diamond)
:nonumber:

Use the path $0,1,2,3$ with chords $02$ and $13$, attaching the old edges at
$0$ and $3$. Each replacement adds three vertices. The ports regain degree
three, the other two vertices already have degree three, and connectivity is
preserved. Every internal edge lies on a cycle. Every old cycle lifts to a
cycle by routing it between the poles at each replacement, proving the
bridgelessness assertion.

Describe a walk by its edge multiplicities. Its support is connected and all
degrees are even. Each of the two non-poles has degree at least two, so two
internal traversals could suffice only by doubling their mutual edge. That
would isolate them. Contract each diamond and discard its internal edges;
connectivity and even degrees persist and at least three traversals per
diamond disappear.

In the other direction keep all exterior multiplicities. At a replaced vertex
the two multiplicities have the same parity. If odd, add $0,1,2,3$; if even,
add $0,1,3,2,0$. Both choices connect the whole diamond and give even degrees
including the exterior edges. The four-cycle works also when **both** incident
edges are used a positive even number of times.

In both directions a connected even multigraph gives a closed spanning walk
by splicing circuits until all copies are used. Expanding consecutive legs of
a permutation along shortest paths preserves cost. Conversely, shortcutting
repeated visits never increases cost. This gives the inequalities for the
same visit-order optimum used above.
```

```{prf:lemma} Loss in the gap and strict separation
:label: lem-tsp-formulation-bounds-diamond-gap

For real $B>0$, $0\le N\le B$ and $g\ge0$, adding $3N/4$ to the baseline
retains at least four sevenths of the relative excess:

$$
 \frac47\frac{g}{B}\le \frac{g/B}{1+3N/(4B)},\qquad
 1+\frac47\frac{1421}{246104}=\frac{61729}{61526}.
$$

For every $1\le\rho<61729/61526$ there is $\delta>0$ such that for all
real $m>0$ and $2842J=27921m$, putting $N=8(J+m)$ and $D=2(J+m)$ gives

$$
 \rho(N+3D+\delta m)< N+3D+m/2-\delta m.
$$
```

```{prf:proof} of [](#lem-tsp-formulation-bounds-diamond-gap)
:nonumber:

The denominator is at most $7/4$. The identity follows by reducing the
fraction. For the last assertion $N+3D=(30763/203)m$. Take
$\delta=61729/61526-\rho$. Before the two errors, the margin is
$(30763/203)\delta m$; the errors cost $(1+\rho)\delta m<3\delta m$.
```

## Lean statements

```{literalinclude} ../../lean/Lemmata/TspBounds/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/tsp-formulation-bounds.md
```

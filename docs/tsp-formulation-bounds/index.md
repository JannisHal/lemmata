---
title: "Inapproximability of metric and graphic TSP: exponential LP and SDP lower bounds"
---

```{include} ../_generated/provenance/tsp-formulation-bounds.md
```

A tour can be encoded once and priced against many different distance matrices.
How small can a linear or semidefinite formulation be if its optimum must approximate
the cheapest tour for **every** one of those matrices?

We extend [](#thm-bounded-independence-lower-bounds-tsp) in three ways. For
integer metrics, a weighted construction charges a tour for traversing an edge
twice. For unweighted graphs, we build a family in which selected tours are
Hamiltonian cycles and their costs on other inputs record Hamming distances.
For binary metrics, we sharpen the count in Appendix C of
@pelleriti2026exponential by considering flips of entire intervals of switches.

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

## Main result

```{prf:theorem} Four exponential lower bounds
:label: thm-tsp-formulation-bounds-finite

There are $c>0$ and $N_0$ such that for every $N\ge N_0$ each of the following
classes contains a finite nonempty family $D$ with
$\operatorname{Requires}(D,c,a)$:

- symmetric integer metrics, at $a=1.022088$;
- symmetric $(1,2)$-metrics with at most four unit neighbors per city, at $a=1.008994$;
- full distances in connected bridgeless subcubic graphs, at $a=1.015855$;
- for even $N$, full distances in connected bridgeless cubic graphs, at $a=1.010570$.

The graphs are simple and unweighted. For each of the last two classes, all
witnesses are spanning subgraphs of one host of maximum degree at most four.
The endpoints of every host edge are at distance at most three in every witness.
```

```{prf:corollary} All visit orders and arbitrary variable spaces
:label: cor-tsp-formulation-bounds-orders

The four endpoints hold on the entire corresponding classes, allowing all
symmetric **real** metrics in the first case. Even if the variables range over
an arbitrary real vector space, the number of affine inequalities or the order
of the real positive semidefinite constraint is at least $e^{cN}$. The
formulation may impose free affine equations.
```

Larger families inherit the bound by restriction: reuse the same points and
keep only the objectives for the hard inputs. Thus the graphic lower bounds
also apply when bridges are allowed. The proofs below explain why the three
constructions give these numbers and why the finite families suffice.

## Computational hardness versus formulation size

The two bounds answer different questions. A lower bound on the size of a
common formulation does not imply NP-hardness at the same factor.

- **Computational threshold $r$.** For each fixed $1\le\alpha<r$, no
  polynomial-time algorithm guarantees an $\alpha$-approximation to the
  optimum tour unless $\mathrm{P}=\mathrm{NP}$. The exact fractions, not the
  rounded decimals, set the strict thresholds.
- **Common LP/SDP endpoint $a$.** For every $1\le\alpha\le a$, including
  the endpoint, the size lower bound is exponential and unconditional.
  The last column follows from [](#thm-tsp-formulation-bounds-finite).

| TSP family | Cited NP-hardness $r$ (strict) | Common LP/real SDP $a$ (inclusive) |
| --- | ---: | ---: |
| Symmetric metric | $96552/95131\approx1.014937$ | $1.022088$ |
| $(1,2)$, at most four unit neighbors | $403/402\approx1.002488$ | $1.008994$ |
| Graphic, maximum degree at most four | $30560/30357\approx1.006687$ | $1.015855$ |
| Graphic, subcubic | $247525/246104\approx1.005774$ | $1.015855$ |
| Graphic, cubic | $1153/1152\approx1.000868$ | $1.010570$ |

The first four computational thresholds are from the December 2026 manuscript
of @vule2026parity, Theorem 4.1 and Proposition G.1. The cubic threshold is
from @karpinski2015approximation, Theorem 5.4. The binary and degree-four
rows also apply without their degree restrictions. The graphic rows use full
shortest-path distances in connected **unweighted** graphs. The subcubic
formulation witnesses already suffice for the degree-four row. The degree-three
extension of the computational metric theorem uses **weighted** edges, not
cubic graphic distances.

For example, $68/67<96552/95131<1.01494$, so the metric hardness result
covers $68/67$ but not $1.01494$. The excess over one is about $1.48$ times
as large in the formulation result: $(1.022088-1)/(96552/95131-1)\approx1.48$.
This comparison does not rule out an algorithm that avoids common formulations.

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
construction of the manuscript, not a formulation lower bound. The manuscript’s
Lean development starts from a regular XOR promise. The hardness of that
promise and the polynomial running time for each fixed factor are external
to the Lean proofs.

## Full graph distances and Hamiltonian tours

```{prf:theorem} One host for all edge discounts
:label: thm-tsp-formulation-bounds-hamiltonian

For each sufficiently large $N$ there are a host $H$ of maximum degree at most
four, a finite nonempty family of connected bridgeless subcubic spanning
subgraphs $G_b$, and a finite nonempty list of tours. Each listed tour is a
Hamiltonian cycle in some $G_b$. Every edge of $H$ missing from $G_b$ has
endpoints at distance exactly three in $G_b$.

For $0<\theta\le1$, give the edges of $G_b$ price one and the remaining edges
of $H$ price $1+2\theta$. Use the resulting shortest-path metrics. A common LP
or real SDP needs size at least $e^{cN}$ for every
$1\le\alpha\le1+0.015855\theta$. For even $N$ there is also a cubic family
with endpoint $1+0.010570\theta$.

One $c>0$ works for both graph classes and all sufficiently large admissible
orders. The host, family and tours can be chosen before $\theta$. It suffices
that the formulation represent the listed tours exactly on every input. Its
guarantee on all feasible points is still relative to the minimum over **all**
tours.
```

The prices are applied to **edges before taking shortest paths**. In particular,
$\theta=1$ gives the full unweighted distances of $G_b$. Even at $\theta=1/2$,
when host edges cost one or two, arbitrary pairs of cities can cost more than
two. This is not a binary-metric result.

```{prf:proof} of [](#thm-tsp-formulation-bounds-hamiltonian)
:nonumber:

**What a walk pays.** Expand a tour at full distances into a closed spanning
walk. The odd-multiplicity edges form disjoint cycles, since every degree is
even and the graph is subcubic. If $i$ cities are uncovered and there are $s$
cycles, there are $N-i$ odd edges. Contracting the cycles leaves at least
$i+s-1$ connections, each used at least twice. Thus the length is at least
$N-2+i+2s$. A cycle confined to one part of the graph has a cost even if it
covers all the cities there.

**A row.** Start with three paths $0,1,2$; $3,4,5$; and $6,7,\ldots,11$.
Join the following pairs by disjoint paths called ties:

$$
  (0,7),\ (1,4),\ (2,9),\ (3,8),\ (5,10),\ (6,11).
$$

Use two internal cities per tie, or four with chords from the first to the
third and the second to the fourth in the cubic case. The row has $24$ or
$36$ cities. Its six path endpoints receive external wires. An input bit
swaps the tie attachments at $3$ and $5$, without moving the wires.

The six odd-wire bits form a mask. Parity determines the remaining edge bits
from six tie bits and the first edge on each path. The $2^9$ cases give a
lower bound $h$ on the charge from uncovered core cities, omitted ties and
cycles confined to the row. An omitted tie costs at least two through uncovered
cities or an internal cycle. Give impossible masks charge $40$. The clean masks
$(x,1-x,y,1-y,z,z)$ with $x\oplus y\oplus z=0$ cover the row using every tie,
without a closed component inside it. The passage through $(1,4)$ joins the
active contacts of the first two paths. Call this passage a turn. When $z=1$
a separate passage joins the contacts of the third path.

**Forcing a large total charge.** There are $\ell=10^7$ open layers of $n$
rows, each pairing the $3n$ path slots bijectively with list names. Wires follow
each list. For clean inputs, complement the incoming bit on the first two
kinds of slot and preserve it on the third. Eight more layers make the combined
number of slots of the first two kinds positive and even on each list, so the
bits agree at the wrap. Put $m=(\ell+8)n$.

At row $i$, use two independent fair bits $a_i,s_i$ to orient the three slots
by $(a_i,a_i,s_i)$, where a one reverses the order of the contacts. In the
row coordinates, swapping the attachments changes these bits to
$(a_i,a_i\oplus b_i,s_i)$. Thus choosing $b_i$ to be the XOR of the incoming
bits makes the mask clean. If $A$ is the row–list incidence matrix, propagating
one initial bit per list gives clean inputs $\psi(u)=e+Au$ over the binary
field, for a fixed phase $e$.

For hard inputs $\phi(v)=b_0+Av$, count all open wire patterns, leaving both
ends free. Give a pattern weight $t^{\sum h}$, with $t=32/125$. Averaging over
the base string $b_0$, row orientations and random layer bijections bounds
the expected sum at each $v$ by

$$
  2^{6n}(3n+1)^{3\ell}\lambda^{\ell n},\qquad \lambda=119079/200000.
$$

Here the one-row estimate sums the mask weights against nonnegative unit
vectors for incoming and outgoing bits. Grouping strings by their numbers
of ones costs at most $(3n+1)^3$ per layer. The exact inequality
$2\lambda^{50000}<t^{19027}$ leaves a factor $2^{200n}$ to absorb the
polynomial and the $2^{3n}$ choices of $v$. A pattern of charge at most
$3805400n$ would contribute at least $t^{3805400n}$. The layout can therefore
be chosen so every open pattern on every hard input exceeds that charge,
while both input maps are uniform on sets of up to $2d$ coordinates for
$d$ linear in $n$.

**Joining cycles.** Mark one turn on each clean cycle. A cycle without a turn
would follow the third kind of slot all the way around one list, but every list
also has slots of the first two kinds. Between turns the cycle follows a single
list. Thus $j$ turns involve at most $j$ lists, and distinct cycles use disjoint
sets of turning rows.
The same layout bounds the number of small sets of this kind. With a fixed
large cutoff $K$, the marked set $J$ thus has size at most $2m/K\le n$.
Partition the clean tours by $J$. Within a class, cyclically reconnect the
marked ties to form one Hamiltonian cycle, using the same reconnection for
all inputs. The union of the possible attachments gives the host.

A cut of size at most one cannot separate $3$ from $5$: they have two
edge-disjoint paths. Swapping the attachments consequently preserves the size
of any such cut. A Hamiltonian member of the family rules out a nontrivial cut
of this size. Each missing attachment has a three-edge detour through $3,4,5$
and no shorter replacement. Padding one tie with the remaining cities covers
every sufficiently large admissible $N$; in the cubic case match the two equal
halves of its interior. Thus $N/m$ is at most $24.000001$ or $36.000001$.

**From charges to a common host.** Dropping the local charges at marked rows
loses at most $40n$. The walk inequality gives cost greater than
$N-2+3805400n-40n$, hence at least $N+0.38053m$ on hard inputs. The number
$40$ bounds a row charge, not a distance. Each host edge has price equal to
the convex combination of its distances in $H$ and $G_b$ with weights
$1-\theta,\theta$. By the triangle inequality the same combination lower
bounds all pair distances. The hard cost is therefore at least
$N+0.38053\theta m$. On a selected tour both moving attachments are used, so
its exact cost is $N+4\theta d_{\mathrm H}(b,\psi(u))$, where $d_{\mathrm H}$
is Hamming distance.

For $\eta=10^{-6}$ and the respective $\kappa=0.015855,0.010570$,

$$
 (1+\theta\kappa)(N+4\theta m\eta)\le N+0.38053\theta m.
$$

Subtract $N$ from each hard objective, divide by $4\theta m$ and subtract
$\eta$. The resulting affine function is nonnegative throughout the feasible
region. On the selected points it equals $d_{\mathrm H}(\phi(v),\psi(u))/m-\eta$,
independently of $\theta$. Apply the bounded-independence signed test to this
matrix **before** choosing the class. By linearity one class carries at least
the average obstruction: extend each class by zero on the other columns and
sum. For $q$ classes this forces $108(r+1)^2\ge\eta e^{g d}/q$ for LP size or
real SDP order $r$, with $g>0$ fixed. The number of possible marked sets is at
most $\sum_{j\le2m/K}\binom mj$. Choosing $K$ large makes this at most
$e^{g d/2}$. The chosen class thus has one fixed host and an exponential lower
bound simultaneously at all the indicated prices.
```

## Binary metrics and common distance caps

```{prf:theorem} Sparse binary metrics
:label: thm-tsp-formulation-bounds-sparse

There are $c>0$ and $N_0$ such that for every $N\ge N_0$,
$\operatorname{Requires}(D,c,1.008994)$ holds for all symmetric metrics on $N$
cities with off-diagonal distances in $\{1,2\}$ and at most four neighbors at
distance one per city, taken as a single family $D$.
```

The next two bounds use the paired construction, not the Hamiltonian one.
Their smaller factors buy a different guarantee: they survive truncating
**all pairs** of distances, not just changing prices on host edges.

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

### Counting minimum-score assignments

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

### From the count to formulations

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
diagonal to zero does not change any tour price. Restricting a formulation for
all $(1,2)$-metrics to this sparse family gives the same $1.008994$ bound.
The larger $1.022088$ bound for general metrics uses the weighted construction
below.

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

## Integer metrics and the four bounds

```{prf:proof} of [](#thm-tsp-formulation-bounds-finite) and [](#cor-tsp-formulation-bounds-orders)
:nonumber:

For the graphic cases use [](#thm-tsp-formulation-bounds-hamiltonian) with
$\theta=1$. The sparse case follows from [](#thm-tsp-formulation-bounds-sparse).
It remains to obtain the larger factor for general metrics.

**Weighted switches.** Use two copies of $h=9\ell n$ switches, where
$\ell=10^6$. Each is a six-cycle on $0,\ldots,5$ with lengths
$7,7,15,7,7,15$ in order. Its left arm is $0,1,2$ and its right arm is
$5,4,3$. A twist interchanges the right endpoints $3,5$ of the two long
edges. Exterior links have length $30$. A clean passage uses the four short
edges and one long edge. Including half of each of two exterior links, it
costs $43+30=73$.

For each of three colors, make $n$ lists of $\ell$ blocks, each block a hub
and two leaves. Join successive hubs through their upper ports $0,5$ and
connect the loose ends to the second copy. Each lower hub port joins port $0$
of a different leaf. Each leaf supplies one single port ($2$) and a pair of
ports ($5,3$) to triangle rows, one port per color in each triangle. Within
a block index the pairs link six successive layers cyclically. The two copies use identical twists. Shortest
paths give integer metrics on $12h$ cities before padding.

**Charging an arbitrary tour.** Expand it into a spanning walk. Read the parity
of the total exterior multiplicity at each port. Each switch has even cut size.
If the total on each side is odd, compare the XOR of the two upper port bits
with the twist. Charge an extra $14$ if they disagree and zero if they agree.
For even sides charge $15$, except that an all-even hub is charged $43$.
The walk pays at least $73$ per switch plus these charges.

The exception is important. Splitting exterior costs equally between endpoints
pays the bill directly using the vertex degrees and the cuts around the switch,
the two arms and the four adjacent pairs on the arms, except possibly at an
all-even hub with exterior multiplicity two. Each hub port has
only one exterior edge. Thus there is **one edge used twice**. Removing that
hub and both traversals keeps the remaining support connected and preserves
all remaining parities. It frees at least $88+30=118$, enough to pay $73+43$.
Induct on the remaining switches. This step would fail at a leaf: a triangle
port may have two distinct neighbors.

**Counting the expensive inputs.** Fix the exterior readings and sum over
twists with weight $z^{\text{extra charge}}$, $z=21/26$. The two upper port
bits index a two-by-two matrix. For unit lower-port vectors, its Frobenius
norm is at most $1.11183$ for a hub and $1.13152$ for a leaf. Multiplication
along a list therefore contributes at most $2P^\ell$ for
$P=1.11183\cdot1.13152^2$. Shuffle the lists independently within each layer
and color. At a triangle the third reading is the XOR of the first two.
Grouping strings by weight and applying Cauchy–Schwarz bounds the expected
sum over all twists and valid readings of one copy by

$$
 (n+1)^{27\ell} 2^{3n+3\ell n} P^{3\ell n}.
$$

The exact comparison $P^{100000}<2^{199998} z^{3\cdot161245}$ leaves room for
a union bound over $2^{3n}$ translations of a random base twist. Indeed, divide
the displayed bound by $2^h z^{14512050n}$ and multiply by $2^{3n}$: the result
is at most $(n+1)^{27\ell}2^{-54n}$. Thus one can force extra charge above
$14512050n$ on each copy for every hard input. Every tour then costs at least
$2\cdot73h+2\cdot14512050n=1343024100n$.

**Clean inputs and locality.** Give the upper links of a hub bits $u,u'$ and
set its twist to $u\oplus u'$. At the leaf attached on the $u$ side, the link
to the hub has bit $1-u$. Give its three triangle ports bits $(u,v,1-v)$ for
a fresh bit $v$, and set its twist to $(1-u)\oplus v$. Do the same on the
$u'$ side. Require the bits on each triangle to sum to zero modulo two:
then either no edge is needed or one edge joins the two active ports.

The same choice of wiring is connected and admits such clean passages. Both
the hard and the clean twist strings are uniform on every set of up to $2d$
coordinates for $d$ linear in $n$. On the hard side use a separate binary
matrix with three ones per row. On the clean side, a parity of $w$ twists
that is fixed by the row equations would be a combination of at most
$72\ell^2w$ such equations: membership propagates around the six layers via
the paired ports and across blocks via the shared single bits. Toggling one
whole list now gives a dependence among this many incidence rows. The layout
excludes such a dependence for $w\le2d$. Expanding the parity indicators gives
nonemptiness and the asserted uniformity.

The clean edges give at most $4n$ cycles. At most $3n$ meet both copies;
each remaining cycle projects to a set of triangle rows using at most as many
lists as rows, and the layout bounds the number of disjoint such sets. Merge
cycles by swapping successors along edges joining distinct cycles. Each merge
costs at most $60$ on the clean input. Processing the edges in nine matchings
keeps each leg at most $1500$ on **every** twist: a displaced edge has a
replacement within its switch of cost at most $150$. Thus the price of a leg
depends on only a bounded neighborhood. Up to $n$ extra cities at distance one
from a fixed city suffice for padding every sufficiently large order. They add
two each to the selected cost and can be projected away for the lower bound.

The selected cost on its clean input is at most $1314000300n$. The hard cost
is at least $1.022088\cdot1314000400n$. Using $200000000000n$ to normalize
both the selected costs and the sum of the local oscillations, this strict
separation gives the exponential bound by
[](#thm-bounded-independence-lower-bounds-selected).

**Common quantifiers.** In each construction the selected successors can be
listed by conjugating the cyclic shift, independently of prices. Translate
the free affine subspace by one encoded order. The exact minimum over listings
is attained, so it supplies a genuine tour for the guarantee at every feasible
point. This proves the bounds in arbitrary real variable spaces. Taking the
infimum over the finite-dimensional formulations gives the two archive
complexities. The twist and graph families are finite and nonempty. The sparse
binary family is determined by its unit pairs and includes the all-two
off-diagonal metric. Enumerating the inputs changes only the indexing of the
objectives. Finally take the smallest exponent and largest order threshold.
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

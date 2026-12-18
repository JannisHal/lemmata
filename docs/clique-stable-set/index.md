---
title: Nearly logarithmic communication for clique versus stable set
numbering:
  headings: false
  equations: false
---

```{include} ../_generated/provenance/clique-stable-set.md
```

:::{note}
This entry formalizes the main results of the accompanying manuscript *Nearly Logarithmic
Communication for Clique versus Stable Set on Perfect Graphs* by Nico Pelleriti and
Sebastian Pokutta. It covers deterministic communication, polynomial clique–stable-set
separation and exact extended formulations for perfect graphs. Result numbers follow
the manuscript. We will submit the manuscript to arXiv shortly and add its identifier
here once it is available.
:::

## Main results

Alice holds a clique $K$ and Bob a stable set $S$ in a public perfect graph $G$
on $n\ge 2$ vertices. They want to know whether $K\cap S$ is empty.
All logarithms are base two. Let $L=1+\lfloor\log n\rfloor$ and
$J=1+\lfloor\log L\rfloor$. For large $n$, $L\approx\log n$ and
$J\approx\log\log n$.

1. **[Deterministic communication](#thm-clique-stable-set-numerical).**
   Alice and Bob can decide disjointness with at most $B=2^{18}LJ^2$ bits,
   roughly $2^{18}\log n\,(\log\log n)^2$ for large $n$.
2. **[Polynomial separation](#thm-clique-stable-set-separator).**
   One family of at most $n^{13}$ (graph) cuts separates every disjoint pair.
   A certificate of disjointness therefore takes at most $\lceil 13\log_2 n\rceil$ bits.
3. **[Exact extended formulations](#thm-clique-stable-set-deterministic).**
   The protocol gives an exact formulation of the stable-set polytope with
   at most $n+2^B=n+2^{2^{18}LJ^2}$ inequalities. To leading order in the
   exponent, this is roughly $n^{2^{18}(\log\log n)^2}$. An exact formulation
   can be constructed deterministically in $n^{O((\log\log n)^2)}$ time.

We specify a graph cut by one side $C\subseteq V(G)$. It separates $(K,S)$ if
$K\subseteq C$ and $S\cap C=\varnothing$.
Given its index, Alice checks containment and Bob checks disjointness. Several cuts
can certify the same pair. In a deterministic protocol each pair reaches just one
leaf. The leaf rectangles [give the size bound](#thm-clique-stable-set-projection)
because they partition the disjoint pairs. The cut rectangles can
[overlap](#sec-clique-stable-set-overlap). Whether polynomially many inequalities
suffice for every perfect graph remains open.

## Preliminaries

A clique and a stable set have at most one common vertex, since two would
have to be both adjacent and nonadjacent. Each player knows only their own
input, the public graph and the transcript so far. We count the maximum
number of bits sent. Local computation is free.

On any graph the protocol of @yannakakis1991expressing uses $O(\log^2 n)$ bits.
One player names a vertex, the other checks membership and a negative reply
leaves at most half the candidates. On perfect graphs we postpone vertex names
until the final tests and use only $O(\log\log n)$ of them.

```{prf:definition} Perfect graph
:label: def-clique-stable-set-perfect
:nonumber:

A graph is perfect if, for every natural number $k$, each induced subgraph with no clique
larger than $k$ admits a proper coloring with at most $k$ colors.
```

Explicitly,
$L=1+\lfloor\log_2 n\rfloor$ for $n>0$, $L=1$ for $n=0$, and $J=1+\lfloor\log_2 L\rfloor$.
We use the archive's [stable-set polytope](#def-exponential-lower-bounds-polytopes-stab)
$\operatorname{STAB}(G)$ and [extension complexity](#def-extended-formulations-core-xc)
$\operatorname{xc}$. The latter counts inequalities in a linear system projecting
onto the polytope. Equations are free.

```{prf:theorem} Nearly logarithmic communication on perfect graphs
:label: thm-clique-stable-set-numerical
:enumerator: 1.1

On every perfect graph $G$, Alice and Bob can decide deterministically whether
$K\cap S=\varnothing$ using at most $B=2^{18}LJ^2$ bits. The clique inequalities
admit a lift with at most $n+2^B$ inequalities. In particular,
$$
\operatorname{xc}(\operatorname{STAB}(G))\le n+2^{2^{18}LJ^2}.
$$
```

A family of cuts separating all disjoint pairs is a *clique–stable-set separator*.
The question of a polynomial bound on perfect graphs goes back to
@yannakakis1991expressing. @bousquet2014clique studied the problem for several
graph classes. @lagoutte2016clique proved a quadratic bound for perfect graphs
without balanced skew partitions.

```{prf:theorem} Polynomial clique–stable-set separation
:label: thm-clique-stable-set-separator
:enumerator: 1.2

Every perfect graph $G$ on $n\ge 2$ vertices admits a family $\mathcal C$ of at
most $n^{13}$ graph cuts such that for every disjoint clique $K$ and stable set $S$,
some $C\in\mathcal C$ satisfies $K\subseteq C$ and $S\cap C=\varnothing$.
Either input may be empty.
```

The certificate length is optimal up to a constant factor. In a clique $Q$,
the pairs $(Q\setminus\{v\},\{v\})$ need different cuts for different $v\in Q$.
For a stable set $Q$ exchange the roles of the two inputs. A perfect graph has
a clique or stable set of size at least $\sqrt n$, by coloring with the clique
number of colors. The [proof of the separator bound](#sec-clique-stable-set-separators)
uses a distribution on whole pairs.

## Lists of sparse sets

Start at the last message. A public stable set meets Alice's clique in at most one
vertex. Alice sends its name, or $\bot$ if there is none. Bob checks the name against
$S$. For a public clique the roles reverse. Two short lists of such sets covering
the remaining candidates would suffice.

```{figure} ./images/final-test.svg
:name: fig-clique-stable-set-final
:alt: On the path 1–2–3–4, Alice tests the endpoints and names 1. Bob replies no. Bob tests the middle edge and names 2. Alice replies yes.
:width: 100%

The two sets cover a four-vertex path. The labels under the vertices say who
tests each set. Here the second test finds the common vertex.
```

Alice owns $G$ and Bob owns $\overline G$. In either graph $F$ let $K_F$ be the
owner's input and $S_F$ the other input. The owner always holds a clique of $F$ and
tests sets stable in $F$. Both graphs are perfect [@lovasz1972normal].

The intermediate lists may miss vertices and their sets may contain edges. A call
starts with candidates $V$, nonnegative rational weights $w$ and $W=w(V)$. For $W>0$
write $\mu(A)=w(A)/W$ for the mass of $A$. Write $N_F(v)$ for the neighbors
of $v$ in $F$. Two disjoint sets are anticomplete if no edge joins them.

```{prf:definition} Sparse sets
:label: def-clique-stable-set-sparse
:enumerator: 3.1

A set $T\subseteq V$ is $p$-sparse in $F$ if $w(N_F(v)\cap T)\le pW$ for every $v\in T$.
The threshold uses the weight of all candidates at the start of the call.
```

Each occurrence on a list divides the weight by $2^a$. An uncovered vertex keeps
its full weight, so the discounted total bounds the weight left uncovered. A small
reserve $R$ will get lists of its own.

```{prf:definition} A stage with a reserve
:label: def-clique-stable-set-stage
:enumerator: 3.2

A stage of cost $c$ exchanges at most $c$ bits. It returns disjoint public sets
$U,R\subseteq V$ of active and reserved candidates, with $K\cap S\cap V\subseteq U\cup R$,
and two lists of subsets of $U$. The reserve has size at
most $r$, each list has length at most $m$, and each set is $2^{-e}$-sparse. With
$f(v)$ counting occurrences across both lists, including repetitions, require
$$
\sum_{v\in U} w(v)2^{-af(v)}\le 2^{-t}W.
$$
When $W=0$ the stage keeps $U=V$ and returns empty lists and an empty reserve.
```

```{prf:lemma} From intermediate to final lists
:label: lem-clique-stable-set-finish
:enumerator: 3.3

Start with unit weights on $|V|<2^\ell$ candidates and take $t,e\ge\ell\ge1$.
The lists cover $U$, and their sets are stable in the corresponding graphs.
In at most $2m(\ell+2)$ bits the players can find the common vertex in $U$ or certify that there is none.
```

Indeed, an uncovered vertex would contribute one to a sum strictly below one.
An edge in a listed set would give an endpoint neighbor weight at least one.
This is the reason for requiring both progress $t$ and sparsity exponent $e$
to reach $\ell$.

## Building the lists

**Protocol 1.** Build the main lists with unit weights. Build one more pair on the
entire reserve, again at unit weights. Apply [](#lem-clique-stable-set-finish) to
each pair. A reserve vertex can be named by its rank in the reserve.

For $J\le27$ the $L(L+2)$ bits of halving already fit the budget. For $J\ge28$ the
main call runs to depth $d$. Level zero makes progress $u$. Each higher level
runs two calls of the preceding level. Two calls give progress $2t_i$ before
losses. Halve the occurrence counts and double the discount exponent. A vertex
on only one player's list loses at most $a_i$ to rounding if its request is met.
The weight floor and the exceptional vertices cost one further bit of progress. Thus
$$
a_{i+1}=2a_i,\qquad t_{i+1}=2t_i-a_i-1.
$$
After division by $2^{i+1}$ each rounding loss is $1/2$. This gives the term
$d/2$ in $u$. Choose $d$ largest with $J2^d\le4L$ and put
$u=\lceil L/2^d+d/2+1\rceil$, $m=1024u$ and $b=\lceil\log_2 m\rceil$.

| Parameter | Meaning | Value |
| --- | --- | --- |
| $m$ | Sets per list | $1024u$ |
| $a_i$ | Discount exponent | $2^i$ |
| $t_i$ | Progress | $(u-1-i/2)2^i+1$ |
| $e_i$ | Sparsity exponent | $8t_i+9b+40$ |
| $r_i$ | Maximum reserve size | $4m^2(2^i-1)$ |
| $k_i$ | Intermediate exponent for the next merge | $2t_i+b+5$ |

### Starting a list

A perfect graph and its complement have no induced odd cycle of length at least
five. Such a cycle has clique number two and needs three colors. We use this first
to lower the degree bound of a set $T$ by a single message.

```{prf:lemma} Indexing high-degree vertices
:label: lem-clique-stable-set-high
:enumerator: 4.1

Suppose $F$ has no induced odd cycle of length at least five and $T$ is $p$-sparse.
Use masses relative to $W>0$. Let $H_T$ consist of the vertices of $T$ with neighbor
mass in $T$ greater than $2^{-e}$ and let $\gamma_T$ be their largest mass, or zero
if $H_T$ is empty. For positive integers $e,k$ with $2^{-e},2^{1-k}\le p$, put
$$
\begin{aligned}
H(e,k)&=7e+7\lceil\log(k+1)\rceil\\
&\quad+3k+3.
\end{aligned}
$$
There is a family of at most $2^{H(e,k)}$ subsets of $H_T$, each of mass at most
$10p+2^{-k}+\gamma_T\le12p$. For each clique $C$ some member contains $C\cap H_T$.
```

The owner sends the index of a member containing $K_F\cap H_T$. Remove all of
$H_T$ from the listed set. Only the vertices of $H_T$ **outside** the indicated
member can be ruled out as candidates by this message. Call this step sparsifying $T$.

```{prf:lemma} A weighted cut in polynomial time
:label: lem-clique-stable-set-cut
:enumerator: 4.2

Given a graph with no induced five-cycle and a rational probability measure,
one program finds in $G$ or its complement either two anticomplete sets each of
mass at least $2^{-21}$ or a set $T$ of mass at least $2^{-8}$ with internal
neighbor masses at most $w(T)/16$. In the second case $T$ is a singleton or
every vertex of $T$ has mass below $2^{-21}$. The cost is polynomial in the
input size.
```

**Protocol 2.** Start with empty lists and occurrence counts $f(v)=0$. Use the
working weights $w_*(v)=w(v)\max\{2^{-f(v)},2^{-u-20}\}$. While their sum on
the survivors exceeds $2^{-u}W$, normalize them and apply [](#lem-clique-stable-set-cut).

- For an anticomplete pair $A,B$ in $F$, the owner sends whether $K_F$ misses
  $A$. Delete $A$ if so and $B$ otherwise. A clique cannot meet both.
- For a set $T$, sparsify at $(e_0+u+20,20)$ in the working weights. Append the
  remaining set and increment the counts of its vertices.

A pair costs a bit but no list position. A sparse set costs an index and a position.
Its larger mass pays for the smaller bound on the number of positions.

```{prf:lemma} The initial lists
:label: lem-clique-stable-set-initial
:enumerator: 4.3

For $u\ge1$, put $m=1024u$ and $b=\lceil\log m\rceil$. On a perfect graph,
Protocol 2 implements a stage with parameters $(m,a,t,e)=(m,1,u,8u+9b+40)$,
empty reserve and cost at most
$$
\begin{aligned}
Q_0(u)&=2^{21}u\\
&\quad +m(63u+63b+518).
\end{aligned}
$$
```

### Combining two calls

Taking unions in pairs would restore the length $m$, but the union of two
sparse sets can have high degrees. Instead count occurrences.

```{prf:definition} Requested occurrences
:label: def-clique-stable-set-demand
:nonumber:

If $v$ occurs $j$ times in one player's two lists, its request on that side is
$d_v=\lfloor j/2\rfloor$. Repeated copies of a set count separately.
```

```{figure} ./images/multiplicity.svg
:name: fig-clique-stable-set-multiplicity
:alt: Alice has four positions in each call. Vertex v occurs five times and z four times. Each requests two of the four new positions.
:width: 100%

Both vertices occur only on Alice's lists. The exponent for $v$ falls from
$5a_i$ to $4a_i$, while the exponent for $z$ stays at $4a_i$.
```

A vertex on both players' lists is **mixed**. With three occurrences on Alice's
side and one on Bob's it would lose $2a_i$ to two roundings. Let $P$ consist of
the first vertex in the public order of each nonempty intersection of an Alice set
with a Bob set. Put these representatives in the reserve. Every other vertex of an intersection is a neighbor of its
representative in $G$ or in $\overline G$. Thus the two degree bounds control
the mass of the remaining mixed vertices, even if the representative itself is heavy.

```{prf:lemma} Reassigning occurrences
:label: lem-clique-stable-set-requests
:enumerator: 4.4

Let $F[Y]$ be perfect and normalize by the starting mass $W>0$. For $m,k\ge1$,
$b=\lceil\log m\rceil$ and $e\ge4k+5b+20$, take at most $2m$ subsets of $Y$,
each $5\cdot2^{-e}$-sparse. There are $m$ new sets, each $2^{-k}$-sparse.
Outside mass at most $2^{-k}$, a vertex of multiplicity $j$ occurs in at least
$\lfloor j/2\rfloor$ new sets.
```

**Protocol 3.** Run level $i$ once. On its active survivors run it again with
$w'(v)=w(v)\max\{2^{-a_i f_1(v)},2^{-t_i-2}\}$, where $f_1$ counts the first
call's occurrences. Keep both reserves. Concatenate each player's lists on the
survivors and put the representatives aside. Return to the starting weights.
Apply [](#lem-clique-stable-set-requests) on the unmixed vertices $Y$ with
$k=k_i$. Sparsify each new set at $(e_{i+1},k_i+2)$. Mixed vertices outside
the reserve stay active with no promised discount.

```{prf:lemma} Two calls at the same list length
:label: lem-clique-stable-set-reserve-merge
:enumerator: 4.5

Suppose a level-$i$ call implements a stage with parameters
$(m,a_i,t_i,e_i)$ and reserve bound $r_i$ at cost $Q_i$. For $i<d$, Protocol 3
implements a stage with parameters $(m,a_{i+1},t_{i+1},e_{i+1})$, reserve bound
$r_{i+1}=2r_i+4m^2$ and cost at most
$$
Q_{i+1}=2Q_i+2mH(e_{i+1},k_i+2).
$$
```

```{prf:proof} of [](#lem-clique-stable-set-reserve-merge)
:nonumber:

**Two calls.** Abbreviate $a_i,t_i,e_i,k_i$ by $a,t,e,k$ and let $X$ be
the second call's active set. Write $f_2$ for the second count and $W'$
for the weight entering that call. The second weight floor gives $W'\le(5/4)2^{-t}W$. With $f=f_1+f_2$ on $X$,
$$
\begin{aligned}
\sum_{v\in X}w(v)2^{-af(v)}
&\le 2^{-t}W'\\
&\le\tfrac54\,2^{-2t}W.
\end{aligned}
$$
Also $w\le2^{t+2}w'$, so every old set is $\eta$-sparse for the starting
weights, where $\eta=5\cdot2^{-e}$.

**The reserve.** For an intersection $I=A\cap B$ with representative $z$,
each other vertex lies in $N_G(z)\cap A$ or $N_{\overline G}(z)\cap B$.
Thus $\mu(I\setminus\{z\})\le2\eta$. There are
at most $4m^2$ intersections, so the mixed vertices outside $P$ have mass at
most $8m^2\eta$. The new reserve has size at most $2r_i+4m^2$.

**One rounding.** The equality $e=4k+5b+20$ allows the reassignment. Count
in full the remaining mixed vertices, both sets of unmet requests and the
$2m$ indicated covers. Their combined mass is at most
$$
8m^2\eta+(2+24m)2^{-k}\le2^{-2t}.
$$
Every other survivor has new count $f'(v)$ with $2f'(v)\ge f(v)-1$. Thus
the final discounted fraction is at most
$(\tfrac54\,2^a+1)2^{-2t}\le2^{-(2t-a-1)}$. Only the $2m$ indices add
messages to the two calls.
```

Put $\lambda=L/2^d$. Then $J/4\le\lambda<J/2$, $t_d,e_d\ge L$ and
$r_d<2^{3J}$. One level-zero call with $u_R=3J$ therefore finishes the reserve.
Summing the recurrence including that call and the final tests gives, for
$y=\lambda/J$ and total cost $Q$,
$$
\frac{Q}{LJ^2}\le 1024(y+0.52)(120+48/y).
$$
The right side is convex and below $2^{18}$ at both endpoints of $[1/4,1/2]$.
One factor $J$ pays for list length and one for the number of levels.

The original asymptotic proof in `Multi` bounds discounts by the number of
available list positions. It has no reserve and allows one rounding loss
on each side. Its recursive step is included for comparison.

```{prf:lemma} An alternative merge without a reserve
:label: lem-clique-stable-set-merge
:nonumber:

Let $G$ be perfect. For nonnegative integer parameters assume
$k\ge8$, $m\le k$, $am\le4k$, $t\le3k$, $t'+2a+1\le2t$ and $e'\ge8k$.
If a stage with parameters $(m,a,t,e=256k)$ costs at most $T$ bits, then a stage with
$(m,2a,t',e')$ costs at most $2T+46me'$ bits.
```

## Try a transcript

Choose **Match**, **Disjoint** or **Restart a run**, or select the two inputs
yourself. **Next** advances one message or public computation. The reader sees
both inputs, each player only one.

```{anywidget} ./widgets/protocol.mjs
:css: ./widgets/protocol.css
{}
```

The six-vertex example uses two batched deletion tests from Protocol 4 below.
The two supplied lists per player admit a stable set and a clique meeting
the requests and covering all survivors. The players can go straight to testing. In Protocol 3 the mixed intersections are handled first.

## Reassigning occurrences by multicoloring

View the $m$ new positions as colors. A vertex needing $d_v$ positions must
receive $d_v$ colors. For stable color classes a clique can have total request
at most $m$. In a perfect graph this suffices. Replace each vertex by a clique
of $d_v$ copies and color the resulting perfect graph [@lovasz1972normal].

The old sets are only sparse. Mark every edge with both ends in an old set.
On a clique with no marked edge each of the $2m$ old positions contributes
at most one occurrence, so the sum of the requests is at most $m$.
Deleting the marked edges could destroy perfection. Instead multicolor an
induced sample that contains no marked edge.

```{prf:lemma} Multicoloring a sample
:label: lem-clique-stable-set-multicolor
:enumerator: 5.1

Suppose $F[X]$ is perfect. Mark edges so that at every vertex the marked neighbors
have mass at most $\eta$, using a probability measure on $V\supseteq X$. Give
each vertex a nonnegative integer request $d_v$. Suppose every clique in $X$
with no marked edge has total request at most $m\ge1$. For $D\ge2$ an integer put
$r=mD$ and $M=4D((m+1)r+1)$. If $M^2\eta\le1/4$, there are $m$ subsets of $X$,
each $1/D$-sparse, meeting the requests except on mass at most $1/D$.
```

The probability of a marked pair is at most $M^2\eta$. To extend the colors
to all of $X$, start with $m$ copies of $X$. Retain in each copy only vertices
of internal neighbor mass at most $1/D$ for the output. If a sampled vertex
has too few retained colors, pick an assigned color where it is still of high
degree and delete its neighbors from that copy. Stability preserves the
assigned colors. The branching argument of @alon2002testing, adapted to
multiple colors, bounds the probability that any unfinished branch remains
by $1/4$. Thus a trial succeeds with probability at least $1/2$.

For [](#lem-clique-stable-set-requests) take $D=2^k$ and $\eta=10m2^{-e}$.
Then $M^2\eta\le1440m^5 2^{4k-e}<1/4$. The players take the first successful
lists in a public order. Only the existence argument uses randomness.

## A short index for the high-degree vertices

Greedily choose centers in $T$ whose neighborhoods cover $H_T$. Double
counting gives a center covering at least a $2^{-e}$ fraction of the
remaining mass. After $k2^e$ choices at most $2^{-k}$ remains. If a center
$a$ sees a clique vertex $x$, every other center seeing a vertex $y$ of that
clique is within three steps of $a$, via $x$ and $y$.

```{prf:lemma} Covering a clique at one level
:label: lem-clique-stable-set-level
:enumerator: 5.2

In a graph of total mass at most one with no induced odd cycle of length at least
five, take a nonempty connected set $D$ and $s$ distinct anchors outside $D$, each adjacent to
$D$. Let $U$ be disjoint from $D$ and the anchors, anticomplete to $D$, with each
vertex adjacent to an anchor. For every integer $Q>0$, a family of at most
$(s+1)^2(Q+2)$ subsets of $U$ covers every clique of $U$ in a single member.
Each member is a union of at most three sets, each contained in a neighborhood
or of mass at most $2/Q$.
```

In the application $D$ consists of the earlier levels on shortest paths from
the root $a$, and the anchors are the path vertices at the next level. The
root neighborhood has mass at most $p$, the three levels at most $3p$
each. Adding the uncovered mass and possibly the root gives the bound
$10p+2^{-k}+\gamma_T$ of [](#lem-clique-stable-set-high).

```{figure} ./images/parity.svg
:name: fig-clique-stable-set-parity
:alt: An edge and an induced two-edge detour close the same path through the core. One cycle would have odd length at least five.
:width: 100%

The two ways of closing the dashed path force opposite parities for its
length $t$. This permits the public grouping used in [](#lem-clique-stable-set-level).
```

The obstruction in Appendix A is parity. Two anchors can be joined through
the connected core by a shortest path of length $t$. A crossing edge in
$U$ and an induced two-edge detour would close it to induced cycles of
lengths $t+3$ and $t+4$. One would be odd and of length at least five.

## From bits to inequalities

Following @yannakakis1991expressing, we turn the disjointness protocol into
an extended formulation by factoring the slacks of the clique inequalities.
Write $x(K)=\sum_{v\in K}x_v$ and $\chi^S$ for the incidence vector of a stable
set $S$. At $\chi^S$ the slack of the clique inequality $x(K)\le1$ is
$1-|K\cap S|$, exactly the bit indicating disjointness.

```{prf:lemma} Sufficiency of the clique inequalities
:label: lem-clique-stable-set-hull
:nonumber:

If $G$ is perfect, $x\ge0$, and $x(K)\le1$ for every clique $K$, then $x\in\operatorname{STAB}(G)$.
```

```{prf:lemma} From bits to inequalities
:label: thm-clique-stable-set-projection
:enumerator: 6.1

For a perfect graph $G$, any deterministic $b$-bit protocol for the game gives
$\operatorname{xc}(\operatorname{STAB}(G))\le n+2^b$.
```

```{prf:proof} of [](#thm-clique-stable-set-projection)
:nonumber:

Once the preceding transcript is fixed, each message constrains only the
sender's input. Each disjoint leaf therefore corresponds to a rectangle
$\mathcal K_i\times\mathcal S_i$. These rectangles partition the disjoint
pairs and there are at most $2^b$ of them. The sum of their indicators
on $(K,S)$ is exactly $1-|K\cap S|$.
Use one variable $z_i$ per rectangle. Impose $x,z\ge0$ and, for every clique $K$,
$$
x(K)+\sum_{i:K\in\mathcal K_i}z_i=1.
$$
For $x=\chi^S$ take $z_i=\mathbf1[S\in\mathcal S_i]$. By convexity the
projection contains the stable-set polytope. Conversely, $z\ge0$ implies
all the clique inequalities, so the [clique description](#lem-clique-stable-set-hull)
gives the reverse inclusion.
```

For $n\ge2$ we have $L\le2\log_2 n$. Taking $C=2A+2$ when the communication
coefficient is $A$ absorbs both the extra $n$ inequalities and rounding.

```{prf:theorem} A single constant for communication and extension complexity
:label: thm-clique-stable-set-near
:nonumber:

There is a single integer $C$ such that for every perfect graph $G$ the players can decide
disjointness deterministically with at most $CLJ^2$ bits, and
$$
\begin{aligned}
\operatorname{xc}(\operatorname{STAB}(G)) &\le n+2^{CLJ^2},\\
\operatorname{xc}(\operatorname{STAB}(G)) &\le n^{CJ^2}\quad(n\ge2).
\end{aligned}
$$
```

## Generating the formulation

There is one equation per clique in the rectangle formulation. To write down a
small system, we follow @aprile2020extended and branch on messages, putting
local constraints at the nodes of the protocol tree.

```{prf:theorem} Generating the formulation in expected time
:label: thm-clique-stable-set-expectation
:enumerator: 6.2

For a perfect graph on $n\ge2$ vertices, one can generate an exact extended
formulation of $\operatorname{STAB}(G)$ with at most $n+2^B$ inequalities
in expected time $2^{O(LJ^2)}$, where $B=2^{18}LJ^2$.
```

At a disjoint leaf mark each vertex by a player whose own messages exclude it.
Moving a vertex to the reserve gives it no mark. The extra call and the final
tests handle it. Each player's exclusion must hold even when the path is
inconsistent with every input of the other player.

Give each node a vector $y$ and a scale $s$, with $(y,s)=(x,1)$ and $x\ge0$
at the root. At an Alice node copy the pair to all children. At a Bob node
sum the child pairs. At a disjoint leaf impose $s\ge0$ and $y_v=0$ on vertices
marked by Bob. At a match on $v$, impose $y_v=s$ and $y_u=0$ on its neighbors.

```{prf:proposition} A formulation with marked leaves
:label: prop-clique-stable-set-marked
:nonumber:

For a nonempty perfect graph and successful public list choices, the marked formulation has
at most $n$ inequalities at the root and one per disjoint leaf. It projects
exactly onto $\operatorname{STAB}(G)$. Leaves, rows and columns are each
bounded by $2^{2^{18}LJ^2}$.
```

The machine proofs can end a branch at a clique, where the coordinates are
nonnegative and sum to at most the scale. In this version a Bob node sums
each coordinate only over children that retain the vertex.

```{prf:proposition} Size of the system for a successful sample
:label: prop-clique-stable-set-sampled-system
:nonumber:

On a nonempty perfect graph, compile the tree using the reassignment of Lemma 4.4
and the reserve. The projection is exactly $\operatorname{STAB}(G)$. The number of
rows, including equations and normalization, and the number of columns are each
at most $2^{2^{18}LJ^2}$.
```

### Sampling the lists

The two weight floors keep the binary precision along a branch to $O(L)$ bits
from unit starting weights. Clear denominators before drawing a sample.
The two repetitions in the construction are different. One draws a vertex, the other obtains a successful reassignment.

```{prf:lemma} One weighted draw
:label: lem-clique-stable-set-fair-bits
:nonumber:

For nonnegative integer weights of positive sum $W$, assign one slot per unit
weight and pad the range to $2^{1+\lfloor\log W\rfloor}$. Uniformly sampled
bit strings select the slots. Retrying on padding gives each event $A$ probability
$w(A)/W$, with at most two bit strings used in expectation.
```

```{prf:lemma} Repeating the sample
:label: lem-clique-stable-set-retries
:nonumber:

Fix the public data of [](#lem-clique-stable-set-multicolor) and any rule producing
a valid multicoloring on samples with no marked edge. Accept a clean sample if
the branch given by its coloring meets the degree and request conditions.
For independent samples the probabilities of first acceptance sum to one.
The expected number of attempts is at most two.
```

### Deterministic generation

The [deterministic merge](#lem-clique-stable-set-anchor-merge) of Appendix E
builds one color class at a time.
It spends extra bits to make the discounts depend on only $O(m^2)$
public vertex names.

```{prf:theorem} Deterministic construction with the reserve
:label: thm-clique-stable-set-deterministic
:enumerator: 6.3

On a perfect graph with $n\ge2$ vertices the protocol with the deterministic
merge of Appendix E yields an exact extended formulation in $2^{O(LJ^2)}$
time. With $B'=2^{28}LJ^2$, the numbers of rows and columns are each at most
$2^{B'}$.
```

An independent construction uses different initial lists and processes
the two sides in sequence. It recovers the smaller coefficient.

```{prf:theorem} An independent construction with the smaller constant
:label: thm-clique-stable-set-direct
:nonumber:

The generator used for Theorem 6.2 also gives a deterministic protocol costing at most
$B=2^{18}LJ^2$ bits and the direct inequality
$\operatorname{xc}(\operatorname{STAB}(G))\le 2^B$ on every perfect graph,
including the empty graph.
```

The Lean proof of [](#thm-clique-stable-set-expectation) uses the independent
deterministic generator `StabGen.turing_generation`. Its worst-case time meets
the expected-time bound. The sampling estimates and the marked leaves of the
paper's randomized algorithm are proved separately.
[](#thm-clique-stable-set-deterministic) uses the reserve and the deterministic
merge. Each time bound counts the transitions of a fixed five-tape Turing
machine from the binary adjacency matrix to an encoding of the formulation
and its readout.

(sec-clique-stable-set-separators)=
## Polynomial clique–stable-set separators

Fix a perfect graph on $n\ge 2$ vertices. How can one family of cuts handle
*all* disjoint pairs, even when there are exponentially many? Give each
uncovered pair equal weight and look for a cut that separates a substantial
fraction of them. The argument works for any distribution on the pairs.

```{prf:lemma} A cut of large mass
:label: lem-clique-stable-set-mass
:enumerator: 7.1

For every joint probability distribution $\mu$ on disjoint clique–stable-set
pairs, there is a cut $C$ such that
$$
\Pr_\mu[K\subseteq C,\ S\cap C=\varnothing] > \frac{9}{8n^{12}}.
$$
The probabilities may be real and the two inputs may be dependent.
```

```{prf:proof} of [](#thm-clique-stable-set-separator)
:nonumber:

Apply [](#lem-clique-stable-set-mass) to the uniform distribution on the
remaining pairs and remove those separated by the resulting cut. Each vertex
lies in $K$, in $S$ or in neither, so at most $3^n$ pairs have to be covered.
After at most $n^{13}$ cuts the number left is bounded by
$$
3^n\left(1-\frac{9}{8n^{12}}\right)^{n^{13}}
\le 3^n e^{-9n/8}<1.
$$
Thus the cuts chosen along the way form one separator for the graph.
```

To prove the mass bound we sample whole pairs independently. If every cut
has small mass, many sampled pairs pass a first round of tests. Their answers
describe how to add them to the graph as new vertices. A second round of
tests then forces more than $n$ distinct original vertices.

### Tests and labels

For a test $T\subseteq V(G)$ we ask whether the pair can correct the errors
on one side of the proposed cut $T$. Write $N(v)$ and $N[v]$ for the open and
closed neighborhoods of $v$. Put
$$
\begin{aligned}
U(D)&=\bigcup_{s\in D}N(s),\\
M(R)&=\bigcap_{k\in R}N[k].
\end{aligned}
$$
The pair may report either bit for which it has a witness.

| Bit | Witness | Condition |
| --- | --- | --- |
| $1$ | $D\subseteq S$ | $K\setminus T\subseteq U(D)$ |
| $0$ | $R\subseteq K$ | $S\cap T\cap M(R)=\varnothing$ |

Adding $U(D)$ cannot introduce a vertex of $S$. Intersecting with $M(R)$
cannot remove a vertex of $K$. If both bits are available, the cut
$U(D)\cup(T\cap M(R))$ separates the pair.

```{prf:lemma} A witness for a clean test
:label: lem-clique-stable-set-clean
:nonumber:

Call $T$ *clean* if no induced four-vertex path has both ends in $T$ and both
internal vertices outside $T$. On a clean test every disjoint pair can report
a bit with a witness of size at most one.
```

Indeed, the neighborhoods of the vertices of $K\setminus T$ in $S\cap T$
are nested. Two incomparable neighborhoods would give the forbidden path.
An empty neighborhood gives bit $0$. Otherwise a vertex in the smallest
neighborhood gives bit $1$. If $K\subseteq T$, take $D=\varnothing$.

Both $N(v)$ and $N[v]$ are clean since a forbidden path would form an
induced five-cycle with $v$. Prefer bit $1$ whenever possible. The *label*
$L_i$ of a sampled pair $(K_i,S_i)$ consists of the vertices $v$ for which
the pair reports $1$ on $N(v)$. We want $L_i$ to be the neighborhood of a
new vertex $i$.

```{prf:lemma} The first family of cuts
:label: lem-clique-stable-set-early
:enumerator: 7.2

Suppose $n\ge 2^{20}$ and put $m=n^4$. Given at most $m-1$ clean sets,
one can form at most $0.26n^{12}$ cuts. Every pair $i$ separated by none
of them has a clean label $L_i$ containing $K_i$ and disjoint from $S_i$.
Its bit on $N(v)$ is available on $N[v]$ with a witness of size at most one.

Impose up to two positive and two negative requirements. A positive requirement
asks for adjacency to a named $v\in L_i$ or membership in a listed set with
bit $1$. A negative requirement asks for nonadjacency to a named $v\notin L_i$
or nonmembership in a listed set with bit $0$. Both $K_i$ and $S_i$ contain a
representative satisfying all requirements and distinct from the named vertices.
```

To see where the cuts come from, let $Y$ be the intersection of the positive
tests and $Z$ the union of the negative ones. Use $N(v)$ for positive vertex
requirements and $N[v]$ for negative ones. Collect the witnesses into sets
$D\subseteq S_i$ and $R\subseteq K_i$ of size at most two each. If $K_i$
misses $Y\setminus Z$, the first cut below separates the pair. If $S_i$
misses it, the second does.
$$
\begin{aligned}
C_1&=U(D)\cup(Z\cap M(R)),\\
C_2&=U(D)\cup(Y\cap M(R)).
\end{aligned}
$$
Each cut uses tests of only one sign. With $b(d)=1+d+\binom d2$ the
count for the listed tests and the appropriate neighborhoods is at most
$2b(n+m)b(n)^2\le 0.26n^{12}$. The formal proof allows up to $m$ listed
sets and admits both kinds of neighborhoods, the empty set and the
whole vertex set. The bound still holds with these extra choices.

The representatives force $K_i\subseteq L_i$ and $S_i\cap L_i=\varnothing$.
A four-vertex path violating cleanliness would give two positive and two
negative requirements. A representative satisfying them would complete an
induced five-cycle.

### Adding the new vertices

Suppose each pair has the representative property with all the other
labels on its list. Write $e_{ij}$ for the bit of **pair $j$ on $L_i$**.

```{prf:lemma} Comparing labels
:label: lem-clique-stable-set-comparison
:enumerator: 7.3

Distinct indices have distinct labels, and for $i\ne j$,
$$
L_i\subsetneq L_j\iff
 (e_{ij},e_{ji})=(0,1).
$$
```

```{prf:lemma} The chain bound
:label: lem-clique-stable-set-no-chain
:nonumber:

If $i\ne j$ and $j\ne k$, the inclusions $L_i\subseteq L_j$ and
$L_j\subseteq L_k$ cannot both hold.
```

To see the obstruction, suppose $L_i\subsetneq L_j\subsetneq L_k$.
Take $P=K_k\setminus(L_i\cup L_j)$ and $Q=S_i\cap L_j\cap L_k$.
The representative property makes both sets nonempty. For each $p\in P$
it gives a member of $Q$ missing $p$, and for each $q\in Q$ a member of
$P$ seeing $q$. But the rows on $Q$ are nested by cleanliness of $L_j$.
Their largest row would have to contain all of $Q$.

Consequently the minimal labels and the remaining labels form two antichains. Keep the
larger antichain $A$. Its bits are symmetric. Form $G^+$ by adding a vertex
$i$ for each $i\in A$ with old neighbors $L_i$. Join two new vertices
$i,j$ when $e_{ij}=1$.

```{prf:lemma} The enlarged graph is Berge
:label: lem-clique-stable-set-berge
:enumerator: 7.4

Neither $G^+$ nor its complement contains an induced odd cycle of length
at least five.
```

Suppose such a cycle uses as few new vertices as possible, allowing either
orientation. Removing one of them leaves an induced odd path. The representative
property supplies a stable set complete to its ends, with each internal vertex
missing at least one member. The proof uses the Roussel–Rubio lemma
(Theorem 2.1 of @chudnovsky2006strong) to rule out this path.

```{prf:proposition} Extension principle
:label: prop-clique-stable-set-extension
:nonumber:

Whenever the original graph is perfect, a graph formed by the representative
construction with symmetric bits is perfect.
```

Here the strong perfect graph theorem [@chudnovsky2006strong] gives
perfection from the Berge property. In particular, in the graph on $A$ the
product of the clique and stable-set numbers is at least $|A|$. Passing to
the complement exchanges the two inputs and complements the labels. We can
therefore bound both numbers by studying a clique of new vertices.

### Tests for a clique of new vertices

Fix one orientation and a clique $H$ of new vertices. A set is *anticonnected*
if it is connected in the complement. Its *anticomponents* are its connected
components in the complement. Write $B(W)=\bigcap_{w\in W}N(w)$ for the
common neighborhood of $W$.

```{prf:lemma} Laminarity from parity
:label: lem-clique-stable-set-laminar
:enumerator: 7.5

Suppose the complement of $G$ has no induced odd cycle of length at least five.
Let $W$ be nonempty and anticonnected, $Q$ a stable set in $B(W)$ and $P$ a
clique outside $B(W)$. The sets $Q\setminus N(p)$ for $p\in P$ are laminar.
Any two are disjoint or one contains the other.
```

```{prf:corollary} Two witnesses suffice on a common neighborhood
:label: cor-clique-stable-set-witnesses
:nonumber:

Under the laminarity condition of [](#lem-clique-stable-set-laminar), every
disjoint pair admits on $B(W)$ either a $1$-witness of size at most two
or a $0$-witness of size at most one.
```

Take $P=K\setminus B(W)$ and $Q=S\cap B(W)$. If $P$ is empty, the empty
$1$-witness works. If one missed set equals $Q$, its row gives bit $0$.
Otherwise choose two vertices of $Q$ lying together in no missed set.
One may take vertices from two distinct maximal missed sets, or use a
vertex outside all of them twice. These vertices give bit $1$.

For each edge of $G$ whose ends some label in $H$ misses, choose one such
label. Let $J\subseteq H$ index the chosen *reference labels*. Then
$|J|\le |E(G)|$. The next tests must be determined by these labels alone
because we will condition on the pairs at $J$.

```{prf:lemma} Tests from reference labels
:label: lem-clique-stable-set-probes
:enumerator: 7.6

From $G$ and the reference labels one can form a family of cuts with the
following property. For every $i\in H\setminus J$ separated by none of them,
each anticomponent of $L_i$ is complete to some vertex of $S_i$.
For $n\ge 2^{20}$ the family has at most $n^8/2$ cuts.
```

For $u,v\in V(G)$ consider the common neighbors $x$ of $u,v$ for which
every reference label meets $\{u,v,x\}$. Call their set $F_{uv}$.
If $u,v\in S_i$, then $F_{uv}\subseteq L_i$. Otherwise references
for the edges $xu$ and $xv$ give an induced five-cycle in $G^+$.

To grow an anticomponent, use all singletons and the anticomponent of
$F_{uv}\cup\{x\}$ containing $x$ for every triple $u,v,x$. Order each
set so that its nonempty prefixes are anticonnected. On extending a
prefix, two witnesses for the old prefix and one for the next vertex
give at most three. The [laminarity argument](#cor-clique-stable-set-witnesses)
reduces this to two unless one of the enumerated cuts separates the pair.
For each prefix $P$ and each full set $W$ the family contains the respective cuts
$$
\begin{aligned}
&U(D)\cup(B(P)\cap M(R)),\\
&U(D)\cup(B(W)\cap T),
\end{aligned}
$$
where $|D|\le3$, $|R|\le1$ and $T$ is the whole vertex set or a reference
label. The first kind rules out a $0$-witness of size at most one during
the extension. The second ensures that for $W\subseteq L_i$ the set
$S_i\cap B(W)$ is nonempty and meets every reference label.

Apply [](#lem-clique-stable-set-laminar) in $G^+$ to the reference vertices
outside $B(W)$. As in the two-witness argument we can choose $u,v$ in
$S_i\cap B(W)$ so that every reference label missing a point of $W$
contains $u$ or $v$. Thus $W\subseteq F_{uv}\subseteq L_i$. Starting
from a singleton, adjoining the next vertex and taking its anticomponent
in $F_{uv}\cup\{x\}$ now extends the prefix. At the end $u$ sees the
entire anticomponent.

```{prf:lemma} A uniform count for the second family
:label: lem-clique-stable-set-late-size
:nonumber:

For $n\ge 2^{20}$ the same $n^8/2$ bound on the number of cuts holds for
arbitrary reference labels indexed by a set $J$ of size at most $n^2/2$.
```

```{prf:lemma} A private vertex
:label: lem-clique-stable-set-private
:enumerator: 7.7

Let $I$ be the indices in $H\setminus J$ surviving the second family.
Every nonempty $A'\subseteq I$ contains an index $i$ and a vertex of $S_i$
belonging to none of the other $S_j$ for $j\in A'$.
```

For distinct surviving indices $i,j$, the stable set $S_j\cap L_i$ is
nonempty and lies in one anticomponent $C_i(j)$ of $L_i$. If $z$ sees
all of $S_j\cap L_i$, then $z\in L_j$. Otherwise a representative in
$S_j$ could meet $L_i$ while missing $z$.

To find a private vertex, start with the whole subfamily and pick an index
$i$. Choose an anticomponent $C$ of $L_i$ and a vertex $z\in S_i$ complete
to $C$. If every other index $j$ has $C_i(j)=C$, the previous implication
puts $z$ in all their labels, hence in none of their stable sets. Otherwise
restrict to a nonempty group with a common value $C_i(j)=C'\ne C$. In
the next step use $i$ as the predecessor and choose $C_j(i)$ at the new
index $j$. This keeps the candidate vertex in the predecessor's label.
Distinct anticomponents are complete to one another, so the same implication
excludes previously discarded indices. The group shrinks at every step.

```{prf:corollary} At most $n$ survivors
:label: cor-clique-stable-set-survivors
:nonumber:

If the new vertices indexed by $I$ form a clique and each anticomponent of
each $L_i$ has a common neighbor in $S_i$, then $|I|\le n$.
```

Remove one index at a time, recording its private vertex. No recorded vertex
can occur again, and all of them come from the original graph.

### Choosing the sample

```{prf:proof} of [](#lem-clique-stable-set-mass)
:nonumber:

Suppose $n\ge 2^{20}$ and every cut has mass at most $\eta=9/(8n^{12})$.
Draw $m=n^4$ independent pairs. Put $r=\lceil n^2/13\rceil$.

For each position, condition on all the other pairs. Their clean labels
determine the list for [](#lem-clique-stable-set-early). The probability
that the position is separated by one of its cuts is at most
$0.26n^{12}\eta$. By Markov's inequality, the probability of losing more
than $m/3$ positions is at most $3\cdot 0.26\cdot 9/8<0.88$.

For the second family, fix an orientation and a set $J$ of $j\le\binom n2$
indices. Condition only on the pairs at $J$. Each remaining pair is separated
independently with probability at most $p=(n^8/2)\eta\le n^{-4}$.
For each $j$ there are at most $\binom mj\binom m{j+r}$ ways to
choose $J$ and $j+r$ other positions. The chance of separating all those
positions is at most $p^{j+r}$. Sum over $j$ and both orientations, using
the square of the binomial expansion of $(1+\sqrt p)^m$. The probability
that any $J$ loses more than $j+r$ positions outside itself is at most
$$
\begin{aligned}
&2p^{r/2}(1+\sqrt p)^{2m}\\
&\quad\le 2\exp(2n^2-2r\ln n)<0.01.
\end{aligned}
$$
The last inequality uses $r\ge n^2/13$ and $\ln n\ge20\ln 2>13.8$.
The two failure probabilities sum to less than one. A successful sample
works for all $J$ simultaneously, so we may choose the references *after*
seeing the sample.

At least $2m/3$ positions pass the first tests. Taking the larger antichain
gives at least $m/3$ new vertices inducing a perfect graph. In one orientation
they contain a clique $H$ with $|H|>2|E(G)|+r+n$. Indeed, if both orientations
failed this bound, the product of the clique and stable-set numbers would be
at most $(2e+r+n)(2\bar e+r+n)$, where $e,\bar e$ count the edges in the
two orientations. By the arithmetic–geometric mean inequality this is at most
$$
\left(\binom n2+r+n\right)^2 < m/3.
$$
Choose the $j\le |E(G)|$ references in this orientation. More than $n$ indices
survive because $|I|\ge |H|-j-(j+r)$. This contradicts
[](#cor-clique-stable-set-survivors).

For $2\le n<2^{20}$, the halving protocol gives a cover of size at most
$f(n)$, where $f(0)=1$ and $f(n)=1+nf(\lfloor n/2\rfloor)$. For $n<2^k$,
induction gives $f(n)\le 2^{k(k+1)/2}$. With $k=1+\lfloor\log_2 n\rfloor$
we have $2\le k\le20$ and $1+k(k+1)/2\le12(k-1)$. Thus $2f(n)\le n^{12}$.
One cut has mass at least $1/f(n)\ge2/n^{12}>\eta$.
```

(sec-clique-stable-set-overlap)=
### Separators and extended formulations

Let $\mathcal V(K,S)$ be the set of cuts that separate $(K,S)$. If $\mathcal V(K,S)$ is
nonempty, the slack $1-|K\cap S|$ is one, however many cuts succeed.
For instance, on the four-vertex path $1$–$2$–$3$–$4$, both $\{1,2\}$ and
$\{1,2,3\}$ separate $K=\{1,2\}$ from $S=\{4\}$. Adding their indicators
would count the same unit twice.

One might assign that unit to the first successful cut or divide it equally.
More generally, let the amount $M_C(K,S)$ assigned to each cut depend only
on $\mathcal V(K,S)$. Require nonnegative shares supported on the successful cuts,
summing to one when any succeeds and zero otherwise.

**Theorem 7.8 of the manuscript is outside the Lean formalization.**
For every $m\ge2$ the paper gives a perfect graph on $4m+1$ vertices with
a linear-size exact formulation and an inclusion-minimal separator of at
most $6m+5$ cuts for which every such allocation satisfies
$$
\sum_{C\in\mathcal C}\operatorname{rank}_{\mathbb R}(M_C)\ge 2^m-1.
$$
The cost arises when the contributions are factored separately. The example
leaves open other choices of cuts and allocations using more information
about the inputs.

## Finding a pure pair or a sparse set

A pure pair consists of disjoint sets with either all or none of the possible
edges between them. The weighted cut of [](#lem-clique-stable-set-cut) requires
only the exclusion of an induced five-cycle. The proof splits off two parts
three times, continuing inside the first part. Two splits give their bounds
in the same graph, $G$ or $\overline G$, and yield three sets.

```{prf:lemma} Closing a triangle
:label: lem-clique-stable-set-triangle
:enumerator: B.1

Take three disjoint sets of positive mass. Every vertex of one has neighbor
mass at most one eighth of each other set's mass. Suppose each two-edge path
using all three sets closes to a triangle. Two of the sets then have anticomplete
subsets each retaining at least one quarter of its own set's mass.
```

```{prf:lemma} Three sets
:label: lem-clique-stable-set-three
:enumerator: B.2

Let $0<\delta\le2^{-16}$, $\beta=\delta^3/4$ and $\rho=\beta^3/4$.
Every induced-five-cycle-free graph on $M\ge\beta^{-3}$ vertices has a pure
pair with sides of size at least $16\delta\rho M$ or a set $U$ of size at
least $\rho M$ on which the graph or its complement has maximum degree
at most $64\delta|U|$.
```

For the protocol without perfect coloring the requested degree can be much
smaller. The allowed mass of one side of the pair decreases with it.

```{prf:lemma} Polynomial sparsity
:label: lem-clique-stable-set-polynomial
:enumerator: B.3

Exclude induced $C_5,C_7,\overline{C_7}$ and use a probability measure. For each
integer $E\ge1$, the graph or its complement has either an anticomplete pair
of masses at least $2^{-165},2^{-5E-1052}$ respectively, or a $2^{-E}$-sparse
set of mass at least $2^{-165}$.
```

The power five comes from counting induced paths. A shortage of paths gives
two sets of small cross-degree. Excluding the five- and seven-cycles then
turns the cross-degree bound into an internal degree bound or an anticomplete
pair.

```{prf:lemma} Ordered paths
:label: lem-clique-stable-set-paths
:enumerator: B.4

Let $M\ge1000$ and $0<q<1$. A graph on $M$ vertices of maximum degree at most $M/64$
has either two disjoint sets each of size at least $M/16$ with cross-degrees
at most $qM$ in both directions, or at least $10^{-9}q^4 M^5$ ordered induced
paths on five vertices.
```

```{prf:lemma} Low maximum degree
:label: lem-clique-stable-set-thin
:enumerator: B.5

Let $M\ge2^{16}$ and $0<q\le2^{-180}$. A graph on $M$ vertices of maximum
degree at most $M/1024$ without induced $C_5$ or $C_7$ has an anticomplete
pair of sizes at least $2^{-12}M,q^5M$, respectively, or a set of size at
least $2^{-12}M$ inducing maximum degree at most $5qM$.
```

The earlier proof of the asymptotic communication bound uses the following
form with a free parameter $r$.

```{prf:lemma} The weighted alternative for arbitrary precision
:label: lem-clique-stable-set-alternative
:nonumber:

There is an absolute $0<c\le1$ with the following property. Suppose $G$ has no induced
$C_5,C_7$ or $\overline{C_7}$. For any finite candidate set with nonnegative real weights
of total $W>0$ and any $r\ge1$, one of $G,\overline G$ contains either

- disjoint candidate sets $A,B$ of weights at least $cW,cW/r^5$, respectively, with no edges between them, or
- a $1/r$-sparse candidate set of weight at least $cW$.
```

## Without perfect coloring

On a seven-cycle with unit weights, give every vertex one request and take
two colors. Every clique has total request at most two. But a $1/8$-sparse
set is stable, and two stable sets miss mass at least $1/7$. This is where
the argument by multicoloring breaks down. The next protocol uses initial
lists in successive rounds, with no merge.

```{prf:corollary} Repeated rounds without perfect coloring
:label: cor-clique-stable-set-separated
:enumerator: C.1

On graphs with no induced $C_5,C_7$ or $\overline{C_7}$ there is a deterministic protocol using at most
$2^{189}(1+\lfloor\sqrt{\lfloor\log n\rfloor}\rfloor)^3$ bits for $n\ge1$.
```

**Protocol 4.** Initially all candidates are unsaturated. While their unsaturated
weight exceeds $2^{-24h-1}W$, apply [](#lem-clique-stable-set-polynomial)
with $E=2^{13}h+32h$ to the normalized weights of the unsaturated candidates.
If the result is a sparse set, append it and divide the weights of its vertices
by $16$. A vertex with $8h$ occurrences leaves the search for more sets
but remains a candidate.

When an anticomplete pair $A,B$ is found, the side $B$ can be very small.
Both players simulate a run that always deletes $B$. Each reports the first
position where the owner's private clique misses $A$ and the deletion
would switch to $A$. Execute up to the earlier change and restart. Without
a change execute the whole run. Two positions thus pay for many deletions.

```{prf:lemma} Batched deletions
:label: lem-clique-stable-set-old-base
:enumerator: C.2

On graphs with no induced $C_5,C_7$ or $\overline{C_7}$, for each integer $h\ge1$ Protocol 4
implements a stage with $m=2^{171}h$, $a=4$, $t=24h$, $e=2^{13}h$,
no reserve and at most $2^{17}mh$ bits.
```

**Protocol 5.** Take $h=\lceil\sqrt L\rceil$ and $\alpha=2h/m$. Keep the
survivors with fewer than $4h$ occurrences. Assign every other survivor to
a side where it occurs at least $2h$ times. Two vertices are close if they
share at least $\alpha^2m/2$ positions. On each side the owner names a
maximal collection of pairwise non-close vertices of the private clique
assigned to that side. After negative replies, a frequent common vertex
must be a close neighbor of a name. The infrequent vertices and these
neighbors together leave at most a $2^{-h}$ fraction for the next round.

An earlier protocol removes sets once a name uses many of their positions.
It gives the same order of growth.

```{prf:theorem} The bound excluding three induced cycles
:label: thm-clique-stable-set-cycles
:nonumber:

For some absolute integer $A$, every graph with no induced $C_5,C_7$ or $\overline{C_7}$ admits
a deterministic protocol using at most $As^3$ bits, where
$s=1+\lfloor\sqrt{\lfloor\log_2 n\rfloor}\rfloor$ (take $s=1$ for $n=0$).
```

## A forbidden induced subgraph

The players can also postpone sending names by predicting neighborhood
tests. This works without lists and without perfection.

```{prf:theorem} A forbidden induced graph
:label: thm-clique-stable-set-any-order
:enumerator: D.1

For every graph $H$ on $h\ge2$ vertices, a graph of order $n$ with no induced
copy of $H$ admits a deterministic protocol costing at most
$\lfloor144h^3L^2/J\rfloor$ bits.
```

Write $V$ for the current candidates, $m=|V|>0$. A vertex $x$ of Alice's
clique tests adjacency, and a vertex of Bob's stable set tests nonadjacency.
Apart from $x$ itself, every common vertex must pass the test. The answer
sets are $A_{\mathsf E}(x)=N_G(x)\cap V$ and
$A_{\mathsf N}(x)=V\setminus N_G(x)$.

```{prf:lemma} Row labels
:label: lem-clique-stable-set-labels
:enumerator: D.2

Given $A(x)\subseteq V$ for $x\in V$ and positive integers $r,D$, there are
$D$-bit labels determining sets $P(x)\subseteq V$. The row errors satisfy
$|A(x)\setminus P(x)|\le m/r$. For $X,Y\subseteq V$ write
$e_A(X,Y)=\sum_{x\in X}|A(x)\cap Y|$ and define $e_P$ likewise. Then
$$
e_P(X,Y)\le r\,e_A(X,Y)+m^2/D.
$$
```

The first inequality bounds what the players have to restore after a
prediction. The rectangle inequality limits the number of tuples that can pass
all the predicted tests for a pattern the graph omits. Take $r\ge10$, $D=r^{20}$
and apply the lemma to each of the two test tables.

```{figure} ./images/pentagon.svg
:name: fig-clique-stable-set-pentagon
:alt: The upper triangle of a pentagon's adjacency table has columns E, NE, NNE, and ENNE. For the last column the players act in order Alice, Bob, Bob, Alice.
:width: 100%

Read each column from top to bottom. Row $i$ records whether the new position must see position $i$
($\mathsf E$) or miss it ($\mathsf N$). Each column determines the order of the senders.
```

```{prf:lemma} Counting predicted five-cycles
:label: lem-clique-stable-set-prediction-count
:enumerator: D.3

If the graph has no induced five-cycle, the number $Z$ of ordered five-tuples
passing all ten predictions, allowing repetitions, satisfies
$$
Z\le 10r^{10}m^5/D < (m/(2r))^5.
$$
```

Replace one prediction at a time by the true test. With the other three
vertices fixed, the remaining nine tests give a rectangle of choices for
the two positions. Each replacement costs a factor $r$ and an additive
$m^5/D$. No tuple passes all ten true tests.

The empty sequence succeeds from $W\subseteq V$ exactly when $|W|\le m/r$. A
sequence starting with test $a$ succeeds if at least $m/(8r)$ choices of
$x$ in all of $V$ make its suffix succeed from $W\cap P_a(x)$.

```{prf:lemma} A successful column
:label: lem-clique-stable-set-prediction-sequence
:enumerator: D.4

For a graph with no induced five-cycle, at least one of the four sequences
$\mathsf{E},\mathsf{NE},\mathsf{NNE},\mathsf{ENNE}$ succeeds from $V$, where $E$ and $N$ denote the two tests.
```

At a test, let $T$ be the set of those successful choices. If the sender
has no vertex in $T$, one bit suffices to restart from $V\setminus T$.
Otherwise the sender gives the label of such a vertex and keeps its
name private. Only after all hits are the names revealed and tested.
If none is common, restore the true entries missed by any prediction.
At most $5m/r$ candidates remain.

```{figure} ./images/attempt.svg
:name: fig-clique-stable-set-attempt
:alt: Schematic of NE. A miss deletes only T from the starting set. After two hits and negative membership checks, the final intersection is augmented by two missed entries.
:width: 100%

Two possible outcomes for $\mathsf{NE}$, schematically. Columns denote candidates. The first
prediction is tentative. On the right the diamonds restore true entries missed by the predictions.
```

```{prf:definition} An explicit budget for the five-cycle case
:label: def-clique-stable-set-budget
:nonumber:

Set $J_0=J-1$ and put
$$
b(n)=\left\lfloor\frac{44(8+64\cdot 10^{22}) L^2}{J_0+1}\right\rfloor.
$$
The large constant allows one formula for all orders.
```

```{prf:theorem} No induced five-cycle
:label: thm-clique-stable-set-pentagon
:nonumber:

If $G$ has no induced $C_5$, the players can decide disjointness deterministically with at most
$b(n)$ bits.
```

For a general forbidden graph read the upper triangle of its adjacency
matrix in the same way, requiring distinct vertices in both true tests.
Use $r^{4h^2}$-bit labels and $m/(2hr)$ choices in the success rule.
For $J_0<20h^3$ halving already gives [](#thm-clique-stable-set-any-order).

```{prf:theorem} The large-order bound for a forbidden induced graph
:label: thm-clique-stable-set-forbidden
:enumerator: D.5

If $G$ omits an induced copy of $H$ on $h\ge2$ vertices and $J_0\ge20h^3$, there is a deterministic
protocol using at most $\lfloor144h^3L^2/(J_0+1)\rfloor$ bits.
```

```{prf:corollary} Induced subgraphs of hard instances
:label: cor-clique-stable-set-universal
:nonumber:

Let $q\ge1$ be an integer. If the game requires more than $\lfloor\log_2 n\rfloor^2/q$ bits,
then $G$ contains every graph on $h$ vertices as an induced subgraph whenever $h\ge2$ and
$576h^3q\le J_0$.
```

### Consequences of the five-cycle bound

Every perfect graph excludes an induced five-cycle. Combining the prediction
protocol with [](#thm-clique-stable-set-projection) gives the following bounds
independently of the recursive protocol.

```{prf:corollary} Communication by predictions on perfect graphs
:label: cor-clique-stable-set-perfect
:nonumber:

Every perfect graph admits a deterministic protocol using at most $b(n)$ bits.
```

```{prf:corollary} Explicit bound from the prediction protocol
:label: cor-clique-stable-set-xc
:nonumber:

Every perfect graph satisfies $\operatorname{xc}(\operatorname{STAB}(G))\le n+2^{b(n)}$.
```

```{prf:corollary} Uniform saving in the exponent
:label: cor-clique-stable-set-saving
:nonumber:

For each natural number $q$ and all sufficiently large $n$, every perfect graph on $n$ vertices
satisfies $\operatorname{xc}(\operatorname{STAB}(G))^q\le n^{\lfloor\log_2 n\rfloor}$.
```

## The deterministic merge

In [](#lem-clique-stable-set-requests) the players could search for the first
suitable lists, however long the search took. To find the lists efficiently
we change the messages. For each new color and each old set the owner reports
at most two vertices, called anchors, of a stable set $D$. Write $N_F(D)$ for
the union of the neighborhoods of its vertices.

```{prf:lemma} Two anchors
:label: lem-clique-stable-set-anchors
:enumerator: E.1

If $F$ has no induced nine-cycle, $A$ is $p$-sparse and $D$ is stable with
$|D|\le s$, there is $E\subseteq A\cap N_F(D)$ of mass at most $2ps^3$
in normalized units. For every clique $C$, the set
$(C\cap A\cap N_F(D))\setminus E$ is covered by the neighborhoods of
at most two vertices of $D$.
```

Write $Y_F$ for the unmixed vertices occurring on the old list of $F$. For
an old set $A$, apply [](#lem-clique-stable-set-anchors) to $A\cap Y_F$.
The reported neighborhoods must cover
$$
(K_F\cap A\cap Y_F\cap N_F(D))\setminus E.
$$
Only vertices of $(A\cap Y_F\cap N_F(D))\setminus E$ outside the reported
neighborhoods are deleted by this test.

```{prf:lemma} A deterministic merge with two anchors
:label: lem-clique-stable-set-anchor-merge
:enumerator: E.2

At level $i<d$ set $a=a_i$, $t=t_i$, $k=k_i+2$,
$s=k2^{2a+b+10}$ and $\ell=\lceil\log(s+1)\rceil$. Under the hypotheses of
[](#lem-clique-stable-set-reserve-merge), with $J\le2t$, $7a\le t$ and $k\le2^t$,
the anchor procedure gives the same output guarantees at cost at most
$$
2Q_i+2m\big(4m\ell+H(e_{i+1},k)\big).
$$
```

The anchor names and the high-degree messages leave only $n^{O(m^2)}$
possible discount functions. A multiplicative weights calculation chooses
one sample approximating all of them and avoiding the marked edges.
A multicoloring of this sample controls the total discount.

```{prf:proposition} Computing the public choices for the recursive construction
:label: prop-clique-stable-set-public-choices
:nonumber:

For $J\ge28$ and the parameters of the manuscript's Section 4, a fixed program constructs
the records of the full recursive stage from a perfect graph in $n^{O(m^2)}$
charged steps. This includes the public choices on all branches.
```

The time estimate starts from the graph with unit weights. For the weighted
cut with arbitrary rational input, the polynomial bound in
[](#lem-clique-stable-set-cut) includes the encoding length of the weights.

## Lean statements

Theorem 1.1 uses the weighted cut, both weight floors and the public reserve.
In `Lemmata.PerfectComm.Paper`, `locate` returns the intersection itself.
The theorem `main_bound` combines the bit bound and the exact extension.

```{literalinclude} ../../lean/Lemmata/PerfectComm/Paper/Main.lean
:language: lean
:start-after: namespace Lemmata.PerfectComm.Paper
:end-before: end Lemmata.PerfectComm.Paper
```

The statement of [](#thm-clique-stable-set-separator) uses Mathlib's
`SimpleGraph.IsClique` and `SimpleGraph.IsIndepSet`. Its hypothesis equates
the chromatic number with the clique number on every induced subgraph.
The same conclusion holds with the coloring condition of
[](#def-clique-stable-set-perfect).

```{prf:theorem} Separation under the coloring hypothesis
:label: thm-clique-stable-set-bundled
:nonumber:

Suppose $n\ge 2$ and every induced subgraph with clique number at most $k$
can be colored with at most $k$ colors, for every $k$. There is a family
of at most $n^{13}$ cuts separating every input of the graph, where an
input bundles a disjoint clique and stable set.
```

The proofs of [](#lem-clique-stable-set-berge) and
[](#prop-clique-stable-set-extension) use the formalization of the
Roussel–Rubio lemma and strong perfect graph theorem by @moakhar2026beyond.
The [upstream sources](https://github.com/mahdi-jfri/StrongPerfectGraphTheorem/tree/f81220fa3d8ebf987d44ab452f3abadb13c0ac2d)
are adapted to the archive's namespace and Lean toolchain. The
[Apache 2.0 license](LICENSE.txt) and [attribution and changes](NOTICE.txt)
accompany those sources.

```{include} ../_generated/verification/clique-stable-set.md
```

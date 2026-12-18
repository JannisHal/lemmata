---
title: Gap amplification
---

The [base instance](#cor-bounded-independence-lower-bounds-linked) also gives lower bounds when
the gap shrinks: on one fixed system of equations, certifying a vanishing fraction of violated
equations still requires strongly exponential size. The companion paper
[@pelleriti2026formulation] turns such shrinking gaps into constant gaps, in a way that preserves
formulations. A reduction between problems transfers lower bounds on formulations only if it is
*exact*: the slack of the source must be expressed through the slack of the target, entry by
entry, up to a nonnegative remainder of small rank. Reductions that work instance by instance,
as in complexity theory, need not do this. The tool that makes exact reductions possible here is
the proof of proximity.

## Proofs of proximity

A verifier of membership in a language might check a witness for *some* valid word rather than
the word one intends to price. A proof of proximity takes the supplied word as a second oracle
and must reject every proof at a rate proportional to the distance of the word from the language
[@bensasson2006robust; @dinur2007pcp]. This makes the language a constraint that can be enforced
by local tests, while its input bits remain accessible to a separate price comparison.

```{prf:theorem} Proximity input
:label: thm-bounded-independence-lower-bounds-pcpp

(Theorem 2.1 of [@pelleriti2026formulation]) There are absolute $t$ and $\sigma>0$ with the
following property. Let $W\subseteq\{0,1\}^M$, $M\ge1$, be described by a circuit with $w$
existential witness bits and $k$ gates. There is a list of $R\ge1$ equiprobable nonadaptive tests
on an input $z$ and $p$ proof bits, with $p+R\le(M+w+k+1)^t$, each reading one input bit and six
proof bits. Every $z\in W$ has a perfectly accepting proof, and for every
$z,\pi$ and every $\delta\le1$ with $\operatorname{ham}(z,z')\ge\delta M$ for all $z'\in W$, the
failure fraction is at least $\sigma\delta$.
```

The tester is nonuniform: we need its existence and polynomial size, not optimal proof length.

## Exact reductions

For minimization put $S_{xy}=f_x(y)-c_x$, the slack of solution $y$ on instance $x$ at the
certificate $c_x$. A formulation assigns a nonnegative affine function to each row, taking
exactly the values $S_{xy}$ at the points of the solutions.

```{prf:lemma} Exact pullback
:label: lem-bounded-independence-lower-bounds-pullback

(Lemma 3.1 of [@pelleriti2026formulation]) Suppose $a,b>0$ and
$$
aS_{xy}=bT_{x,E(y)}+\sum_{j=1}^rA_j(x)B_j(y),\qquad A_j,B_j\ge0.
$$
Then any formulation of $T$ with $s$ inequalities gives one of $S$ with $s+r$ inequalities. More
generally, if $S=P\circ T(E)+R$, with $\circ$ the entrywise product, then
$\operatorname{rank}_+S\le\operatorname{rank}_+P\operatorname{rank}_+T+\operatorname{rank}_+R$ and
$\operatorname{rank}_{\rm psd}S\le\operatorname{rank}_{\rm psd}P\operatorname{rank}_{\rm psd}T+\operatorname{rank}_{\rm psd}R$.
```

## The amplifier

```{prf:theorem} Formulation-preserving gap amplification
:label: thm-bounded-independence-lower-bounds-amplification

(Theorem 4.1 of [@pelleriti2026formulation]) Fix $0<\rho<1$. There are constants $0<u<v<1$,
depending only on $\rho$, with the following property. Let $m\ge1$ and $1\le\delta m\le m$. For
every row let $u_x\in\{0,1\}^m$, and let the solution words $v(y)$ belong to a common language
$W\subseteq\{0,1\}^m$ given by an existential circuit with $w$ witness bits and $G$ gates,
$w+G\le(m+1)^s$ for a fixed $s$, such that $\operatorname{ham}(u_x,z)\ge\delta m$ for all $x$ and
all $z\in W$. Put $f_x(y)=\operatorname{ham}(u_x,v(y))/m$. There are an unweighted system of
quadratic equations, of size polynomial in $m$ for fixed $s$, over $\mathbb F_2$ with at most three addresses each and a common encoding $E$ such
that the failure fraction $F_x$ satisfies
$$
F_x(w)\ge v\quad\text{for all }x,w,\qquad
\lambda(f_x(y)-\rho\delta)=b\big(F_x(E(y))-u\big)+R_{xy},
$$
where $\lambda,b>0$, $\lambda\rho\delta=bu$, $R\ge0$ and $\operatorname{rank}_+R=O_\rho(m^2\log(m+1))$.
Only answers to unary equations vary with the row. The same system, encoding and remainder work
with $\rho\delta$ and $u$ multiplied by any common factor $0<a\le1$.
```

The constant in the bound on the remainder is $12+384/\gamma^4$ for $\gamma=(1-\rho)/8$. The verifier for the sampled words comes from a proof of proximity for the image of $W$ under
the sampled parity checks, which has a local presentation built from the circuit of $W$.

The amplifier first samples parities with a controlled linear loss, then adds a proof of
proximity for the common language, and finally writes every test as unweighted local equations.
Applied to the base instance with a vanishing fraction $|T|/m=\Theta(m^{-1/22})$, it gives a
constant gap on a fixed host.

```{prf:corollary} A shrinking-gap application
:label: cor-bounded-independence-lower-bounds-shrinking

(Corollary 5.2 of [@pelleriti2026formulation]) Fix $0<\rho<1$. There are polynomial-size fixed
hosts of unweighted quadratic checks, with failure at least $v$ everywhere, on which certifying
failure at least $u$ needs linear and semidefinite formulations of size $\exp(\Omega(m^{41/44}))$,
where $m$ is the number of equations of the base instance and $0<u<v<1$ do not depend on $m$.
Both estimates persist if the certificate $u$ is replaced by $au$ for any fixed $0<a\le1$.
```

The exponent comes from the vanishing-fraction bound of
[](#cor-bounded-independence-lower-bounds-linked) at $a=1/22$, where $1-3a/2=41/44$.

## Which matrices admit a local gap reduction?

The distance construction starts from much more structure than an arbitrary hard matrix. A
*strong local gap reduction* writes a nonnegative matrix $S$ as
$S_{xy}=P_{xy}(F_x(E(y))-c_x)+R_{xy}$ with cheap $P,R$, a common encoding $E$ and local costs
$F_x$ that exceed $c_x$ by a constant $g>0$ on *every* input. A matrix is *cheap* if it has
polynomial nonnegative rank.

```{prf:theorem} Affine feature characterization
:label: thm-bounded-independence-lower-bounds-characterization

(Theorem 6.2 of [@pelleriti2026formulation]) For a fixed host and for row-dependent costs, and
for both multiplier conventions, the following are equivalent.

1. $S$ admits a strong local gap reduction.
2. There are cheap $P,R$, polynomially many sign features $s:Y\to\{-1,1\}^p$, a set
   $W\supseteq s(Y)$ given by a polynomial-size existential circuit, and affine forms
   $G_x(v)=b_x+\sum_ja_{xj}v_j$ with $S_{xy}=P_{xy}G_x(s(y))+R_{xy}$ and $G_x\ge\gamma>0$ on all of
   $W$, with a constant $\gamma$ and coefficients bounded by $\max_x(|b_x|+\sum_j|a_{xj}|)\le1$ for
   row-dependent costs and $\max_x|b_x|+\sum_j\max_x|a_{xj}|\le1$ for a fixed host.
3. A reduction exists to polynomially many unweighted quadratic equations over $\mathbb F_2$, each
   on at most three bits, with a common constant threshold and a constant margin; for a fixed host
   only unary answers change.
```

The positivity condition is on *all* of $W$: a truth table on the encoded columns alone does not
ensure that an assignment outside the encoding is costly.

## Why approximate nonnegative rank is insufficient

The boundary of the characterization is genuine for the exact multiplier-and-remainder
architecture. A strong local gap reduction always yields good one-sided approximations; the
converse fails.

```{prf:proposition} Necessary precision profile
:label: prop-bounded-independence-lower-bounds-precision

(Proposition 7.1 of [@pelleriti2026formulation]) Let $S=P\circ(F(E)-c)+R$ with $0\le F\le1$,
$c\le1$ and $F(E)-c\ge g>0$, and let $p_*\ge1$ bound both $\operatorname{rank}_+F(E)$ and
$\operatorname{rank}_+(1-F(E))$. For each integer $k\ge1$ there is $D\ge0$ such that
$$
D\le g^{-1}e^{-2kg^2}S,\qquad
\max\{\operatorname{rank}_+(S+D),\operatorname{rank}_+D\}\le\operatorname{rank}_+R+\operatorname{rank}_+P\,(k+1)p_*^k.
$$
```

The excess is $D=P\circ\mathbb E(c-J/k)_+$ for a binomial count $J\sim\operatorname{Bin}(k,F)$; Hoeffding's
inequality bounds it, and both expectations are sums of $k+1$ row scalings of products
$F^j(1-F)^{k-j}$.

```{prf:corollary} Polynomial precision profile
:label: cor-bounded-independence-lower-bounds-precision

(Proposition 7.1 of [@pelleriti2026formulation], in particular) If the four ranks are at most $n^e$
for some $n\ge2$, then for every $0<\varepsilon\le1$ there is $0\le D\le\varepsilon S$ with both
ranks at most $n^{c(1+\log(1/\varepsilon))}$, where $c$ depends only on $e$ and $g$.
```

```{prf:proposition} A stronger condition on fixed lists
:label: prop-bounded-independence-lower-bounds-fixed

(Proposition 7.2 of [@pelleriti2026formulation]) Suppose the cost of every row is the failure
fraction of an equally weighted fixed list of $m$ tests whose requested bits vary: test $i$ has a
common answer on each column and each row requests a bit. Let $S=P\circ(F-c)+R$ with $F-c\ge g$,
$0<g\le1$, and $0<\varepsilon\le1$. With
$$
k=\left\lceil\frac{\log(2/(g\varepsilon))}{2g^2}\right\rceil,\qquad
L=\left\lceil\frac{4(m+1)}{g^2\varepsilon^2}\right\rceil,
$$
there is $0\le D\le\varepsilon S$ with
$\max\{\operatorname{rank}_+(S+D),\operatorname{rank}_+D\}\le\operatorname{rank}_+R+\operatorname{rank}_+P\,mL2^k$.
```

The proof draws $L$ uniform $k$-tuples of positions and uses all $m$ cyclic translates of each: on
every translated orbit the observed failure fraction has mean exactly the failure density, and
Hoeffding's inequality with a union bound over all $2^m$ failure vectors gives one sample that
works for all of them. Grouping the columns by the $k$ answers costs at most $2^k$ terms.

Constant relative accuracy, however, can erase precisely the information used by a signed
witness, and an information obstruction shows that some matrices admit no strong local gap
reduction even though they are well approximated. Write $t=\langle x,y\rangle$ for rows and columns
$x,y\in\{0,1\}^n$ and consider $S=C+(1-t)^2$ for a positive integer $C$.

```{prf:lemma} Local information obstruction
:label: lem-bounded-independence-lower-bounds-information

(Lemma 7.3 of [@pelleriti2026formulation]) Suppose that on the full cube
$$
U(x,y)=\sum_{l=1}^r A_l(x)B_l(y)\sum_{j=1}^p w_{lj}(x)z_{lj}(y),
$$
where $A_l,B_l\ge0$, $w_l(x)$ is a probability vector, $z_{lj}\in\{-1,1\}$, and the inner mean is
nonnegative for each $l,x,y$. Suppose $K>0$ and $\sum_lA_l(x)B_l(y)\le K$ for disjoint $x,y$. If at
every position, for all disjoint inputs with bits $a,b$ inserted there, always
$U_{10}+U_{01}-U_{00}-U_{11}\ge\Delta$, then
$$
\log(1+2rp)\ge n\Delta/(160K).
$$
```

The proof runs the experiment on disjoint inputs built from uniform owner and data bits, bounds
the information of each data bit by squared Hellinger distances through a four-point inequality,
and sums the information over the positions.

```{prf:theorem} Fixed relative accuracy does not suffice
:label: thm-bounded-independence-lower-bounds-coarse

(Theorem 7.4 of [@pelleriti2026formulation]) Let $C=\lceil n^{1/4}\rceil$. For every fixed $\varepsilon>0$
and all large $n$ there is $S\le Z\le(1+\varepsilon)S$ with $\operatorname{rank}_+Z\le1+n^2$. Yet
every $S\le Z\le(1+1/(4C))S$ has $\operatorname{rank}_+Z\ge\exp(cn^{3/4})$ for a constant $c>0$
and all large $n$, and $S$ admits no polynomial strong local gap reduction.
```

```{prf:theorem} Even the general precision profile does not suffice
:label: thm-bounded-independence-lower-bounds-profile

(Theorem 7.5 of [@pelleriti2026formulation]) Let $n=2^h$ and $C=\lceil n/h^2\rceil$. There is a constant
$c_0$ such that for every $0<\varepsilon\le1$ there is $0\le D\le\varepsilon S$ with
$$
\max\{\operatorname{rank}_+(S+D),\operatorname{rank}_+D\}\le n^{c_0(1+\log(1/\varepsilon))}.
$$
Nevertheless $S$ admits no polynomial strong local gap reduction, and
$\operatorname{rank}_+S=\exp(\Theta(\log^2n))$.
```

The upper bounds come from the coarse approximation $Z=S+2t=C+1+t^2$, of nonnegative rank at most
$1+n^2$, and from an exact factorization: identifying the coordinates with the field with $n$
elements and moving a fixed set of $h^2$ coordinates by all affine maps reproduces the first two
moments of a uniform sample, which writes $S$ as an average of $n(n-1)$ nonnegative functions of
$2^{h^2}$ column classes each.

## Beyond linear images: block mixtures

The amplifier needs only a common verifiable language, not a linear map. It also handles
objectives on different supports, if each block's normalized distance is clipped at one: parity
sees at most one bit from each sampled mask, so only the part of the promise that survives
clipping can be priced.

```{prf:theorem} Block mixtures
:label: thm-bounded-independence-lower-bounds-mixtures

(Theorem 8.1 of [@pelleriti2026formulation]) Let $v_j(y)$ be polynomially many binary blocks of
polynomial lengths $m_j$ whose joint image lies in a common set $W$ accepted by a polynomial-size
existential circuit. Fix $1\le d_j\le m_j$. Rows choose words $u_{xj}$ and probabilities $w_{xj}$;
write $a_{xj}(z)=\operatorname{ham}(u_{xj},z_j)/d_j$. Suppose that on every $z\in W$ and every row
$$
\sum_jw_{xj}\min\{a_{xj}(z),1\}\ge\beta>\rho>0
$$
for fixed constants $\beta$ and $\rho$. Then $S_{xy}=\sum_jw_{xj}a_{xj}(v(y))-\rho$ has a scalar
reduction to constant-gap unweighted quadratic costs with polynomial additive overhead.
```

In each block, masks sampled at rate $a/d_j$, $a=(\beta-\rho)/8$, see at least
$a\min\{a_{xj},1\}-2a^2$ odd parities on every word and touch every coordinate at density at most
$(a+a^2)/d_j$. The loss identity then writes $(1+a)a\,S$ as an affine function of the common column
parities, positive on all of $W$, plus a cheap nonnegative defect, and the characterization theorem
compiles this affine feature representation.

## Applications of the amplified gap

```{prf:theorem} Metric TSP via amplification
:label: thm-bounded-independence-lower-bounds-amplified-tsp

(Theorem 9.1 of [@pelleriti2026formulation]) There are a fixed $\alpha_0>1$ and $\kappa>0$ such
that for all large $m$ there is a number $N$ of cities with $m\le N\le\operatorname{poly}(m)$ for
which, for every $1\le\alpha\le\alpha_0$, every common $\alpha$-approximate linear program for
symmetric $(1,2)$-TSP on $N$ cities has at least $\exp(\kappa m^{41/44})$ inequalities, and
every $\alpha$-approximate semidefinite formulation has size at least $\exp(\kappa m^{41/44})$. In
particular, the size is $\exp(N^{\Omega(1)})$. This also holds for general symmetric metric TSP.
```

The price of every tour already includes $N$, so a simulation that adds one unit per violated
check cannot by itself turn $o(m)$ violations into a constant ratio; the proof of proximity
changes the scale of the violations before the cities are paid for. The simulation itself is
linear (Lemma 9.2): a fixed list of $Q$ ternary predicates becomes $(1,2)$-metrics on
$Q\le N\le BQ$ cities and common tours whose cost is $N$ plus the number of failed predicates.
This result is weaker than the direct analysis of selected tours, without amplification, which
reaches the factor $1.0088$ with size $\exp(\Omega(N))$
([](#thm-bounded-independence-lower-bounds-tsp)); it is included as a nice application of gap
amplification.

```{prf:theorem} Further applications
:label: thm-bounded-independence-lower-bounds-targets

(Theorem 10.1 of [@pelleriti2026formulation]) There are families with the following common
linear and semidefinite lower bounds of size $\exp(\kappa m^{41/44})$, $\kappa>0$, at the factors
indicated and all smaller factors down to one, where $0<u<v<1$ are the constants of the
amplifier:

| Family | Factor |
|---|---|
| Binary-weight independent set, clique and vertex cover on fixed graphs | $1+(v-u)/8$ |
| Binary-weight frequency-two set cover and pair hitting set on fixed systems | $1+(v-u)/8$ |
| Max-3-SAT with $8Q$ clauses; binary-weight Max-3-SAT on a fixed list | $(8-u)/(8-v)$ |
```

At a smaller factor the formulations approximate the optimum within that factor; such a
formulation also certifies the guarantees used at the factor indicated. These bounds are weaker than those of the direct reductions in the [applications](applications.md),
since gap amplification weakens the size lower bounds. They are cleaner, however: they follow
directly from gap amplification, as an alternative approach, for every target that can simulate
local equations exactly.

---
title: Association schemes and 2-dimensional Weisfeiler–Leman polynomial factoring
---

```{include} ../_generated/provenance/wl-polynomial-factoring.md
```

:::{note}
This entry formalizes algebraic and combinatorial results of Aurko Roy [@roy2014deterministic]
that relate deterministic univariate polynomial factoring over finite fields under the Extended
Riemann Hypothesis (ERH) to $2$-dimensional Weisfeiler–Leman refinement and association schemes.
Result numbers refer to arXiv v3.
:::

:::{admonition} Errata
:class: warning

- **Lemma 3.26.** Merely requiring that the family of neighborhoods $X/R$ partition $X$ is
  not sufficient. In the two-point scheme, take $R$ to consist of the off-diagonal color.
  The neighborhoods are the two singletons, but $R^*R=\{I\}$ is not contained in $R$.
  The [formalized statement](#thm-wl-polynomial-factoring-partition) requires the neighborhood
  relation to be an equivalence relation. In the partition formulation this amounts to also
  requiring $x\in xR$ for every $x$.
:::

## Split algebra and $2$-Sylow edge relations

Let $f(x) = \prod_{i=1}^n (x - \xi_i) \in \mathbb{F}[x]$ be a monic, square-free, completely
splitting polynomial with distinct roots $\xi_1, \dots, \xi_n \in \mathbb{F}$. By the Chinese
Remainder Theorem, the algebra $\mathcal{R} = \mathbb{F}[x]/(f)$ is isomorphic to $\mathbb{F}^n$
via evaluation at the roots, with primitive orthogonal idempotents $\mu_1, \dots, \mu_n$.

```{prf:theorem} Leading-coefficient zero-divisor criterion
:label: thm-wl-polynomial-factoring-zero-divisor

Let $P \in \mathbb{F}^n[y]$ be a nonzero polynomial with idempotent components
$P_1, \dots, P_n \in \mathbb{F}[y]$. If two components have different natural-number degrees
(`natDegree`, which is $0$ for the zero polynomial), then the leading coefficient
$a \in \mathbb{F}^n$ of $P$ is a non-trivial zero divisor: there are coordinates $u, v$
with $a_u = 0$ and $a_v \neq 0$.
```

```{prf:proof} of [](#thm-wl-polynomial-factoring-zero-divisor)
:nonumber:

Because $P \neq 0$, its leading coefficient $a$ has a nonzero coordinate $a_v$. Every component
has natural-number degree at most that of $P$. Since two component degrees differ, one component
$P_u$ has strictly smaller degree than $P$. Its coefficient at the degree of $P$ is therefore zero,
giving $a_u=0$.
```

Writing $p - 1 = 2^r w$ with $w$ odd, @roy2014deterministic partitions off-diagonal pairs of roots
into $2$-Sylow color relations $E_c = \{(i, j) : i \neq j,\; (\xi_i - \xi_j)^w = c\}$.

```{prf:lemma} Transpose closure of $2$-Sylow colors
:label: thm-wl-polynomial-factoring-two-sylow-transpose

For any odd natural number $w$ and any $c \in \mathbb{F}$, the transpose of $E_c$ is $E_{-c}$.
```

```{prf:proof} of [](#thm-wl-polynomial-factoring-two-sylow-transpose)
:nonumber:

Because $w$ is odd, $(\xi_i - \xi_j)^w = (-(\xi_j - \xi_i))^w = -(\xi_j - \xi_i)^w$, so
$(j, i) \in E_c$ if and only if $(i, j) \in E_{-c}$.
```

## Polynomial representation of matrix multiplication

For relations $S_1, S_2$ on $\{1, \dots, n\}$ with $\{0,1\}$ adjacency matrices $A_1, A_2$,
Chapter 3.2 of @roy2014deterministic encodes the matrix product $A_1 A_2$ at each root $\xi_j$
by the polynomial
$$
P_{S_1, S_2, j}(z) = \prod_{i : (j, i) \in S_1} \prod_{k : (i, k) \in S_2} \bigl(z - (\xi_j - \xi_k)\bigr).
$$

```{prf:theorem} Exact root multiplicity for polynomial matrix multiplication
:label: thm-wl-polynomial-factoring-root-mult

For distinct roots $\xi_1, \dots, \xi_n \in \mathbb{F}$ and any $j, k$, the multiplicity of
$\xi_j - \xi_k$ as a root of $P_{S_1, S_2, j}(z)$ equals $(A_1 A_2)_{j, k}$, where the matrix
product is taken over $\mathbb{N}$.
```

```{prf:proof} of [](#thm-wl-polynomial-factoring-root-mult)
:nonumber:

Root multiplicity over a field is additive over products of nonzero polynomials. Since the roots
$\xi_1, \dots, \xi_n$ are distinct, $\xi_j - \xi_{k'} = \xi_j - \xi_k$ holds if and only if
$k' = k$. Hence each pair $(i, k')$ with $(j, i) \in S_1$ and $(i, k') \in S_2$ contributes $1$
to the multiplicity when $k' = k$ and $0$ otherwise, summing to
$|\{i : (j, i) \in S_1 \land (i, k) \in S_2\}| = (A_1 A_2)_{j, k}$.
```

## Association schemes, closed subsets, and primitivity

```{prf:definition} Association scheme
:label: def-wl-polynomial-factoring-scheme

An *association scheme* $(X, S)$ on a finite non-empty set $X$ is a finite set $S$ of non-empty
binary relations partitioning $X \times X$ such that:
1. $S$ is closed under taking transposes ($s \in S \implies s^* \in S$),
2. the diagonal $I = \{(x, x) : x \in X\}$ belongs to $S$, and
3. for all $p, q, r \in S$ there is an intersection number $a_{pqr} \in \mathbb{N}$ such that
   $|\{y \in X : (x, y) \in p \land (y, z) \in q\}| = a_{pqr}$ for every $(x, z) \in r$.
```

A non-empty subset $R \subseteq S$ is *closed* if $R^* R \subseteq R$, where $R^* = \{s^* : s \in R\}$
and $r \in P Q$ iff $a_{pqr} \neq 0$ for some $p \in P, q \in Q$. Write
$xR = \{y \in X : \exists s \in R,\; (x, y) \in s\}$.

```{prf:lemma} Closed subsets correspond to partitions
:label: thm-wl-polynomial-factoring-partition

Let $(X, S)$ be an association scheme and $R \subseteq S$ be non-empty. Then $R$ is a closed subset
if and only if the relation $x \sim_R y \iff y \in xR$ is an equivalence relation on $X$.
```

```{prf:proof} of [](#thm-wl-polynomial-factoring-partition)
:nonumber:

If $R$ is closed, then $I \in R^* R \subseteq R$ gives reflexivity, $R^* = R^* I \subseteq R$
gives symmetry, and $R R = R^* R \subseteq R$ gives transitivity. Conversely, if $\sim_R$ is an
equivalence relation and $(x, y) \in p \in R^*$, $(y, z) \in q \in R$, $(x, z) \in r \in S$, then
symmetry and transitivity yield $z \in xR$, so $r$ coincides with a color in $R$ by disjointness.
```

An association scheme is *primitive* if its only closed subsets are $\{I\}$ and $S$. Writing $(R)$
for the intersection of all closed subsets containing $R$, the proof of Theorem 3.30
of @roy2014deterministic detects non-primitivity by testing singleton closures:

```{prf:theorem} Singleton-closure criterion for primitivity
:label: thm-wl-polynomial-factoring-primitive

An association scheme $(X, S)$ is primitive if and only if $(\{s\}) = S$ for every
$s \in S \setminus \{I\}$.
```

```{prf:proof} of [](#thm-wl-polynomial-factoring-primitive)
:nonumber:

If $(X, S)$ is primitive and $s \neq I$, then $(\{s\})$ is a closed subset strictly larger than
$\{I\}$ and hence equals $S$. Conversely, any closed subset $R \neq \{I\}$ contains some
$s \neq I$, so $S = (\{s\}) \subseteq R \subseteq S$.
```

Finally, for a transitive action of a group $G$ on a finite non-empty set $X$, the $2$-orbits
$G \cdot (x, y)$ form the *Schurian* association scheme (Example 3.22 and Lemma A.1 of
@roy2014deterministic).

```{prf:lemma} Primitivity of Schurian schemes
:label: thm-wl-polynomial-factoring-schurian

The Schurian association scheme of a transitive action of $G$ on $X$ is primitive if and only if
every $G$-invariant equivalence relation on $X$ is trivial (either equality or the universal
relation).
```

```{prf:proof} of [](#thm-wl-polynomial-factoring-schurian)
:nonumber:

Closed subsets $R$ of $(X, G//X)$ correspond bijectively via
[](#thm-wl-polynomial-factoring-partition) to $G$-invariant equivalence relations
$x \sim_R y \iff y \in xR$, with $\{I\}$ corresponding to equality and $G//X$ to the universal
relation.
```

## Coverage

The entry checks the six results above. It works directly in the split algebra $\mathbb{F}^n$;
the Chinese remainder identification is background. The formalization does not check the full
factoring procedure, the polynomial-time reduction of Theorem 3.30, or results depending on ERH.

## Lean formalization

```{literalinclude} ../../lean/Lemmata/WlPolynomialFactoring/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/wl-polynomial-factoring.md
```

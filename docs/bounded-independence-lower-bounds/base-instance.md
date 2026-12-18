---
title: Sources of bounded independence and the base instance
---

The [rank lower bound](#thm-bounded-independence-lower-bounds) needs two encodings whose strings
are $2d$-wise uniform, with $d$ as large as possible, ideally proportional to the length $m$ of
the strings. For lower bounds on formulations the encodings must, in addition, fit the problem:
the row strings must define sound instances, and the column strings must admit selected
solutions with small slack. We call the constructions *sources*: they provide the bounded
independence from which the hardness arises.

## Sparse linear maps

We identify a bit $b\in\mathbb F_2$ with the sign $(-1)^b$. A binary matrix $A$ with $m$ rows is
*independent through $t$* if no nonempty set of at most $t$ rows sums to zero.

```{prf:lemma} Linear maps
:label: lem-bounded-independence-lower-bounds-linear

(Lemma 5.1) If $A$ is independent through $t$, then for uniform $y$ the string $Ay$ is $t$-wise
uniform, and so is every translate $b+Ay$ by a fixed $b$.
```

Conversely, a dependence among at most $t$ rows would make the corresponding parity of $Ay$
constant. A row with exactly three ones is the left-hand side of an equation in exactly three
variables, an equation of Max-E3-LIN-2.

```{prf:lemma} Regular triples
:label: lem-bounded-independence-lower-bounds-regular

(Lemma 5.2) Let $L,n$ be positive integers and $d\ge0$ with $1024L^2d\le n$. There is an
$Ln\times3n$ binary matrix that is independent through $2d$, has three parts of $n$ variables,
one variable from each part in every row, and each variable in exactly $L$ rows.
```

The paper also uses a layered variant, for the tours of the [applications](applications.md): one
may prescribe $L$ layers of $n$ rows and require that every variable occur once in each layer.

```{prf:lemma} Explicit sparse matrices
:label: lem-bounded-independence-lower-bounds-explicit

(Lemma 5.3) For every fixed integer $k\ge1$ there are constants $c>0$, $g\ge2$ and $D_1$ and, for
every $i\ge0$, binary matrices $A_i$ with $m_i$ rows and $m_i/k$ columns, $g^i\le m_i\le
D_1g^i$, with six ones in every row and $6k$ ones in every column, which are independent through
$2\lfloor cm_i\rfloor$. Their rows come with a fixed partition into blocks of $k$, and $A_i$ can
be computed in time polynomial in $m_i$.
```

The explicit matrices are transposes of parity-check matrices of expander codes, by the method
of @sipser1996expander and @zemor2001expander. The formalization covers the independence of the
construction; the sizes and the running time are proved in the paper.

## Polynomial interpolation

```{prf:lemma} Reed–Solomon strings
:label: lem-bounded-independence-lower-bounds-rs

(Lemma 5.4) Let $\mathbb F_{2^h}$ be a finite field with distinct nodes $v_1,\ldots,v_K$, let
$\operatorname{bin}:\mathbb F_{2^h}\to\{0,1\}^h$ be a bijection, and let $b=(b_1,\ldots,b_K)$ be
a fixed word. If $P$ is a uniformly random polynomial of degree less than $k$, then the binary
string $(\operatorname{bin}(P(v_i)+b_i))_{i=1}^K$ of length $Kh$ is $k$-wise uniform.
```

## The base instance: Max-E3-LIN-2 with a fixed system matrix

An instance of Max-E3-LIN-2 with system matrix $A$, three ones per row, is a right-hand side
$b\in\mathbb F_2^m$; an assignment $y$ violates $\operatorname{wt}(b+Ay)=\operatorname{ham}(b,Ay)$
equations. We keep $A$ fixed and let only $b$ vary. On a translate of the image of $A$ that is
far from the image itself, the slack matrix for certifying many violated equations is the
[shifted Hamming matrix](#cor-bounded-independence-lower-bounds-hamming) with $u_x=b_x$ and
$v_y=Ay$.

```{prf:theorem} Max-E3-LIN-2 with a fixed system matrix
:label: thm-bounded-independence-lower-bounds-base

(Theorem 6.1) Let $0<\Delta<1/2$ and let $L$ be an integer with $L(1/2-\Delta)^2>3$. There are
constants $c,c'>0$ such that for every $n\ge1024L^2$ there are an $Ln\times3n$ matrix $A$ as in
[](#lem-bounded-independence-lower-bounds-regular), with distinct rows and independent through
$2d$ for some $d\ge n/(2048L^2)$, and a set $D$ of more than $\Delta m$ rows, $m=Ln$, such that
for every $T\subseteq D$
$$
\min_y\operatorname{wt}(\mathbf 1_T+Ay)=|T|.
$$
For $0<\eta\le|T|/m$ the nonnegative matrix indexed by $x,y\in\mathbb F_2^{3n}$,
$M_{xy}=\operatorname{wt}(\mathbf 1_T+A(x+y))/m-\eta$, satisfies
$\eta\exp(cm\eta^{3/2})\le c'\operatorname{rank}_+M$ and
$\eta\exp(cm\eta^{3/2})\le c'(\operatorname{rank}_{\rm psd}M)^2$.
```

```{prf:corollary} Fixed and vanishing fractions
:label: cor-bounded-independence-lower-bounds-linked

(Main Theorem 2, Corollary 6.2) For every $0<\Delta<1/2$ there is a sequence of system matrices
$A$ and sets $D$ as above such that, for linear and semidefinite formulations of the minimum
number of violated equations on the right-hand sides $\mathbf 1_T+Ax$:

1. for $T=D$, certifying the fraction $\eta=\Delta$ of violated equations requires size
   $\exp(\Omega(m))$;
2. for fixed $0<a<2/3$ and $0<\theta\le1$ and all large $m$ there is $T\subseteq D$ of size
   $\lfloor m^{1-a}\rfloor$ for which certifying the vanishing fraction $\eta=\theta|T|/m$
   requires size $\exp(\Omega(m^{1-3a/2}))$.
```

By [](#thm-bounded-independence-lower-bounds-base), the same holds for every fixed fraction
$0<\eta\le\Delta$. For $\Delta=\frac12-\varepsilon$ and $\eta=\varepsilon$, this is the extended formulation
counterpart of the optimal inapproximability theorem of @hastad2001some for Max-E3-LIN-2:
every instance has at most a fraction $\frac12+\varepsilon$ of satisfiable equations, while
certifying that at most a fraction $1-\varepsilon$ can be satisfied requires exponential size.
The statement is unconditional, but it concerns formulations rather than all algorithms, and it
holds for instances with one fixed system matrix. The analogous statement for the
sum-of-squares hierarchy, for random instances, is due to @grigoriev2001linear and
@schoenebeck2008linear. Part 2, where the gap tends to zero while the bound stays strongly
exponential, is the input of the [gap amplification](amplification.md).

The exponential ranks need exact factorizations: for $\eta=\Delta/2$ the same matrices have
multiplicative $(1+\varepsilon)$-approximations of polynomial nonnegative rank (Proposition 6.3).

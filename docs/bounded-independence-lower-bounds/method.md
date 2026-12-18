---
title: The technique
---

This page states the general results: the model of formulations, the rank lower bound with its
separating matrix and approximation theorem, the passage to formulations through selected
solutions, and the extension to products of cones. All results hold for linear and for
semidefinite formulations alike.

## Formulations and slack matrices

An optimization problem consists of instances $f$, feasible solutions $w$, real values
$\operatorname{val}_f(w)$ and a sign $\tau$, with $\tau=1$ for maximization and $\tau=-1$ for
minimization. What a formulation must certify is described by two real functions of the
instance, a *completeness guarantee* $C$ and a *soundness guarantee* $S$ with $\tau C\ge\tau S$
[@braun2015approximation; @braun2019affine]. An instance is *sound*
[](#def-extended-formulations-core-sound-instance) if $\tau\operatorname{val}_f(w)\le\tau S(f)$
for all $w$.

A *formulation with guarantees $(C,S)$* fixes a feasible region $P$, a point $p_w\in P$ for every
solution $w$, and an affine function $L_f$ for every sound instance $f$, such that

$$
L_f(p_w)=\operatorname{val}_f(w)\quad\text{for all }w,\qquad
\tau L_f(p)\le\tau C(f)\quad\text{for all }p\in P.
$$ (eq-bounded-independence-lower-bounds-formulation)

In a linear formulation $P$ is a polyhedron with $q$ inequalities
[](#def-extended-formulations-core-problem-lp-formulation); in a semidefinite formulation $P$ is
the set of points at which an affine map into the real symmetric matrices of order $q$ is
positive semidefinite [](#def-extended-formulations-core-problem-sdp-formulation). The least
sizes are $\operatorname{fc}_{\rm LP}(C,S)$ and $\operatorname{fc}_{\rm SDP}(C,S)$
([](#def-extended-formulations-core-fc-lp), [](#def-extended-formulations-core-fc-sdp)). The
points do not depend on the instance and the values at the points are exact; only the guarantee
over all of $P$ is approximate.

A formulation within factor $\alpha\ge1$ of a maximization problem, with $L_f\le\alpha\operatorname{OPT}_f$ on
$P$, has the guarantees $(C,S)$ whenever $C\ge\alpha S$; for minimization, $L_f\ge\operatorname{OPT}_f/\alpha$
gives the guarantees whenever $C\le S/\alpha$. At factor one, $C=S=\operatorname{OPT}$, these are exact
formulations, as in the classical theory of extended formulations. For constraint satisfaction
problems, $(c,s)$ stands for $C(f)=c|f|$ and $S(f)=s|f|$, where $|f|$ is the number of
constraints.

The *slack matrix* [](#def-extended-formulations-core-problem-slack) has rows indexed by the sound
instances, columns indexed by the solutions and entries $\tau(C(f)-\operatorname{val}_f(w))$.

```{prf:theorem} Factorization theorem
:label: thm-bounded-independence-lower-bounds-factorization

([@braun2019affine], Theorem 2.4) Let $f_x$ be sound instances and $w_y$ solutions, and let $M$ be
a matrix with
$$
M_{xy}=\lambda_x\,\tau\big(C(f_x)-\operatorname{val}_{f_x}(w_y)\big)+\mu_x,\qquad \lambda_x,\mu_x\ge0.
$$
Then $\operatorname{rank}_+M\le\operatorname{fc}_{\rm LP}(C,S)+1$ and
$\operatorname{rank}_{\rm psd}M\le\operatorname{fc}_{\rm SDP}(C,S)+1$.
```

In other words, lower bounds on the ranks of a *submatrix* of the slack matrix, with rows scaled
and shifted, are lower bounds for every formulation. Selecting solutions shrinks the inner set
and selecting sound instances enlarges the outer set of the polyhedral pair of
@braun2015approximation.

## The rank lower bound

Let $x\in X$ and $y\in Y$ be independent and uniform on finite sets. Maps $\phi:X\to\{-1,1\}^m$
and $\psi:Y\to\{-1,1\}^m$, the *row encoding* and the *column encoding*, turn them into random
strings, the row strings $\phi(x)$ and the column strings $\psi(y)$; a string may occur with any
multiplicity. A random string is *$t$-wise uniform* if its restriction to every set of at most
$t$ coordinates is uniform. The *noise operator* $T_\rho$, for $0<\rho<1$, averages a function
over independent flips of each coordinate with probability $(1-\rho)/2$; on characters,
$T_\rho\chi_S=\rho^{|S|}\chi_S$.

```{prf:theorem} Rank lower bound
:label: thm-bounded-independence-lower-bounds

(Main Theorem 1, Theorem 3.1) There are absolute constants $c_1,c_2>0$ with the following
property. Let the row strings $\phi(x)$ and the column strings $\psi(y)$ both be $2d$-wise
uniform. Let $M_{xy}=F_y(\phi(x))\le1$, where each $F_y$ is a polynomial on $\{-1,1\}^m$ of
degree at most $d$. If $\mathbb E_y(T_{\rho^2}F_y)(\psi(y))\le-\delta$ for some $0<\rho<1$ and
$\delta>0$, then
$$
\delta\exp\{c_1d(1-\rho)^{3/2}\}\le c_2\operatorname{rank}_+M
\quad\text{and}\quad
\delta\exp\{c_1d(1-\rho)^{3/2}\}\le c_2(\operatorname{rank}_{\rm psd}M)^2.
$$
```

A matrix of finite nonnegative or positive semidefinite rank has nonnegative entries, so the
entries lie in $[0,1]$ whenever a bound is claimed. Column $y$ of $M$ is the restriction of $F_y$
to the row strings; outside them $F_y$ may take any values, and the negative value is required at the column's own string, which need not be a row
string, after noise, and only on average over $y$. The polynomials are typically sums of
$k$-juntas, and the negative value usually comes from a shift; the crucial hypothesis is the
bounded independence of both families of strings. Bounded independence alone does not suffice:
without the shift, the matrices below have small nonnegative rank.

**The separation.** The proof exhibits one matrix built from the two encodings, the noise kernel
truncated at degree $d$,
$$
\mathcal K(x,y)=\sum_{|S|\le d}\rho^{2|S|}\chi_S(\phi(x))\chi_S(\psi(y)),
$$
and shows, with $\varepsilon=\exp\{-c_1d(1-\rho)^{3/2}\}$, that

$$
-c_2\,\varepsilon\min\{\operatorname{rank}_+M,(\operatorname{rank}_{\rm psd}M)^2\}
\;\le\;\mathbb E_{x,y}\mathcal K(x,y)M_{xy}\;=\;\mathbb E_y(T_{\rho^2}F_y)(\psi(y))\;\le\;-\delta.
$$ (eq-bounded-independence-lower-bounds-separation)

The identity uses only the uniformity of the row strings: by bounded independence, the
characters of degree at most $d$ are orthonormal under the distribution of $\phi(x)$. The first
inequality holds for every matrix with entries in $[0,1]$: the separating matrix sees a factor
only through its degree-$d$ projection, which by bounded independence pairs with polynomials of
degree at most $d$ as if the row strings were the whole cube. For nonnegative rank the first
inequality is the hyperplane separation bound of @rothvoss2013matching with $W=-\mathcal K$,
proved here from the positivity of the factors rather than from rectangles; for positive
semidefinite rank there are no rectangles, and the same proof applies.

```{prf:theorem} Approximation by positive semidefinite polynomials
:label: thm-bounded-independence-lower-bounds-approximation

(Theorem 3.4) There are absolute constants $c_1,c_2>0$ with the following property. Let
$Q:\{-1,1\}^m\to\mathbb S^r_+$, $0<\rho<1$ and $d\ge1$. There is a matrix-valued polynomial
$P$ of degree at most $d$ whose values at all points of the cube are positive semidefinite, with
$$
\|T_\rho Q-P\|_{2,\mathrm F}\le c_2\,r\exp\{-c_1d(1-\rho)^{3/2}\}\,\|Q\|_{2,\mathrm{op}}.
$$
```

Truncating the expansion of $T_\rho Q$ at degree $d$ would give a small error, but the truncation
need not be positive semidefinite. The theorem keeps positivity at every point of the cube; its
proof builds on the decomposition and correction of @kothari2026exponential, with explicit
dependence on the noise as it tends to zero. The case $r=1$ is all that nonnegative rank and
linear formulations need.

```{prf:example} The running example
:label: ex-bounded-independence-lower-bounds-hamming

For strings $u_x,v_y\in\{-1,1\}^m$ and $0<\eta\le1$, the *shifted Hamming matrix* is
$M_{xy}=\operatorname{ham}(u_x,v_y)/m-\eta$. Without the shift its nonnegative rank is at most
$2m$, and its ordinary rank is at most $m+1$ for every $\eta$. With
$F_y(z)=\tfrac12-\eta-\langle z,v_y\rangle/(2m)$, a polynomial of degree one, the noisy value at
the column's own string is $(T_{\rho^2}F_y)(v_y)=\tfrac12-\eta-\rho^2/2$, which for
$\rho=1-\eta/2$ equals $-\eta/2-\eta^2/8$.
```

```{prf:corollary} Shifted Hamming matrices
:label: cor-bounded-independence-lower-bounds-hamming

(Corollary 3.6) There are absolute constants $c_1,c_2>0$ such that, if the strings $u_x$ and $v_y$
are $2d$-wise uniform, $d\ge1$ and $0<\eta\le1$, the shifted Hamming matrix $M$ satisfies
$$
\eta\exp(c_1d\,\eta^{3/2})\le c_2\operatorname{rank}_+M
\quad\text{and}\quad
\eta\exp(c_1d\,\eta^{3/2})\le c_2(\operatorname{rank}_{\rm psd}M)^2.
$$
```

The polynomials have degree one; the large parameter $d$ comes from the independence of the two
families of strings, not from the degree needed to express the polynomials.

## Selected solutions

In applications the slack of an arbitrary solution may depend on the instance in a complicated
way. The rank lower bound needs its hypothesis only for one *selected solution* $w_y$ per column
string. A column string need not specify an instance on which a guarantee is required: all that
matters is that $w_y$ is feasible, so that it has a point in the formulation, independent of the
instance. If its slack is a sum of $k$-juntas of the instance's string, noise changes it only
slightly.

```{prf:theorem} Lower bound from selected solutions
:label: thm-bounded-independence-lower-bounds-selected

(Theorem 4.2) Let $\phi(x)$ and $\psi(y)$ be $2d$-wise uniform. Suppose that for every $x$ there
are a sound instance $f_x$ and numbers $\lambda_x,\mu_x\ge0$, and for every $y$ a solution $w_y$,
such that
$$
\lambda_x\,\tau\big(C(f_x)-\operatorname{val}_{f_x}(w_y)\big)+\mu_x=F_y(\phi(x))\le1,\qquad
F_y=a_y+\sum_jh_{yj},\qquad\sum_j\operatorname{osc}(h_{yj})\le1,
$$
where $a_y$ is a constant and each $h_{yj}$ is a $k$-junta, $1\le k\le d$. If
$\mathbb E_yF_y(\psi(y))\le-\delta$ for some $0<\delta\le1$, then for absolute constants
$c_1,c_2>0$
$$
\delta\exp\big(c_1d(\delta/k)^{3/2}\big)\le c_2\big(\operatorname{fc}_{\rm LP}(C,S)+1\big)
\quad\text{and}\quad
\delta\exp\big(c_1d(\delta/k)^{3/2}\big)\le c_2\big(\operatorname{fc}_{\rm SDP}(C,S)+1\big)^2.
$$
```

Every application provides three things: encodings with bounded independence, from one of the
[sources](base-instance.md); a proof that the instances given by the row strings are sound; and
selected solutions that beat the guarantee on their own instances, with slacks that are sums of
$k$-juntas on all instances.

## Products of cones

```{prf:corollary} Products of semidefinite cones
:label: cor-bounded-independence-lower-bounds-blocks

(Corollary 4.4) Under the hypotheses of [](#thm-bounded-independence-lower-bounds-selected), every
semidefinite formulation with guarantees $(C,S)$ whose affine map takes values in block-diagonal
matrices with diagonal blocks of orders $r_1,\ldots,r_t$ satisfies
$$
\delta\exp\big(c_1d(\delta/k)^{3/2}\big)\le c_2\Big(1+\sum_{i=1}^tr_i^2\Big).
$$
```

Linear programs are the case of blocks of order one. A Lorentz cone
$\{(x,z)\in\mathbb R^n\times\mathbb R:\|x\|\le z\}$ is the projection of the set of all $(x,z,a)$
with $\sum_ia_i\le z$ and the $2\times2$ matrices with rows $(a_i,x_i)$ and $(x_i,z)$ positive
semidefinite. So a formulation with $q$ linear inequalities and Lorentz cones of total dimension
$D$ obeys the bound with $1+q+4D$: all lower bounds of this entry hold for second-order cone
formulations as well. For blocks of a fixed order, exponential bounds for the cut polytope are
due to @fawzi2013exponential.

## Relation to symmetric lower bounds

The proof follows the pattern of the orbit criterion for symmetric extended formulations
[@braun2012algebraic], as in the lower bound for the spanning tree polytope of
@pokutta2026approximate ([](#cor-spanning-tree-symmetric-ef-exact-lp)). There, small orbits make
the slack of each inequality constant on orbits, a signed combination of trees that is
nonnegative on every orbit lies in the polytope, and an explicit one violates a triangle
inequality. Here the separating matrix takes the place of the signed combination, the degree-$d$
projections of the factors take the place of the orbit sums, bounded independence takes the
place of the small orbits, and the negative noisy values take the place of the violated
inequality. No symmetry is assumed; the approximation theorem replaces exact invariance, and the
error is paid once per factor, which yields a bound on the rank instead of a contradiction.

## Limits: perfect matching

The technique does not give the exponential lower bounds for perfect matching
[@rothvoss2013matching; @braun2015matching; @openai2026shifted]. In the natural encoding the
column of a matching is a sum of $N/2$ two-juntas whose minimum is one unit below its average
scale, so the margin is $\delta\le2/N$ and the exponent $d(\delta/k)^{3/2}$ is $O(N^{-1/2})$.
This is not only a matter of encoding: maximum-weight matching with nonnegative weights has
formulations within factor $1+\varepsilon$ with $N^{O(1/\varepsilon)}$ inequalities
[@braun2015matching], so exponential lower bounds hold only at gaps of order $1/N$, where the
bounds here degrade.

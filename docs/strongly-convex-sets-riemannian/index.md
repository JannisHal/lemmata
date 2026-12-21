---
title: "Strong convexity of sets in Riemannian manifolds [formalization]"
numbering:
  headings: false
---

```{include} ../_generated/provenance/strongly-convex-sets-riemannian.md
```

:::{note}
This entry formalizes results of the paper *Strong Convexity of Sets in Riemannian Manifolds*
by Damien Scieur, David Martínez-Rubio, Thomas Kerdreux, Alexandre d'Aspremont and Sebastian
Pokutta [@scieur2023strong]: the characterization of strongly convex sets in Hilbert spaces
(Proposition 3.1), the four notions of strong convexity of sets and the relations between them
(Definitions 3.2 to 3.5 and Propositions 4.1 to 4.3), the gradient bound and the strong
convexity of sublevel sets (Lemma 5.1 and Theorem 5.2) with the example of the unit sphere,
the double exponential map and the approximate scaling inequality (Definitions 6.1 and 6.2,
Proposition 6.3 and Proposition A.1), the linear convergence of the Riemannian Frank–Wolfe
algorithm (Theorems 7.1 and 7.2), and the linear minimization oracle over a ball of the
sphere (Theorem 9.1 and Propositions 9.2 and 9.3). Several statements are corrected; see the
errata below. The setting is that of
[Riemannian optimization: the core](../riemannian-optimization-core/index.md): a uniquely
geodesic space with tangent spaces, a logarithm, geodesics and a parallel transport. The sphere
and hyperbolic space are those of
[Spaces of constant curvature](../constant-curvature-spaces/index.md). Numbers refer to version
3 of the arXiv preprint.
:::

:::{admonition} Errata
:class: warning

**Lemma 5.1.** The lemma bounds $\|\nabla f(x)\|$ by $\sqrt{2 L (f(x) - f(x^\ast))}$ for a
minimizer $x^\ast$ of $f$ over a closed convex subset $\mathcal{C}$. This is false: on
$\mathcal{C} = [0, 1]$ the function $f(x) = x$ is convex and $L$-smooth for every $L \ge 0$ and
minimized at $0$, where its gradient is $1$
([](#prop-strongly-convex-sets-riemannian-constrained-minimizer)). It is also false when the
smoothness is measured with a distance $d$ other than that of the manifold, as in
Theorem 5.2, even for an unconstrained minimizer with gradient zero: on the real line with
$d(x, y) = 2|x - y|$ the function $x^2/2$ is smooth with $L = 1/4$, and its gradient at $1$
exceeds $\sqrt{2 L (f(1) - f(0))} = 1/2$
([](#prop-strongly-convex-sets-riemannian-distance-factor)). The proof compares Fenchel
conjugates of functions defined only on $\mathcal{C}$ but takes the supremum of the quadratic
upper model over the whole tangent space, and it identifies $d(x, \operatorname{Exp}_x Z)$ with
$\|Z\|$. With smoothness on the whole space, an exponential map and $d \le L_{\mathcal{M}}
\|\operatorname{Exp}^{-1}\|$ the bound holds with the extra factor $L_{\mathcal{M}}^2$
([](#lem-strongly-convex-sets-riemannian-gradient-bound)).

**Theorem 5.2.** Its proof uses Lemma 5.1 at the points of the geodesic and the smoothness of
$f$ between such a point and the points of the ball around it, which need not lie in the set
where $f$ is assumed smooth. The checked version assumes the gradient bound and smoothness on
a set containing these balls; with the distance of the space it gives the modulus
$\mu / (2\sqrt{2 s L})$ of the paper, without the strict convexity of the sublevel set
([](#thm-strongly-convex-sets-riemannian-sublevel),
[](#thm-strongly-convex-sets-riemannian-sublevel-distance)). Whether the printed theorem itself
fails is left open.

**Proposition 4.2.** The statement assumes a Riemannian manifold, but the proof uses the cosine
inequality of a Cartan–Hadamard manifold, and the summary diagram marks the implication
"Hadamard". The proposition holds without a curvature assumption, by applying the Riemannian
strong convexity at the point of the geodesic instead of its start
([](#prop-strongly-convex-sets-riemannian-riemannian-geodesic)).

**Proposition 6.3.** The proof gives
$\langle w, \operatorname{Exp}_x^{-1}(v) \rangle \ge \tfrac{\alpha}{2} \|w\| d(x, v)^2 +
2 \langle w, r(x) \rangle$, not the inequality with $\alpha$ and $\langle w, r(x) \rangle$
that the proposition states through Definition 6.2: the step from
$\langle w, \operatorname{Exp}_x^{-1}(v) \rangle \ge \tfrac12 \langle w,
\operatorname{Exp}_x^{-1}(v) \rangle + \dots$ halves the modulus and doubles the residual
([](#prop-strongly-convex-sets-riemannian-double-approx)). The same halving occurs in
Proposition A.1, whose statement does not name the modulus. Using the points
$\gamma(t)$ for $t \to 1$ instead of $t = 1/2$ recovers the full modulus
([](#prop-strongly-convex-sets-riemannian-double-limit),
[](#prop-strongly-convex-sets-riemannian-flat)).

**Theorem 7.2.** The proof uses Proposition 6.3 with the modulus $\alpha$; it bounds
$\|\nabla f(x_t)\|$ by $\delta L$, which does not follow from the hypotheses since the
unconstrained minimizer lies outside $\mathcal{C}$; and with
$s^\ast = (\alpha c - \delta L \tilde C d(x_t, v_t)^2)/L \lt \alpha c / L$ it concludes
$h_t (1 - s^\ast/2) \le (1 - \alpha c/(2L)) h_t$, which is the wrong direction. Moreover its
growth condition $\|R_x(u, w)\| \le C \max\{\|u\|^2 \|w\|, \|w\|^2 \|u\|\}$ for all tangent
vectors fails on every sphere, including that of the experiment: for $u = 0$ and $\|w\| = 2\pi$
the double exponential map returns $x$, so $R_x(0, w) = -w \ne 0$
([](#prop-strongly-convex-sets-riemannian-sphere-residual)). With the growth condition at the
vectors that occur, the rate $\max\{1/2, 1 - (1 - \eta) \alpha c / (2 L)\}$ holds once
$C d(x_t, v_t)^2 \le \eta$, for any $\eta \le 1$, with no bound on the gradient
([](#thm-strongly-convex-sets-riemannian-rfw-double)).

**Proposition 9.3.** The formula for the exit time $\alpha(\phi)$ has
$c = 1 - 2 \sin(r/2)$ in place of $c = 1 - 2\sin^2(r/2) = \cos r$, and its derivation writes
$4 \sin^2(r/2)$ on the right of $a \cos \alpha + b \sin \alpha = c$. At the center of a ball of
radius $\pi/3$ the printed formula gives $\pi/2$ instead of $\pi/3$
([](#prop-strongly-convex-sets-riemannian-printed-exit)). The code of the experiment uses
$\cos r$. The corrected formula is checked in
[](#prop-strongly-convex-sets-riemannian-exit-time).

**Theorem 9.1.** The proof averages two solutions in the tangent space, which needs the
preimage of the ball under $\operatorname{Exp}_x$ to be convex, and it is not shown to be. For
$x = x_0$ and $v = 0$ the set $\Gamma$ is empty, although every point of the ball is a solution.
On the sphere and in hyperbolic space the reduction to the plane, also in the degenerate case
where $v$ is a multiple of $\log_x x_0$, is checked with a different argument
([](#thm-strongly-convex-sets-riemannian-lmo-plane), [](#thm-strongly-convex-sets-riemannian-lmo-cap),
[](#thm-strongly-convex-sets-riemannian-hyp-lmo)).

**Typographical errors.** In Algorithm 1 the oracle should minimize
$\langle \nabla f(x_t), \operatorname{Exp}_{x_t}^{-1}(v) \rangle$; with the printed maximum the
short step is always $0$. In the proof of Theorem 7.1 the inequality given by the optimality of
$v_t$ is reversed, and in Theorem 7.1 $\operatorname{argmin}$ should be $\min$.
:::

The paper studies sets $\mathcal{C}$ in a Riemannian manifold that are compact and uniquely
geodesically convex, and it measures strong convexity with a distance function $d$ that may
differ from the Riemannian distance, subject to the equivalence
$\ell_{\mathcal M} \|\operatorname{Exp}_x^{-1}(y)\| \le d(x, y) \le L_{\mathcal M}
\|\operatorname{Exp}_x^{-1}(y)\|$ (Assumption 2.9). Here the manifold is a geodesic space $M$
of the core: a metric space with an inner product space $T_x M$ at every point, a logarithm
$\log_x \colon M \to T_x M$ with $\|\log_x y\| = d(x, y)$, points $\gamma_{xy}(t)$ of geodesics
and a parallel transport $\Gamma_x^y$. The logarithm plays the role of the restricted inverse
$\operatorname{Exp}_x^{-1}$ of Remark 1, and the statement that $\operatorname{Exp}_x(z)$
"exists and is in $\mathcal{C}$" becomes that $z$ is the logarithm at $x$ of a point of
$\mathcal{C}$. Where a statement needs the exponential of every tangent vector, $M$ is assumed
to have an exponential map in the sense of the core. Compactness of $\mathcal{C}$ is not used:
the oracles and minimizers are hypotheses where the paper takes them from compactness. On
compact sets with continuous logarithms they exist
([](#thm-strongly-convex-sets-riemannian-rfw-compact)).

## Strongly convex sets in Hilbert spaces

```{prf:definition} Strongly convex sets
:label: def-strongly-convex-sets-riemannian-euclid-strong
:nonumber:

A set $K$ of a real inner product space is *$\alpha$-strongly convex* if for all $p, q \in K$,
$t \in [0, 1]$ and $z$ with $\|z\| \le \alpha t (1 - t) \|p - q\|^2$, the point
$(1 - t) p + t q + z$ lies in $K$.
```

```{prf:definition} The scaling inequality
:label: def-strongly-convex-sets-riemannian-euclid-scaling
:nonumber:

A set $K$ satisfies the *scaling inequality* with $\alpha$ if, whenever $v \in K$ maximizes
$\langle w, \cdot \rangle$ on $K$, $\langle w, v - x \rangle \ge \alpha \|w\| \|v - x\|^2$ for
all $x \in K$.
```

The paper states the first property with $\|z\| = 1$ in place of the ball, which for convex sets
is the same; the ball form contains convexity ($z = 0$). The second is the form of the scaling
inequality with maximizers (equation (3.3)); for convex sets a point $v$ maximizes
$\langle w, \cdot \rangle$ exactly when $w$ lies in the normal cone at $v$.

```{prf:proposition} Strong convexity and the scaling inequality
:label: prop-strongly-convex-sets-riemannian-hilbert
:nonumber:

An $\alpha$-strongly convex set with $\alpha \ge 0$ satisfies the scaling inequality with
$\alpha$. A closed convex set of a complete real inner product space with $\alpha \gt 0$ is
$\alpha$-strongly convex if and only if it satisfies the scaling inequality with $\alpha$.
```

This is Proposition 3.1, which the paper cites from @goncharov2017strong for compact convex
sets in $\mathbb{R}^n$; here the space may have infinite dimension. For the first part let
$v$ maximize $\langle w, \cdot \rangle$ and $x \in K$. For $t \lt 1$ the point
$(1 - t) x + t v + \alpha t (1 - t) \|x - v\|^2 \, w / \|w\|$ lies in $K$, so its value is at most
$\langle w, v \rangle$, which gives $\langle w, v - x \rangle \ge \alpha t \|w\| \|v - x\|^2$;
let $t \to 1$. For the converse, the scaling inequality at a maximizer $v$ with $w \ne 0$ says
that $K$ lies in the ball of radius $R = 1/(2\alpha)$ around $v - R\, w/\|w\|$. A point $y$
outside $K$ lies outside the ball obtained from its projection $v$ onto $K$ and $w = y - v$. And
a ball of radius $R$ is $1/(2R)$-strongly convex: for $p$, $q$ in it,
$\|(1-t)p + tq - c\|^2 \le R^2 - t(1-t)\|p - q\|^2$ and
$\sqrt{R^2 - a} \le R - a/(2R)$.

## Four notions of strong convexity

Let $d$ be a function on pairs of points, the distance with respect to which strong convexity
is measured.

```{prf:definition} Equivalence of distances
:label: def-strongly-convex-sets-riemannian-distance-equivalence
:nonumber:

The function $d$ satisfies the *equivalence of distances* with $\ell$ and $L$ if
$\ell \|\log_x y\| \le d(x, y) \le L \|\log_x y\|$ for all points $x$ and $y$.
```

```{prf:definition} Geodesic strong convexity
:label: def-strongly-convex-sets-riemannian-geodesic
:nonumber:

A set $C$ is *geodesically $\alpha$-strongly convex* with respect to $d$ if for $x, y \in C$ and
$t \in [0, 1]$ every point $z$ with $d(\gamma_{xy}(t), z) \le \alpha t (1 - t) d(x, y)^2$ lies in
$C$.
```

```{prf:definition} Riemannian strong convexity
:label: def-strongly-convex-sets-riemannian-riemannian
:nonumber:

A set $C$ is *Riemannian $\alpha$-strongly convex* if for every $x \in C$ the set
$\log_x C \subseteq T_x M$ is $\alpha$-strongly convex.
```

```{prf:definition} Double geodesic strong convexity
:label: def-strongly-convex-sets-riemannian-double
:nonumber:

A set $C$ is *double geodesically $\alpha$-strongly convex* with respect to $d$ if for
$x, y \in C$, $t \in [0, 1]$ and every tangent vector $z$ at $\gamma_{xy}(t)$ with
$\|z\| \le \alpha t (1 - t) d(x, y)^2$, some point of $C$ has the logarithm $z$ at
$\gamma_{xy}(t)$: the point $\exp_{\gamma_{xy}(t)} z$ exists and lies in $C$.
```

```{prf:definition} The Riemannian scaling inequality
:label: def-strongly-convex-sets-riemannian-scaling
:nonumber:

A set $C$ satisfies the *Riemannian scaling inequality* with $\alpha$ if for $x \in C$, a tangent
vector $w$ at $x$ and a point $v \in C$ maximizing $\langle w, \log_x \cdot \rangle$ on $C$,
$\langle w, \log_x v \rangle \ge \alpha \|w\| \|\log_x v\|^2$.
```

These are Definitions 3.2 to 3.5. The ball of the first definition is a ball of $M$: geodesic
strong convexity depends on the space around $C$, and the whole space is geodesically
$\alpha$-strongly convex for every $\alpha$.

## How the notions are related

```{prf:proposition} Riemannian strong convexity gives the scaling inequality
:label: prop-strongly-convex-sets-riemannian-riemannian-scaling
:nonumber:

A Riemannian $\alpha$-strongly convex set with $\alpha \ge 0$ satisfies the Riemannian scaling
inequality with $\alpha$.
```

This is Proposition 4.1: apply the first part of the previous proposition to $\log_x C$, which
contains $\log_x x = 0$ and in which $\log_x v$ maximizes $\langle w, \cdot \rangle$.

```{prf:proposition} Riemannian strong convexity gives geodesic strong convexity
:label: prop-strongly-convex-sets-riemannian-riemannian-geodesic
:nonumber:

Let $d$ satisfy the equivalence of distances with $\ell, L \gt 0$ and let $\alpha \ge 0$. A
Riemannian $\alpha$-strongly convex set is geodesically $\alpha \ell / L^2$-strongly convex with
respect to $d$.
```

The constant is that of Proposition 4.2, and no curvature hypothesis is needed. Let
$m = \gamma_{xy}(t)$, which lies in $C$ because $\log_x C$ is convex. The vectors
$p = \log_m x$ and $q = \log_m y$ of $\log_m C$ satisfy $(1 - t) p + t q = 0$, by the laws of
a geodesic space, and $\|p - q\| = d(x, y)$, because they point in opposite directions and
have the lengths $t\, d(x, y)$ and $(1 - t)\, d(x, y)$. If
$d(m, z) \le \alpha \ell L^{-2} t (1 - t) d(x, y)^2$, then
$\|\log_m z\| \le \alpha t (1 - t) \|p - q\|^2$, so $\log_m z \in \log_m C$ by the strong
convexity of $\log_m C$, and $z \in C$ because $\log_m$ is injective. The paper argues in
$T_x M$ instead, where it needs $\|\log_x z - \log_x m\| \le \|\log_m z\|$, the cosine inequality
of nonpositive curvature.

```{prf:proposition} Geodesic and double geodesic strong convexity
:label: prop-strongly-convex-sets-riemannian-geodesic-double
:nonumber:

Let $d$ satisfy the equivalence of distances with $\ell$ and $L$. If $\ell \gt 0$, a double
geodesically $\alpha$-strongly convex set is geodesically $\ell \alpha$-strongly convex. If
$M$ has an exponential map and $L \gt 0$, a geodesically $\alpha$-strongly convex set is double
geodesically $\alpha / L$-strongly convex.
```

This is Proposition 4.3, for which the paper assumes a complete manifold. Without an exponential
map the second part fails.

```{prf:proposition} Double geodesic strong convexity needs the exponential map
:label: prop-strongly-convex-sets-riemannian-cap-needs-exp
:nonumber:

Let $x \ne y$ be points of a cap of radius less than $\pi/2$ of the sphere, and
$\alpha d(x, y)^2 \ge 4 \pi$. The whole cap is geodesically $\alpha$-strongly convex but not
double geodesically $\alpha$-strongly convex.
```

At the midpoint $m$ of the geodesic the tangent vector of norm $\pi$ in the direction of
$\log_m x$ has norm at most $\alpha d(x, y)^2/4$, but it is not the logarithm of a point of the
cap, since all distances in the cap are less than $\pi$.

## Sublevel sets

The paper defines smoothness and strong convexity of functions with respect to $d$
(Definitions 2.7 and 2.8).

```{prf:definition} Smoothness with respect to a distance
:label: def-strongly-convex-sets-riemannian-smooth
:nonumber:

A function $f$ with a gradient field $\nabla f$ is *$L$-smooth with respect to $d$* on $X$ if
$f(y) \le f(x) + \langle \nabla f(x), \log_x y \rangle + \tfrac{L}{2} d(x, y)^2$ for
$x, y \in X$.
```

```{prf:definition} Strong convexity of functions with respect to a distance
:label: def-strongly-convex-sets-riemannian-strongly-convex-function
:nonumber:

A function $f$ is *$\mu$-strongly convex with respect to $d$* on $X$ if
$f(\gamma_{xy}(t)) \le (1 - t) f(x) + t f(y) - \tfrac{\mu}{2} t (1 - t) d(x, y)^2$ for
$x, y \in X$ and $t \in [0, 1]$.
```

Definition 2.8 bounds the absolute value of the difference; only the upper bound is used.

```{prf:proposition} Lemma 5.1 fails for a constrained minimizer
:label: prop-strongly-convex-sets-riemannian-constrained-minimizer
:nonumber:

For every $L \ge 0$, the function $f(x) = x$ on $[0, 1] \subset \mathbb{R}$ with the gradient
$1$ is $L$-smooth and convex on $[0, 1]$, and $0$ minimizes it on $[0, 1]$, but
$\|\nabla f(0)\| = 1 \gt \sqrt{2 L (f(0) - f(0))}$.
```

```{prf:proposition} Lemma 5.1 fails for another distance
:label: prop-strongly-convex-sets-riemannian-distance-factor
:nonumber:

On $\mathbb{R}$ with $d(x, y) = 2 |x - y|$, which satisfies the equivalence of distances with
$\ell = L = 2$, the function $x^2/2$ with the gradient $x$ is $1/4$-smooth with respect to $d$
and has the minimum $0$, but at $x = 1$ its gradient is
$1 \gt \sqrt{2 \cdot \tfrac14 \cdot (f(1) - f(0))} = \tfrac12$.
```

```{prf:lemma} The gradient bound
:label: lem-strongly-convex-sets-riemannian-gradient-bound
:nonumber:

Let $M$ have an exponential map, let $d$ satisfy the equivalence of distances with $\ell \ge 0$
and $L_0 \gt 0$, let $f$ be $L$-smooth with respect to $d$ on $M$ with $L \gt 0$, and
$m \le f$. Then $\|\nabla f(x)\|^2 \le 2 L L_0^2 (f(x) - m)$ for every $x$.
```

The point $y = \exp_x(-\nabla f(x) / (L L_0^2))$ satisfies
$m \le f(y) \le f(x) - \|\nabla f(x)\|^2 / (2 L L_0^2)$. For $d$ the distance of $M$ this is
Lemma 5.1 with a global lower bound $m$ in place of the minimum over $\mathcal{C}$.

```{prf:theorem} Sublevel sets are geodesically strongly convex
:label: thm-strongly-convex-sets-riemannian-sublevel
:nonumber:

Let $Q = \{x : f(x) \le f^\ast + s\}$ with $s \gt 0$, and $\alpha = \mu / (4 K \sqrt{s})$ with
$K \gt 0$. Suppose that $d \ge \ell \|\log\|$ with $\ell \gt 0$; that $f$ is $\mu$-strongly convex
with respect to $d$ on $Q$, $\mu \ge 0$, and $f \ge f^\ast$ on $Q$; that
$\|\nabla f(x)\| \le 2 \ell K \sqrt{f(x) - f^\ast}$ on $Q$; and that
$f(z) \le f(x) + \langle \nabla f(x), \log_x z \rangle + \tfrac{L}{2} d(x, z)^2$ with
$L \le 2 K^2$ for $x \in Q$ and $z$ in a set $N$ that contains every $z$ with
$d(\gamma_{xy}(t), z) \le \alpha t (1 - t) d(x, y)^2$ for $x, y \in Q$ and $t \in [0, 1]$. Then
$Q$ is geodesically $\alpha$-strongly convex with respect to $d$.
```

```{prf:theorem} Sublevel sets with the distance of the space
:label: thm-strongly-convex-sets-riemannian-sublevel-distance
:nonumber:

Let $M$ have an exponential map, let $f$ be $L$-smooth on $M$ with $L \gt 0$, $f \ge f^\ast$,
and let $f$ be $\mu$-strongly convex on $Q = \{x : f(x) \le f^\ast + s\}$, $s \gt 0$,
$\mu \ge 0$. Then $Q$ is geodesically strongly convex with the modulus
$\mu / (2 \sqrt{2 s L})$.
```

The proof is that of Theorem 5.2. At $\gamma = \gamma_{xy}(t)$ strong convexity gives
$f(\gamma) - f^\ast \le s - e$ with $e = \tfrac{\mu}{2} t (1 - t) d(x, y)^2$, and for $z$ in the
ball around $\gamma$, with $\delta = d(\gamma, z)$, smoothness and the gradient bound give
$f(z) - f^\ast \le (\sqrt{f(\gamma) - f^\ast} + K \delta)^2$. Since
$\sqrt{s - e} \le \sqrt{s} - e/(2\sqrt{s})$ and $K \delta \le e / (2 \sqrt s)$, this is at most
$s$. The second theorem takes $K = \sqrt{L/2}$, $\ell = 1$ and $N = M$, with the gradient bound
of the lemma; it gives the modulus of Theorem 5.2 with $\ell_{\mathcal M} = 1$, and no
assumption of strict convexity of $Q$ is needed. For another distance, the lemma gives
$K = (L_0 / \ell) \sqrt{L/2}$ and the modulus $\mu \ell / (2 L_0 \sqrt{2 s L})$.

The examples after Theorem 5.2 are balls. In a cap, which has no exponential map, the gradient
bound for $f = \tfrac12 d(\cdot, p)^2$ holds with equality, $\|\nabla f\| = d(\cdot, p)$.

```{prf:corollary} Balls in a cap of the sphere
:label: cor-strongly-convex-sets-riemannian-sphere-balls
:nonumber:

In a cap of radius less than $\pi/2$ of the sphere, the ball of radius $\rho \in (0, \pi/2)$
around a point is geodesically $\tfrac12 \cot \rho$-strongly convex with respect to the angular
distance.
```

```{prf:corollary} Balls in hyperbolic space
:label: cor-strongly-convex-sets-riemannian-hyperbolic-balls
:nonumber:

In hyperbolic space of curvature $-1$, the ball of radius $\rho \gt 0$ around a point is
geodesically $1/(2 \rho \sqrt{\zeta_{3\rho/2}})$-strongly convex, with
$\zeta_r = r \coth r$.
```

For the cap, $f = \tfrac12 d(\cdot, p)^2$ is $1$-smooth on the whole cap and
$\rho \cot \rho$-strongly convex on the ball, by the comparison inequalities for curvature $1$,
and $K = \sqrt{1/2}$ gives $\alpha = \rho \cot \rho / (2 \rho)$. The unit-sphere example of
the paper, with $f = d^2(x_0, \cdot)$ and $s \lt (\pi/2)^2$, is the ball of radius
$\rho = \sqrt{s}$. The points at the distance $\alpha t (1 - t) d(x, y)^2$ from the geodesic are
within $\rho (1 + \tfrac12 \rho \cot \rho) \le \tfrac32 \rho$ of $p$, so for $\rho \lt \pi/3$ they
lie in the cap of radius $\tfrac32 \rho$ around $p$, and the corollary for that cap is the
statement on the whole sphere. In hyperbolic space $f$ is $1$-strongly convex and $\zeta_{3\rho/2}$-smooth on
the ball of radius $3\rho/2$, which contains the balls of the theorem. The paper's second
example, balls of symmetric positive definite matrices, is a Cartan–Hadamard manifold not
constructed here.

## The double exponential map

```{prf:definition} The double exponential map
:label: def-strongly-convex-sets-riemannian-double-exp
:nonumber:

In a space with an exponential map, $\exp_x(u, w) = \exp_{\exp_x u}(\Gamma_x^{\exp_x u} w)$ for
tangent vectors $u$, $w$ at $x$.
```

```{prf:definition} The residual of the exponential map operator
:label: def-strongly-convex-sets-riemannian-residual
:nonumber:

The *residual* is $R_x(u, w) = \log_x(\exp_x(u, w)) - u - w$, so that
$\exp_x(u, w) = \exp_x(u + w + R_x(u, w))$.
```

The operator $h_x(u, w)$ of Definition 6.1 is $\log_x(\exp_x(u, w)) = u + w + R_x(u, w)$.

```{prf:definition} The approximate scaling inequality
:label: def-strongly-convex-sets-riemannian-approximate-scaling
:nonumber:

A set $C$ satisfies the *approximate scaling inequality* with respect to $d$ with $\alpha$ and the
residual $r$ if for $x \in C$, a tangent vector $w$ at $x$ and a maximizer $v \in C$ of
$\langle w, \log_x \cdot \rangle$, $\langle w, \log_x v \rangle \ge \alpha \|w\| d(v, x)^2 +
\langle w, r(x, w, v) \rangle$.
```

In the paper the residual depends on $x$ only in the notation; its formula also involves $v$ and
$w$.

```{prf:proposition} The exact inequality of double geodesic strong convexity
:label: prop-strongly-convex-sets-riemannian-double-scaling
:nonumber:

Let $C$ be double geodesically $\alpha$-strongly convex with respect to $d$, $\alpha \ge 0$,
$x \in C$, and $v \in C$ a maximizer of $\langle w, \log_x \cdot \rangle$ on $C$. For
$t \in [0, 1]$ and $\rho = \alpha t (1 - t) d(x, v)^2$,

$$
\rho \|w\| + \Bigl\langle w, R_x\bigl(t \log_x v, \tfrac{\rho}{\|w\|} w\bigr) \Bigr\rangle
\le (1 - t) \langle w, \log_x v \rangle .
$$
```

The point $c = \exp_{\gamma_{xv}(t)}(\Gamma_x^{\gamma_{xv}(t)} \zeta)$ with
$\zeta = \rho w / \|w\|$ lies in $C$, it is $\exp_x(t \log_x v, \zeta)$, and the optimality of $v$
against $c$ is the inequality.

```{prf:proposition} The approximate scaling inequality
:label: prop-strongly-convex-sets-riemannian-double-approx
:nonumber:

For a symmetric $d$, a double geodesically $\alpha$-strongly convex set with $\alpha \ge 0$
satisfies the approximate scaling inequality with $\alpha / 2$ and the residual
$2 R_x\bigl(\tfrac12 \log_x v, \tfrac{\alpha d(x, v)^2}{4 \|w\|} w\bigr)$.
```

This is Proposition 6.3 with the constants of its proof, the previous inequality for $t = 1/2$.
The residual is that of the paper: its $z^\ast$ is $\Gamma_x^{\gamma(1/2)} w / \|w\|$.

```{prf:definition} Cubic growth of the residual
:label: def-strongly-convex-sets-riemannian-residual-growth
:nonumber:

The residual of $C$ *grows cubically* with the constant $C_R$ if
$\|R_x(u, \zeta)\| \le C_R \|u\|^2 \|\zeta\| + C_R \|u\| \|\zeta\|^2$ for $x, v \in C$,
$t \in [0, 1]$, $u = t \log_x v$ and $\|\zeta\| \le \alpha t (1 - t) d(x, v)^2$.
```

```{prf:proposition} The growth condition of the paper
:label: prop-strongly-convex-sets-riemannian-growth-of-max
:nonumber:

If $\|R_x(u, w)\| \le C \max\{\|u\|^2 \|w\|, \|w\|^2 \|u\|\}$ for all tangent vectors $u$, $w$ at
the points of $C$, with $C \ge 0$, then the residual of $C$ grows cubically with the constant
$C$.
```

```{prf:proposition} The scaling inequality in the limit
:label: prop-strongly-convex-sets-riemannian-double-limit
:nonumber:

If $C$ is double geodesically $\alpha$-strongly convex with $\alpha \ge 0$ and its residual grows
cubically with the constant $C_R$, then for $x \in C$ and a maximizer $v \in C$ of
$\langle w, \log_x \cdot \rangle$,
$\langle w, \log_x v \rangle \ge \alpha \|w\| d(x, v)^2 \,(1 - C_R \|\log_x v\|^2)$.
```

Dividing the exact inequality by $1 - t$, the residual term contributes at most
$\|w\| (C_R \alpha t^3 \|\log_x v\|^2 d(x, v)^2 + C_R \alpha^2 t^3 (1 - t) \|\log_x v\| d(x, v)^4)$,
and the limit $t \to 1$ gives the bound. If the residual vanishes, the same limit gives the
scaling inequality with the full modulus.

```{prf:proposition} A flat exponential map operator
:label: prop-strongly-convex-sets-riemannian-flat
:nonumber:

If $R_x(u, w) = 0$ for all points $x \in C$ and tangent vectors $u$, $w$ at $x$, a double
geodesically $\alpha$-strongly convex set with respect to the distance of $M$, $\alpha \ge 0$,
satisfies the Riemannian scaling inequality with $\alpha$.
```

This is Proposition A.1, where the paper's proof gives $\alpha/2$.

```{prf:proposition} The residual on the sphere
:label: prop-strongly-convex-sets-riemannian-sphere-residual
:nonumber:

For a tangent vector $w$ at a point $x$ of the sphere with $\|w\| = 2\pi$, $\exp_x 0 = x$, the
transport from $x$ to $x$ fixes $w$, $\exp_x w = x$ and $\log_x x = 0$. So
$R_x(0, w) = -w \ne 0$, while $\max\{\|0\|^2 \|w\|, \|w\|^2 \|0\|\} = 0$.
```

## Frank–Wolfe on strongly convex sets

```{prf:definition} A Riemannian Frank–Wolfe step
:label: def-strongly-convex-sets-riemannian-rfw-step
:nonumber:

A *Riemannian Frank–Wolfe step* from $x$ to $x'$ with the oracle answer $v$ has $v \in C$
minimizing $\langle \nabla f(x), \log_x \cdot \rangle$ on $C$, and $x' = \gamma_{xv}(s)$ for a
step $s \in [0, 1]$ that minimizes
$\sigma \langle \nabla f(x), \log_x v \rangle + \sigma^2 \tfrac{L}{2} d(x, v)^2$ over
$\sigma \in [0, 1]$.
```

```{prf:theorem} Linear convergence under the scaling inequality
:label: thm-strongly-convex-sets-riemannian-rfw
:nonumber:

Let $C$ be geodesically convex, $f$ convex and $L$-smooth on $C$ with $L \gt 0$, $x^\ast$ a
minimizer of $f$ on $C$, $\|\nabla f\| \ge c \ge 0$ on $C$, and let $C$ satisfy the Riemannian
scaling inequality with $\alpha \ge 0$. Every run of Frank–Wolfe steps from a point of $C$ stays
in $C$ and satisfies
$f(x_n) - f(x^\ast) \le \max\{\tfrac12, 1 - \tfrac{\alpha c}{2L}\}^n (f(x_0) - f(x^\ast))$.
```

This is Theorem 7.1. The Frank–Wolfe gap $-\langle \nabla f(x), \log_x v \rangle$ is at least
$f(x) - f(x^\ast)$, by convexity and the oracle, and at least $\alpha c\, d(x, v)^2$, by the
scaling inequality for $w = -\nabla f(x)$. Splitting the gap into halves in the upper model
gives $h' \le h (1 - \sigma/2) + \tfrac{\sigma}{2} d(x, v)^2 (L\sigma - \alpha c)$ for every
$\sigma \in [0, 1]$; take $\sigma = \min\{1, \alpha c / L\}$.

```{prf:theorem} Linear convergence on double geodesically strongly convex sets
:label: thm-strongly-convex-sets-riemannian-rfw-double
:nonumber:

Let $M$ have an exponential map, $C$ be geodesically convex and double geodesically
$\alpha$-strongly convex with respect to the distance of $M$, $\alpha \ge 0$, with a residual
growing cubically with the constant $C_R$; let $f$ be convex and $L$-smooth on $C$, $L \gt 0$,
$x^\ast$ a minimizer on $C$ and $\|\nabla f\| \ge c \ge 0$ on $C$. If every step of a run from a
point of $C$ has $C_R\, d(x_n, v_n)^2 \le \eta \le 1$, then
$f(x_n) - f(x^\ast) \le \max\{\tfrac12, 1 - \tfrac{(1 - \eta) \alpha c}{2L}\}^n
(f(x_0) - f(x^\ast))$.
```

This replaces Theorem 7.2. The limit form of the approximate scaling inequality bounds the gap
below by $(1 - \eta) \alpha c\, d(x, v)^2$, after which the proof of the previous theorem applies.
Both sides of the approximate inequality carry the factor $\|w\| = \|\nabla f(x)\|$, so no upper
bound on the gradient enters, and for small $\eta$ the rate approaches the rate
$1 - \alpha c / (2L)$ claimed by the paper.

## Existence on compact sets

The paper takes the answers of the oracle and the minimizer $x^\ast$ from compactness. On a
compact set they exist when the logarithms are continuous on the set, as they are in
nonpositive curvature.

```{prf:proposition} Minimizers exist
:label: prop-strongly-convex-sets-riemannian-minimizer-exists
:nonumber:

A convex $L$-smooth function on a nonempty compact set $C$ attains its minimum on $C$.
```

The two first-order bounds give
$|f(y)-f(x)|\le\|\nabla f(x)\|\,d(x,y)+\tfrac{|L|}2d(x,y)^2$ for $x,y\in C$, so $f$ is continuous
on $C$.

```{prf:proposition} Oracle answers and steps exist
:label: prop-strongly-convex-sets-riemannian-oracle-exists
:nonumber:

If $\log_x$ is continuous on the nonempty compact set $C$, then for every $w\in T_xM$ some
$v\in C$ minimizes $\langle w,\log_x\cdot\rangle$ on $C$, and there is a Frank–Wolfe step from
$x$.
```

```{prf:proposition} Runs exist
:label: prop-strongly-convex-sets-riemannian-run-exists
:nonumber:

If $\log_x$ is continuous on the nonempty compact set $C$ for every $x$, there is a run of
Frank–Wolfe steps from every point.
```

```{prf:lemma} The logarithm in nonpositive curvature
:label: lem-strongly-convex-sets-riemannian-log-continuous
:nonumber:

Under the lower cosine inequality with $\kappa\le0$, every logarithm $\log_x$ is continuous.
```

It is $1$-Lipschitz by the [core](../riemannian-optimization-core/index.md).

```{prf:theorem} Theorem 7.1 on compact sets
:label: thm-strongly-convex-sets-riemannian-rfw-compact
:nonumber:

Let $C$ be nonempty, compact and geodesically convex, let every $\log_x$ be continuous on $C$,
and assume the other hypotheses of [](#thm-strongly-convex-sets-riemannian-rfw). Then $f$ has a
minimizer $x^\ast$ on $C$, there is a run of Frank–Wolfe steps from every point $x_0$ of $C$,
and
$f(x_n) - f(x^\ast) \le \max\{\tfrac12, 1 - \tfrac{\alpha c}{2L}\}^n (f(x_0) - f(x^\ast))$.
```

## Linear minimization over a spherical cap

Section 9 reduces the linear minimization oracle over a ball $\mathcal{B}$ of radius $r$ in a
space of constant curvature to a problem in one variable. On the unit sphere, with
$\exp_x(\alpha p) = \cos \alpha \cdot x + \sin \alpha \cdot p$ for a unit tangent vector $p$,
the distance to the center $x_0$ along the great circle has
$\cos d(\exp_x(\alpha p), x_0) = a \cos \alpha + b \sin \alpha$ with $a = \langle x_0, x \rangle$
and $b = \langle x_0, p \rangle$.

```{prf:definition} The exit time
:label: def-strongly-convex-sets-riemannian-exit-time
:nonumber:

For points $x$, $x_0$ of the sphere, a vector $p$ and $r$, with $a = \langle x_0, x \rangle$,
$b = \langle x_0, p \rangle$ and $c = \cos r$,
$\alpha^\ast = 2 \arctan \dfrac{b + \sqrt{a^2 + b^2 - c^2}}{a + c}$.
```

```{prf:definition} The printed exit time
:label: def-strongly-convex-sets-riemannian-printed-exit-time
:nonumber:

The exit time of Proposition 9.3 is the same expression with $c = 1 - 2 \sin(r/2)$.
```

```{prf:proposition} The printed exit time is wrong
:label: prop-strongly-convex-sets-riemannian-printed-exit
:nonumber:

At the center $x_0$ of the cap of radius $\pi/3$ and for a unit tangent vector $p$, the printed
exit time is $\pi/2$, the point $\exp_{x_0}(\tfrac{\pi}{2} p)$ has distance $\pi/2$ from $x_0$,
and the point $\exp_{x_0}(\tfrac{\pi}{3} p)$ has distance $\pi/3$.
```

```{prf:proposition} The exit time
:label: prop-strongly-convex-sets-riemannian-exit-time
:nonumber:

Let $x$ lie in the cap of radius $r \lt \pi/2$ around $x_0$, and let $p$ be a unit tangent vector
at $x$. Then $0 \le \alpha^\ast \lt \pi$, the point $\exp_x(\alpha^\ast p)$ has distance $r$ from
$x_0$, the points $\exp_x(\alpha p)$ with $0 \le \alpha \le \alpha^\ast$ lie in the cap, and those
with $\alpha^\ast \lt \alpha \lt \pi$ do not.
```

With $\tau = \tan(\alpha/2)$,
$a \cos\alpha + b \sin\alpha - c = -\cos^2(\alpha/2)\,((a + c)\tau^2 - 2 b \tau + (c - a))$, and the
quadratic has the roots $(b \pm \sqrt{a^2 + b^2 - c^2})/(a + c)$, one at most $0$ and one at
least $0$, since $a \ge c \gt 0$. So the great circle leaves the cap when $\tau$ passes the
larger root.

```{prf:theorem} The oracle reduces to a plane
:label: thm-strongly-convex-sets-riemannian-lmo-plane
:nonumber:

Let $x$ lie in the cap of radius $r \lt \pi/2$ around $x_0$, and let $v \ne 0$ be a tangent
vector at $x$ that is not a multiple of $\log_x x_0$ unless $x = x_0$. For every point $z$ of the
cap there is a unit vector $p$ in the span of $\log_x x_0$ and $v$ with
$\alpha^\ast(p) \langle v, p \rangle \le \langle v, \log_x z \rangle$.
```

The point $\exp_x(\alpha^\ast(p)\, p)$ lies on the boundary of the cap and in the image of the
plane, and its logarithm is $\alpha^\ast(p)\, p$. So the infimum of $\langle v, \log_x z \rangle$
over the cap is the infimum over the boundary points in the plane, as in Theorem 9.1, and it is
the infimum of $\alpha(\phi) \langle v, p(\phi) \rangle$ over the unit vectors $p(\phi)$ of the
plane, as in Proposition 9.2. The proof replaces $\log_x z = \alpha_1 \hat e + \beta' n + w_\perp$,
in an orthonormal pair $\hat e$, $n$ of the plane with $\hat e$ along $\log_x x_0$ and
$\langle v, n \rangle \ge 0$, by $\alpha_1 \hat e - \sqrt{\|\log_x z\|^2 - \alpha_1^2}\, n$. This vector
has the same norm and the same component along $\log_x x_0$, so its exponential is at the same
distance from $x_0$, and its inner product with $v$ is not larger. Pushing the point outward
along its great circle to the exit time decreases the objective further.

If $v$ is a multiple of $\log_x x_0$ and $x \ne x_0$, the plane degenerates to the line through
$x$ and $x_0$, and $\Gamma$ consists of the two points where this line leaves the cap: behind
$x$, at distance $r - d(x, x_0)$, and beyond $x_0$, at distance $d(x, x_0) + r$. One of them is
a solution. For every $z$ in the cap the component of $\log_x z$ in the direction away from
$x_0$ is at most $r - d(x, x_0)$. By the spherical law of cosines this reduces to
$\cos s \cos d - \tfrac us \sin s \sin d \le \cos(d + u)$ for $0 \le u \le s \lt \pi$ and
$d + u \le \pi/2$, which follows from the monotonicity of $s \cot s$.

```{prf:theorem} The oracle in all cases
:label: thm-strongly-convex-sets-riemannian-lmo-cap
:nonumber:

Let $x$ lie in the cap of radius $r \lt \pi/2$ around $x_0$, and let $v \ne 0$ be a tangent
vector at $x$. For every point $z$ of the cap there is a unit vector $p$ in the span of
$\log_x x_0$ and $v$ with $\alpha^\ast(p) \langle v, p \rangle \le \langle v, \log_x z \rangle$.
```

## Linear minimization over a ball of hyperbolic space

In the hyperboloid model of hyperbolic space of curvature $-1$ from
[Spaces of constant curvature](../constant-curvature-spaces/index.md), the hyperbolic law of
cosines gives
$\cosh d(\exp_x(\alpha p), x_0) = a \cosh \alpha - b \sinh \alpha$ along the geodesic from $x$
in a unit direction $p$. Here $a = \cosh d(x, x_0)$ and
$b = \tfrac{\sinh d(x, x_0)}{d(x, x_0)} \langle p, \log_x x_0 \rangle$, and $|b| \lt a$.

```{prf:definition} The exit time from a hyperbolic ball
:label: def-strongly-convex-sets-riemannian-hyp-exit-time
:nonumber:

For points $x$, $x_0$ of hyperbolic space, a vector $p$ and $r$, with $a$ and $b$ as above and
$c = \cosh r$, $\alpha^\ast = \log \dfrac{c + \sqrt{c^2 + b^2 - a^2}}{a - b}$.
```

```{prf:proposition} The exit time from a hyperbolic ball
:label: prop-strongly-convex-sets-riemannian-hyp-exit-time
:nonumber:

Let $d(x, x_0) \le r$ and let $p$ be a unit vector. Then $\alpha^\ast \ge 0$, the point
$\exp_x(\alpha^\ast p)$ has distance $r$ from $x_0$, the points $\exp_x(\alpha p)$ with
$0 \le \alpha \le \alpha^\ast$ lie in the ball, and those with $\alpha \gt \alpha^\ast$ do not.
```

With $u = e^\alpha$, $2u(a \cosh \alpha - b \sinh \alpha - c) = ((a - b) u - c)^2 - (c^2 + b^2 - a^2)$
divided by $a - b$. For $u \ge 1$ the quantity $(a - b) u - c$ is at least
$-\sqrt{c^2 + b^2 - a^2}$, so the geodesic stays in the ball until $u$ reaches the larger root.

```{prf:theorem} The oracle over a hyperbolic ball
:label: thm-strongly-convex-sets-riemannian-hyp-lmo
:nonumber:

Let $x$ lie in the closed ball of radius $r$ around $x_0$ in hyperbolic space, and let $v \ne 0$
be a tangent vector at $x$. For every point $z$ of the ball there is a unit vector $p$ in the
span of $\log_x x_0$ and $v$ with
$\alpha^\ast(p) \langle v, p \rangle \le \langle v, \log_x z \rangle$.
```

The proof is the one for the sphere. Reflecting $\log_x z$ into the plane keeps its norm and
its component along $\log_x x_0$, hence the distance of its exponential from $x_0$. In the
degenerate case the bound on the component of $\log_x z$ away from $x_0$ follows from the
lower cosine inequality of nonpositive curvature. On a ball of radius $r$ there is no
restriction like $r \lt \pi/2$.

:::{admonition} Stronger than the paper
:class: tip

- **Proposition 3.1** holds in every complete real inner product space, for closed convex sets
  that need not be compact ([](#prop-strongly-convex-sets-riemannian-hilbert)).
- **Proposition 4.2** holds in every geodesic space, without the nonpositive curvature its proof
  uses ([](#prop-strongly-convex-sets-riemannian-riemannian-geodesic)).
- **Theorem 5.2** needs no strict convexity of the sublevel set, and smoothness only on a
  neighborhood that contains the relevant balls
  ([](#thm-strongly-convex-sets-riemannian-sublevel)). Explicit moduli are given for balls
  of the sphere, $\tfrac12 \cot \rho$, and of hyperbolic space
  ([](#cor-strongly-convex-sets-riemannian-sphere-balls),
  [](#cor-strongly-convex-sets-riemannian-hyperbolic-balls)).
- **Propositions 6.3 and A.1** hold for every point $\gamma(t)$; in the limit the scaling
  inequality keeps the full modulus $\alpha$ instead of $\alpha/2$
  ([](#prop-strongly-convex-sets-riemannian-double-scaling),
  [](#prop-strongly-convex-sets-riemannian-double-limit),
  [](#prop-strongly-convex-sets-riemannian-flat)).
- **Theorem 7.2** holds without a bound on the gradient and with the growth of the residual only
  at the vectors that occur, and its rate approaches $1 - \alpha c / (2 L)$
  ([](#thm-strongly-convex-sets-riemannian-rfw-double)).
:::

:::{note}
**Differences from the paper.**

- *The setting.* The manifold is a geodesic space of the core, in which the logarithm is
  defined on the whole space and injective; the restricted inverse of Remark 1 is the
  logarithm, and "$\operatorname{Exp}_x(z)$ exists and is in $\mathcal{C}$" is the existence of
  a point of $\mathcal{C}$ with the logarithm $z$. Where every tangent vector needs an
  exponential, the space is assumed to have an exponential map.
- *Compactness.* The sets need not be compact. Oracle answers, minimizers and maximizers are
  hypotheses, and the theorems on Frank–Wolfe apply to every run of steps. On compact sets
  with continuous logarithms, for example in nonpositive curvature, oracle answers,
  minimizers and runs exist ([](#prop-strongly-convex-sets-riemannian-oracle-exists),
  [](#prop-strongly-convex-sets-riemannian-minimizer-exists),
  [](#thm-strongly-convex-sets-riemannian-rfw-compact)).
- *Distances.* The equivalence of distances is used only in the directions needed, and
  symmetry of $d$ only in [](#prop-strongly-convex-sets-riemannian-double-approx).
- *Sublevel sets.* The gradient bound of Lemma 5.1 is a hypothesis of
  [](#thm-strongly-convex-sets-riemannian-sublevel), supplied by
  [](#lem-strongly-convex-sets-riemannian-gradient-bound) with an exponential map, or
  directly, as for half the squared distance in a cap.
- *Constant curvature.* The oracle of Section 9 is studied on the unit sphere of an arbitrary real
  inner product space, for caps of radius less than $\pi/2$, and on hyperbolic space of
  curvature $-1$ in the hyperboloid model. Other curvatures are rescalings of these, and the
  rescaled statements are not formalized.
:::

## Coverage

Covered: Proposition 3.1, Definitions 2.7, 2.8, 3.2 to 3.5, 6.1 and 6.2, Assumption 2.9,
Propositions 4.1, 4.2 and 4.3 with the role of completeness, Lemma 5.1 (two counterexamples and
a corrected version), Theorem 5.2 in a corrected form with the unit-sphere example and a
hyperbolic example, Proposition 6.3 with corrected constants and a limit form, Proposition A.1
with the full modulus, Theorem 7.1, Theorem 7.2 in a repaired form together with the failure of
its growth condition on spheres, Proposition 9.3 (a counterexample and the corrected exit
time, on the sphere and in hyperbolic space), and Theorem 9.1 with Proposition 9.2 on the
sphere and in hyperbolic space, including the case where $v$ is a multiple of $\log_x x_0$.
On compact sets with continuous logarithms, for example in nonpositive curvature, oracle
answers, minimizers and runs of the Frank–Wolfe algorithm exist. The smoothness and strong
convexity of the squared distance (Proposition 8.2) are in the
[core](../riemannian-optimization-core/index.md).

Not covered: Assumption 8.1 and Proposition 8.3, which need covariant derivatives of the
curvature tensor and the result of Criscitiello and Boumal on pulled-back functions, and with
them Theorem 8.4; the existence of oracle answers and minimizers on sets that are not
compact or where the logarithm is not continuous; Examples 7.3 to 7.5;
the symmetric positive definite matrices; the Fenchel conjugates of Definition A.2 and
Lemma A.3, which only serve the proof of Lemma 5.1; and the experiment.

## The formal statements at a glance

```{literalinclude} ../../lean/Lemmata/RiemannianStronglyConvexSets/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/strongly-convex-sets-riemannian.md
```

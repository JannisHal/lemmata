---
title: "Riemannian optimization: the core"
numbering:
  headings: false
---

```{include} ../_generated/provenance/riemannian-optimization-core.md
```

First-order methods on a Riemannian manifold move along geodesics instead of straight lines: a
gradient step from $x$ goes to $\exp_x(-\eta \nabla f(x))$, and distances, gradients and
convexity are those of the manifold. The analyses of such methods use little of the geometry.
They compare points through the logarithm $\log_x y$, the initial velocity of the geodesic from
$x$ to $y$, they move tangent vectors by parallel transport, and they use a small number of
inequalities for the squared distance in which the curvature appears through two constants. This
entry fixes this setting once, for the entries of the archive on Riemannian optimization. It
defines geodesic spaces with tangent spaces, the geometric constants $\zeta$ and $\delta$ and
three comparison inequalities, and it proves the geometric lemmas that the analyses share. It
then defines geodesically convex sets, geodesic convexity and smoothness of functions, proximal
points and projections, and proves the facts of convex analysis that hold in this setting. For
min-max problems it defines the product of two geodesic spaces and saddle functions on it.

What is assumed and what is proved has to be said precisely. Consider a Riemannian manifold in
which every two points are joined by exactly one geodesic, this geodesic is a shortest path, and
the sectional curvature lies in $[\kappa_{\min}, \kappa_{\max}]$; Hadamard manifolds with
curvature bounded below and open hemispheres are examples. On such a manifold the three
comparison inequalities are theorems. The first follows from Toponogov's comparison theorem
[@burago2001course], which holds without completeness by the globalization theorem of
@petrunin2016globalization, together with the trigonometric lemma of Zhang and Sra
[@zhang2016first, Lemma 6]. The other two follow from the
comparison theorem for the Hessian of the distance function [@lee2018introduction, Chapter 11]
by integration along a geodesic. Mathlib has Riemannian metrics and the Levi-Civita connection,
but not yet geodesics, the exponential map, parallel transport or curvature, so these theorems
cannot yet be stated for the manifolds of Mathlib. This entry does not prove them. The
comparison inequalities are named hypotheses, and every result states which of them it uses. In
this entry they are proved for Euclidean space
([](#thm-riemannian-optimization-core-euclidean-curvature-bounds)). The entry
[Spaces of constant curvature](../constant-curvature-spaces/index.md) constructs further spaces
as geodesic spaces in the sense of this entry and proves the inequalities for them: hyperbolic
spaces of every dimension and every negative curvature
([](#thm-constant-curvature-spaces-hyperbolic-curvature)), closed caps of radius less than
$\pi/2$ in spheres ([](#thm-constant-curvature-spaces-cap-curvature-bounds)), rescaled to every
positive curvature ([](#thm-constant-curvature-spaces-scaled-curvature)), and products of these
spaces with each other and with Euclidean spaces
([](#thm-constant-curvature-spaces-product), [](#thm-constant-curvature-spaces-mixed-product)). Numbers of results in the cited papers
refer to their arXiv versions.

## Geodesic spaces

```{prf:definition} Geodesic space
:label: def-riemannian-optimization-core-geodesic-laws
:nonumber:

Let $M$ be a metric space with a real inner product space $T_x M$ for every $x \in M$. A
*logarithm* $\log_x \colon M \to T_x M$, points $\gamma_{xy}(t) \in M$ for $x, y \in M$ and
$t \in [0, 1]$, and linear isometries $\Gamma_x^y \colon T_x M \to T_y M$ make $M$ a *geodesic
space* if for all $x, y \in M$, $t \in [0, 1]$ and $v \in T_x M$:

1. $\|\log_x y\| = d(x, y)$;
2. $\log_x$ is injective;
3. $\log_x \gamma_{xy}(t) = t \log_x y$;
4. $\log_y \gamma_{xy}(t) = (1 - t) \log_y x$;
5. $t \log_z y + (1 - t) \log_z x = 0$ for $z = \gamma_{xy}(t)$;
6. $\Gamma_x^y \log_x y = -\log_y x$;
7. $\Gamma_y^x\, \Gamma_x^y\, v = v$;
8. $\Gamma_x^x\, v = v$.
```

A Riemannian manifold in which every two points are joined by exactly one geodesic, which is a
shortest path, has this structure: $\log_x$ is the inverse of the exponential map,
$\gamma_{xy}(t) = \exp_x(t \log_x y)$ is the geodesic from $x$ to $y$, and $\Gamma_x^y$ is the
parallel transport along it. Law 4 says that the geodesic from $y$ to $x$ is the same curve, law
5 that a geodesic has no corner, and law 6 that the transport maps the initial velocity of a
geodesic to its final velocity. The manifold need not be complete: the points $\gamma_{xy}(t)$
are required for $t \in [0, 1]$ only, and no exponential map is part of the structure. A step
$x^+ = \exp_x(v)$ of an algorithm appears in the statements as the condition $\log_x x^+ = v$.

The name is shorter than the notion. In metric geometry a geodesic space is a metric space in
which every two points are joined by a shortest path. Here the space also has tangent spaces, a
logarithm and a transport, and the curve $\gamma_{xy}$ is a shortest path from $x$ to $y$ of
constant speed ([](#prop-riemannian-optimization-core-geodesic-dist)). Its points are determined
by their logarithms at $x$, by the laws 2 and 3.

In Lean the three maps and the laws form the class `GeodesicSpace M T`, where the tangent spaces
are a family of types `T x`. This is the form of the tangent spaces `TangentSpace I x` of a
manifold of Mathlib, which are inner product spaces when the manifold has a Riemannian metric.
Curvature is not part of the class.

```{prf:proposition} The ends of a geodesic
:label: prop-riemannian-optimization-core-geodesic-endpoints
:nonumber:

$\gamma_{xy}(0) = x$ and $\gamma_{xy}(1) = y$.
```

```{prf:proposition} Distances along a geodesic
:label: prop-riemannian-optimization-core-geodesic-dist
:nonumber:

For $s, t \in [0, 1]$, $d(\gamma_{xy}(s), \gamma_{xy}(t)) = |s - t|\, d(x, y)$.
```

```{prf:proposition} The reversed geodesic and the parts of a geodesic
:label: prop-riemannian-optimization-core-geodesic-parts
:nonumber:

For $s, t \in [0, 1]$, $\gamma_{yx}(1 - t) = \gamma_{xy}(t)$, and the geodesic from $x$ to the
point $z = \gamma_{xy}(t)$ is the first part of the geodesic from $x$ to $y$:
$\gamma_{xz}(s) = \gamma_{xy}(s t)$.
```

All three follow from the laws 1 to 4, since a point is determined by its logarithm at $x$ or at
$y$. For the distances, the point $\gamma_{xy}(s)$ with $s \le t$ lies on the geodesic from $x$
to $w = \gamma_{xy}(t)$ at the parameter $s/t$, and law 4 for this geodesic gives its distance
to $w$. In particular a geodesic is a Lipschitz curve, so the distance from a fixed point is
continuous along it, and the intermediate value theorem applies.

```{prf:proposition} Intermediate distances along a geodesic
:label: prop-riemannian-optimization-core-geodesic-intermediate
:nonumber:

If $d(x, p) \le \rho \le d(y, p)$, then $d(\gamma_{xy}(s), p) = \rho$ for some $s \in [0, 1]$.
```

This is how an analysis shows that a step does not leave a ball when its hypotheses hold only
inside the ball: if the step left the ball, some point of it would lie on the boundary.

```{prf:proposition} The logarithms at a point of a geodesic
:label: prop-riemannian-optimization-core-logmap-at-geodesic
:nonumber:

Let $z = \gamma_{xy}(t)$ with $t \in [0, 1]$ and let $v = \Gamma_x^z \log_x y$ be the
transported velocity. Then $\log_z x = -t\, v$ and $\log_z y = (1 - t)\, v$.
```

```{prf:proposition} The transport back is the adjoint
:label: prop-riemannian-optimization-core-transport-adjoint
:nonumber:

$\langle \Gamma_x^y u, w \rangle = \langle u, \Gamma_y^x w \rangle$ for $u \in T_x M$ and
$w \in T_y M$.
```

The first formula is law 6 for the geodesic from $x$ to $z$, and with it law 5 gives the
second. The transport back is the adjoint because it is the inverse (law 7) and an isometry:
$\langle \Gamma_x^y u, w \rangle = \langle \Gamma_y^x \Gamma_x^y u, \Gamma_y^x w \rangle$.

## The geometric constants

```{prf:definition} The constant $\zeta$
:label: def-riemannian-optimization-core-zeta
:nonumber:

For a lower bound $\kappa$ on the curvature and $r \ge 0$,

$$
\zeta_r = r \sqrt{|\kappa|}\, \coth\bigl(r \sqrt{|\kappa|}\bigr) \quad \text{if } \kappa \lt 0
\text{ and } r \gt 0, \qquad \zeta_r = 1 \quad \text{otherwise}.
$$
```

```{prf:definition} The constant $\delta$
:label: def-riemannian-optimization-core-delta
:nonumber:

For an upper bound $\kappa$ on the curvature and $r \ge 0$,

$$
\delta_r = r \sqrt{\kappa}\, \cot\bigl(r \sqrt{\kappa}\bigr) \quad \text{if } \kappa \gt 0
\text{ and } r \gt 0, \qquad \delta_r = 1 \quad \text{otherwise}.
$$
```

On a space of constant curvature $\kappa$, the Hessian of $y \mapsto \tfrac12 d(x, y)^2$ at
distance $r$ from $x$ has the eigenvalue $1$ in the direction of the geodesic through $x$ and
the eigenvalue $\zeta_r$, for $\kappa \lt 0$, or $\delta_r$, for $\kappa \gt 0$, in the
directions orthogonal to it.

```{prf:proposition} Bounds for $\zeta$
:label: prop-riemannian-optimization-core-zeta-bounds
:nonumber:

For $r \ge 0$: $\zeta_r \ge 1$ and $r \sqrt{|\kappa|} \le \zeta_r \le 1 + r \sqrt{|\kappa|}$,
where $|\kappa|$ is read as $0$ for $\kappa \ge 0$.
```

```{prf:proposition} $\zeta$ is increasing
:label: prop-riemannian-optimization-core-zeta-monotone
:nonumber:

For $0 \le r \le s$, $\zeta_r \le \zeta_s$.
```

```{prf:proposition} Bounds for $\delta$
:label: prop-riemannian-optimization-core-delta-bounds
:nonumber:

For $0 \le r \le s$, with $s \sqrt{\kappa} \lt \pi$ if $\kappa \gt 0$:
$\delta_s \le \delta_r \le 1$.
```

```{prf:proposition} The constants without curvature
:label: prop-riemannian-optimization-core-constants-flat
:nonumber:

$\zeta_r = 1$ for $\kappa \ge 0$, $\delta_r = 1$ for $\kappa \le 0$, and
$\zeta_0 = \delta_0 = 1$.
```

```{prf:proposition} Scaling of $\zeta$
:label: prop-riemannian-optimization-core-zeta-scaling
:nonumber:

For $c \ge 1$ and $r \ge 0$, $\zeta_{c r} \le c\, \zeta_r$. For $\kappa \lt 0$ and $r \gt 0$,
$\zeta_r \lt 1 + r \sqrt{|\kappa|}$.
```

The function $x \coth x$ is at least $1$ because $\sinh x \le x \cosh x$, it is at least $x$
because $\cosh x \ge \sinh x$, it is at most $1 + x$ because
$x (\cosh x - \sinh x) = x e^{-x} \le \sinh x$, with strict inequality for $x \gt 0$, and its
derivative $(\sinh x \cosh x - x)/\sinh^2 x$ is nonnegative. For $c \ge 1$,
$\coth(c x) \le \coth x$ because $\sinh(c x - x) \ge 0$, which gives the scaling. The function
$x \cot x$ is at most $1$ on $[0, \pi)$ because $x \cos x \le \sin x$ there, and its derivative
$(\sin x \cos x - x)/\sin^2 x$ is nonpositive. The constant $\delta_r$ is negative for
$\pi/2 \lt r \sqrt{\kappa} \lt \pi$.

## The comparison inequalities

Curvature enters through the function $\Phi_p(y) = \tfrac12 d(y, p)^2$, whose gradient at $y$ is
$-\log_y p$. The first two inequalities bound $\Phi_p$ by its quadratic models, the third bounds
the change of its gradient.

```{prf:definition} The upper cosine inequality
:label: def-riemannian-optimization-core-cosine-upper
:nonumber:

A geodesic space satisfies the *upper cosine inequality* for the lower curvature bound $\kappa$
if for all points $x$, $y$, $p$, with $\zeta$ for $\kappa$,

$$
2 \langle \log_x y, \log_x p \rangle \le \zeta_{d(x, p)}\, d(x, y)^2 + d(x, p)^2 - d(y, p)^2 .
$$
```

```{prf:definition} The lower cosine inequality
:label: def-riemannian-optimization-core-cosine-lower
:nonumber:

A geodesic space satisfies the *lower cosine inequality* for the upper curvature bound $\kappa$
if for all points $x$, $y$, $p$ and every $D$ with $d(p, \gamma_{xy}(t)) \le D$ for all
$t \in [0, 1]$, and with $D \sqrt{\kappa} \lt \pi$ if $\kappa \gt 0$, with $\delta$ for $\kappa$,

$$
\delta_D\, d(x, y)^2 + d(x, p)^2 - d(y, p)^2 \le 2 \langle \log_x y, \log_x p \rangle .
$$
```

```{prf:definition} The Hessian bound
:label: def-riemannian-optimization-core-hessian-bound
:nonumber:

A geodesic space satisfies the *Hessian bound* for curvature in $[\kappa_{\min}, \kappa_{\max}]$
if for all points $x$, $y$, $p$ and every $D$ as in the lower cosine inequality, with $\zeta$
for $\kappa_{\min}$ and $\delta$ for $\kappa_{\max}$,

$$
\Bigl\| \Gamma_y^x \log_y p - \log_x p + \frac{\zeta_D + \delta_D}{2} \log_x y \Bigr\|
  \le \frac{\zeta_D - \delta_D}{2}\, d(x, y) .
$$
```

```{prf:definition} Curvature bounds
:label: def-riemannian-optimization-core-curvature-bounds
:nonumber:

A geodesic space has *curvature in $[\kappa_{\min}, \kappa_{\max}]$* if it satisfies the upper
cosine inequality for $\kappa_{\min}$, the lower cosine inequality for $\kappa_{\max}$ and the
Hessian bound for $[\kappa_{\min}, \kappa_{\max}]$.
```

```{prf:proposition} The constants and the curvature bound
:label: prop-riemannian-optimization-core-constants-curvature
:nonumber:

Let $\kappa \le \kappa'$ and $r \ge 0$. Then $\zeta_r$ for $\kappa'$ is at most $\zeta_r$ for
$\kappa$, and $\delta_r$ for $\kappa'$ is at most $\delta_r$ for $\kappa$, provided
$r \sqrt{\kappa'} \lt \pi$ if $\kappa' \gt 0$.
```

```{prf:proposition} Weaker curvature bounds
:label: prop-riemannian-optimization-core-curvature-bounds-mono
:nonumber:

Let $\kappa_{\min}' \le \kappa_{\min}$ and $\kappa_{\max} \le \kappa_{\max}'$. The upper cosine
inequality for $\kappa_{\min}$ implies the one for $\kappa_{\min}'$, the lower cosine inequality
for $\kappa_{\max}$ implies the one for $\kappa_{\max}'$, and the Hessian bound for
$[\kappa_{\min}, \kappa_{\max}]$ implies the one for $[\kappa_{\min}', \kappa_{\max}']$. So a
space with curvature in an interval has curvature in every larger interval.
```

The definitions behave like curvature bounds: weakening the bounds weakens the constants, since
$x \coth x$ is increasing and $x \cot x$ is decreasing. For the Hessian bound, the vector on the
left changes by a multiple of $\log_x y$ when the constants change, and the triangle inequality
gives the bound with the new constants. In particular Euclidean space has curvature in
$[\kappa_{\min}, \kappa_{\max}]$ whenever $\kappa_{\min} \le 0 \le \kappa_{\max}$.

In Euclidean space $2 \langle y - x, p - x \rangle = \|y - x\|^2 + \|p - x\|^2 - \|y - p\|^2$ is
the law of cosines, and the two cosine inequalities say how far a curved space is from it. With
$\nabla \Phi_p(x) = -\log_x p$ they read

$$
\frac{\delta_D}{2}\, d(x, y)^2 \le
\Phi_p(y) - \Phi_p(x) - \langle \nabla \Phi_p(x), \log_x y \rangle
\le \frac{\zeta_{d(x, p)}}{2}\, d(x, y)^2 ,
$$

so $\Phi_p$ is $\delta_D$-strongly convex and $\zeta_D$-smooth along geodesics, in the sense of
the first-order inequalities. The Hessian bound is the corresponding statement for the gradient:
along the geodesic from $x$ to $y$ the transported gradient $-\Gamma_y^x \log_y p$ differs from
$-\log_x p + c \log_x y$, the gradient of a quadratic with Hessian $c = (\zeta_D + \delta_D)/2$,
by at most $\tfrac12 (\zeta_D - \delta_D)\, d(x, y)$. This is what a symmetric Hessian with
eigenvalues in $[\delta_D, \zeta_D]$ gives after integration along the geodesic.

The papers on Riemannian optimization state these facts as bounds
$\delta_D \|v\|^2 \le \operatorname{Hess} \Phi_p(y)[v, v] \le \zeta_D \|v\|^2$ on a uniquely
geodesic set of diameter $D$, and as cosine inequalities for geodesic triangles of diameter $D$.
Two points differ here. In the upper cosine inequality the constant is $\zeta$ at the distance
$d(x, p)$ alone, as in the lemma of Zhang and Sra; this form applies when $y$ is a new iterate
that is not yet known to be close to $p$. In the other two inequalities $D$ bounds the distance
from $p$ along the geodesic from $x$ to $y$, which is what the integration needs; for
$\kappa_{\max} \le 0$ this is the larger of $d(x, p)$ and $d(y, p)$
([](#prop-riemannian-optimization-core-sq-dist-geodesic)).

## Euclidean space

```{prf:definition} Euclidean space
:label: def-riemannian-optimization-core-euclidean
:nonumber:

A real inner product space $E$ is a geodesic space with $T_x E = E$, $\log_x y = y - x$,
$\gamma_{xy}(t) = x + t (y - x)$ and $\Gamma_x^y = \mathrm{id}$.
```

```{prf:theorem} Euclidean space has curvature zero
:label: thm-riemannian-optimization-core-euclidean-curvature-bounds
:nonumber:

A real inner product space has curvature in $[0, 0]$: it satisfies the two cosine inequalities
and the Hessian bound for $\kappa_{\min} = \kappa_{\max} = 0$, where $\zeta = \delta = 1$.
```

All three hold with equality: the cosine inequalities are the law of cosines, and the vector in
the Hessian bound is zero. So every result of the entries that build on this one specializes to
a statement about inner product spaces, of any dimension.

## Nonpositive curvature

For an upper curvature bound $\kappa \le 0$ the constant $\delta$ is $1$, and the lower cosine
inequality loses its condition.

```{prf:proposition} The lower cosine inequality for $\kappa \le 0$
:label: prop-riemannian-optimization-core-cosine-lower-nonpos
:nonumber:

If the lower cosine inequality holds for some $\kappa \le 0$, then for all $x$, $y$, $p$

$$
d(x, y)^2 + d(x, p)^2 - d(y, p)^2 \le 2 \langle \log_x y, \log_x p \rangle .
$$
```

```{prf:proposition} The squared distance along a geodesic
:label: prop-riemannian-optimization-core-sq-dist-geodesic
:nonumber:

If the lower cosine inequality holds for some $\kappa \le 0$, then for all $x$, $y$, $p$ and
$t \in [0, 1]$

$$
d(p, \gamma_{xy}(t))^2 \le (1 - t)\, d(p, x)^2 + t\, d(p, y)^2 - t (1 - t)\, d(x, y)^2 ,
$$

and in particular $d(p, \gamma_{xy}(t)) \le \max\{d(p, x), d(p, y)\}$: balls are geodesically
convex.
```

```{prf:proposition} The logarithm does not increase distances
:label: prop-riemannian-optimization-core-logmap-nonexpansive
:nonumber:

If the lower cosine inequality holds for some $\kappa \le 0$, then
$\|\log_z x - \log_z y\| \le d(x, y)$ for all $x$, $y$, $z$.
```

```{prf:proposition} The quadrilateral inequality
:label: prop-riemannian-optimization-core-quadrilateral
:nonumber:

If the lower cosine inequality holds for some $\kappa \le 0$, then for all $a$, $b$, $c$, $d$

$$
d(a, c)^2 + d(b, d)^2 \le d(a, b)^2 + d(b, c)^2 + d(c, d)^2 + d(d, a)^2 .
$$
```

The first inequality says that the angle at $x$ of the triangle $x$, $y$, $p$ is at most the
angle of the Euclidean triangle with the same side lengths, which is the angle condition for
nonpositive curvature in the sense of Alexandrov. For the second, let $z = \gamma_{xy}(t)$ and
add the inequality at $z$ for the points $x$, $p$, with the weight $1 - t$, to the one for $y$,
$p$, with the weight $t$; the inner products cancel by law 5. The third is Lemma 24 of
@martinezrubio2024convergence; expand
$\|\log_z x - \log_z y\|^2 = d(z, x)^2 - 2 \langle \log_z x, \log_z y \rangle + d(z, y)^2$. For
the quadrilateral inequality, let $m$ be the midpoint of the geodesic from $b$ to $d$. The second
inequality bounds $d(a, m)^2$ and $d(c, m)^2$, and
$d(a, c)^2 \le (d(a, m) + d(m, c))^2 \le 2\, d(a, m)^2 + 2\, d(c, m)^2$. In an inner product space
the difference of the two sides is $\|a - b + c - d\|^2$.

## Moving hyperplanes and moving quadratics

An analysis in a tangent space $T_x M$ has to be continued in the tangent space of the next
point. The following lemmas say what happens to linear and quadratic functions of $\log_x p$
when the base point moves from $x$ to $y$. They are Lemma 26, Corollary 23 and Lemma 22 of
@martinezrubio2023accelerated; the last two are also Corollary 17 and Lemma 16 of
@martinezrubio2025accelerated.

```{prf:lemma} Moving hyperplanes, lower bound
:label: lem-riemannian-optimization-core-moving-hyperplanes-lower
:nonumber:

Let the lower cosine inequality hold for $\kappa$, and let $D$ bound the distance from $p$
along the geodesic from $x$ to $y$, with $D \sqrt{\kappa} \lt \pi$ if $\kappa \gt 0$. Then

$$
\delta_D\, d(x, y)^2 \le \langle \log_x y, \log_x p \rangle + \langle \log_y x, \log_y p \rangle .
$$
```

```{prf:lemma} Moving hyperplanes, upper bound
:label: lem-riemannian-optimization-core-moving-hyperplanes-upper
:nonumber:

Let the upper cosine inequality hold for $\kappa$, and let $d(x, p) \le D$ and $d(y, p) \le D$.
Then

$$
\langle \log_x y, \log_x p \rangle + \langle \log_y x, \log_y p \rangle \le \zeta_D\, d(x, y)^2 .
$$
```

Each bound is the sum of the cosine inequality at $x$ and the one at $y$. With $g = \log_y x$
and its transport $g^x = \Gamma_y^x g = -\log_x y$, the two bounds read
$\langle g^x, \log_x p \rangle + \delta_D \|g\|^2 \le \langle g, \log_y p \rangle
\le \langle g^x, \log_x p \rangle + \zeta_D \|g\|^2$, which is the form of the paper. In
Euclidean space this is the identity
$\langle g, p - y \rangle = \langle g, p - x \rangle + \|g\|^2$ for $g = x - y$.

In the next four lemmas $y$ is the point with $\log_x y = r\, z^x$ for a vector
$z^x \in T_x M$ and a number $r$, and
$z^y = \Gamma_x^y z^x + \log_y x = (1 - r)\, \Gamma_x^y z^x$. In Euclidean space $x + z^x$ and
$y + z^y$ are the same point.

```{prf:lemma} Moving quadratics, upper bound
:label: lem-riemannian-optimization-core-moving-quadratics-upper
:nonumber:

Let the upper cosine inequality hold for $\kappa$, let $0 \le r \le 1$, and let
$\xi \ge \zeta_{d(x, p)}$ and $\xi \ge \zeta_{d(y, p)}$. Then

$$
\|z^y - \log_y p\|^2 + (\xi - 1) \|z^y\|^2 \le \|z^x - \log_x p\|^2 + (\xi - 1) \|z^x\|^2 .
$$
```

```{prf:lemma} Moving quadratics, lower bound
:label: lem-riemannian-optimization-core-moving-quadratics-lower
:nonumber:

Let the lower cosine inequality hold for $\kappa$, let $0 \le r \le 1$, and let $D$ bound the
distance from $p$ along the geodesic from $x$ to $y$, with $D \sqrt{\kappa} \lt \pi$ if
$\kappa \gt 0$. Then

$$
\|z^x - \log_x p\|^2 + (\delta_D - 1) \|z^x\|^2
  \le \|z^y - \log_y p\|^2 + (\delta_D - 1) \|z^y\|^2 .
$$
```

For $r = 1$ and $z^x = \log_x y$ these are the two cosine inequalities. For $0 \lt r \le 1$,
expand the squares with $\Gamma_x^y z^x = -\log_y x / r$ and
$\langle z^x, \log_x p \rangle = \langle \log_x y, \log_x p \rangle / r$, and apply the cosine
inequality at $x$ with the weight $1/r$ and the one at $y$ with the weight $(1 - r)/r$; the sum
of the two is the claim. The paper states both bounds for $0 \le r \lt 1$ with the constants of
a triangle of diameter $D$ and reaches $r = 1$ by a limit. Here $r = 1$ is included, and the
upper bound needs $\xi$ only above $\zeta$ at the two distances $d(x, p)$ and $d(y, p)$.

For a vector that is transported along with $z^x$, the Hessian bound is needed.

```{prf:lemma} Moving quadratics for transported vectors, upper bound
:label: lem-riemannian-optimization-core-moving-quadratics-inexact-upper
:nonumber:

Let the upper cosine inequality hold for $\kappa_{\min}$ and the Hessian bound for
$[\kappa_{\min}, \kappa_{\max}]$. Let $0 \le r \lt 1$, $a^x \in T_x M$ and
$a^y = \Gamma_x^y a^x$, let $D$ bound the distance from $p$ along the geodesic from $x$ to $y$,
with $D \sqrt{\kappa_{\max}} \lt \pi$ if $\kappa_{\max} \gt 0$, and let $\xi \ge \zeta_D$. Then

$$
\begin{aligned}
& \|z^y + a^y - \log_y p\|^2 + (\xi - 1) \|z^y + a^y\|^2 \\
& \qquad \le \|z^x + a^x - \log_x p\|^2 + (\xi - 1) \|z^x + a^x\|^2
  + \frac{\xi - \delta_D}{2} \cdot \frac{r}{1 - r}\, \|a^x\|^2 .
\end{aligned}
$$
```

```{prf:lemma} Moving quadratics for transported vectors, lower bound
:label: lem-riemannian-optimization-core-moving-quadratics-inexact-lower
:nonumber:

In the same situation, with the lower cosine inequality for $\kappa_{\max}$ in place of the
upper one,

$$
\begin{aligned}
& \|z^y + a^y - \log_y p\|^2 + (\delta_D - 1) \|z^y + a^y\|^2 \\
& \qquad \ge \|z^x + a^x - \log_x p\|^2 + (\delta_D - 1) \|z^x + a^x\|^2
  - \frac{\xi - \delta_D}{2} \cdot \frac{r}{1 - r}\, \|a^x\|^2 .
\end{aligned}
$$
```

Let $u = (1 - r) z^x + a^x$, so that $z^y + a^y = \Gamma_x^y u$ and
$z^x + a^x = u + r z^x$. By the Hessian bound,
$\Gamma_y^x \log_y p = \log_x p - c\, r z^x + e$ with $c = (\xi + \delta_D)/2$ and
$\|e\| \le \tfrac12 (\xi - \delta_D)\, r \|z^x\|$. After expanding the squares and using the
cosine inequality at $x$, the upper bound reduces to

$$
-2 \langle u, e \rangle \le (\xi - \delta_D)\, r\, \langle u, z^x \rangle
  + \frac{\xi - \delta_D}{2} \cdot \frac{r}{1 - r}\, \|a^x\|^2 ,
$$

and the lower bound to the same inequality for $2 \langle u, e \rangle$. Both follow from the
Cauchy–Schwarz inequality and

$$
(1 - r) \bigl( \|u\| \|z^x\| - \langle u, z^x \rangle \bigr) \le \tfrac12 \|a^x\|^2 ,
$$

which holds because $(1 - r) z^x = u - a^x$. The paper obtains the lemma by integrating a bound
for the derivative of a potential along the geodesic, with the Gauss lemma, and bounds
$-\log(1 - r)$ by $r/(1 - r)$ at the end; here the factor $r/(1 - r)$ comes out of the algebra.

```{prf:proposition} The transported logarithm is Lipschitz
:label: prop-riemannian-optimization-core-transport-logmap-lipschitz
:nonumber:

Let the Hessian bound hold for $[\kappa_{\min}, \kappa_{\max}]$ with $\kappa_{\max} \le 0$, and
let $D$ bound the distance from $p$ along the geodesic from $x$ to $y$. Then

$$
\|\Gamma_y^x \log_y p - \log_x p\| \le \zeta_D\, d(x, y) .
$$
```

```{prf:proposition} The transported logarithm is Lipschitz, with the distances at the ends
:label: prop-riemannian-optimization-core-transport-logmap-lipschitz-hadamard
:nonumber:

Let the lower cosine inequality hold for $\kappa_{\max} \le 0$ and the Hessian bound for
$[\kappa_{\min}, \kappa_{\max}]$. Then for all $x$, $y$, $p$, with
$D = \max\{d(x, p), d(y, p)\}$,

$$
\|\Gamma_y^x \log_y p - \log_x p\| \le \zeta_D\, d(x, y) .
$$
```

```{prf:proposition} The transported logarithm is Lipschitz, for any curvature bounds
:label: prop-riemannian-optimization-core-transport-logmap-lipschitz-general
:nonumber:

Let the Hessian bound hold for $[\kappa_{\min}, \kappa_{\max}]$, and let $D$ bound the distance
from $p$ along the geodesic from $x$ to $y$, with $D \sqrt{\kappa_{\max}} \lt \pi$ if
$\kappa_{\max} \gt 0$. Then

$$
\|\Gamma_y^x \log_y p - \log_x p\| \le \max\{\zeta_D, -\delta_D\}\, d(x, y) .
$$
```

This is the Lipschitz continuity of the gradient of $\Phi_p$ with the constant $\zeta_D$. The
first form follows from the Hessian bound by the triangle inequality, since $\delta_D = 1$. The
second is Proposition 18 of @roux2025implicit; it follows from the first because for
$\kappa_{\max} \le 0$ the distance from $p$ along a geodesic is at most its larger value at the
ends ([](#prop-riemannian-optimization-core-sq-dist-geodesic)). The third form is the same
triangle inequality without a sign condition: the constant is the largest absolute value of an
eigenvalue of a Hessian between $\delta_D$ and $\zeta_D$, and it is $\zeta_D$ whenever
$\delta_D \ge -\zeta_D$, in particular for $D \sqrt{\kappa_{\max}} \le \pi/2$.

## Sets and functions

```{prf:definition} Geodesically convex set
:label: def-riemannian-optimization-core-gconvex-set
:nonumber:

A set $X \subseteq M$ is *geodesically convex* if $\gamma_{xy}(t) \in X$ for all $x, y \in X$ and
$t \in [0, 1]$.
```

```{prf:proposition} Balls are geodesically convex
:label: prop-riemannian-optimization-core-closed-ball-gconvex
:nonumber:

If the lower cosine inequality holds for some $\kappa \le 0$, every closed ball is geodesically
convex.
```

Convexity of a function has two forms. The first makes sense for every function.

```{prf:definition} Geodesic convexity
:label: def-riemannian-optimization-core-geodesically-convex
:nonumber:

A function $f \colon M \to \mathbb{R}$ is *geodesically convex* on $X$ if for all $x, y \in X$
and $t \in [0, 1]$

$$
f(\gamma_{xy}(t)) \le (1 - t) f(x) + t f(y) .
$$
```

```{prf:definition} Strong geodesic convexity
:label: def-riemannian-optimization-core-strongly-geodesically-convex
:nonumber:

A function $f$ is *strongly geodesically convex with modulus $\mu$* on $X$ if for all
$x, y \in X$ and $t \in [0, 1]$

$$
f(\gamma_{xy}(t)) \le (1 - t) f(x) + t f(y) - \frac{\mu}{2}\, t (1 - t)\, d(x, y)^2 .
$$
```

The second form is the one of the papers for differentiable functions: a first-order inequality
in the tangent space, for a function together with a field of tangent vectors.

```{prf:definition} Subgradient
:label: def-riemannian-optimization-core-subgradient
:nonumber:

A vector $v \in T_x M$ is a *subgradient with modulus $\mu$* of $f$ at $x$ on $X$ if for all
$y \in X$

$$
f(x) + \langle v, \log_x y \rangle + \frac{\mu}{2}\, d(x, y)^2 \le f(y) .
$$
```

```{prf:definition} Convexity with a gradient
:label: def-riemannian-optimization-core-gconvex
:nonumber:

Let $g$ assign to every point $x$ a vector $g(x) \in T_x M$. The function $f$ is *g-convex on $X$
with the gradient $g$* if $f(x) + \langle g(x), \log_x y \rangle \le f(y)$ for all $x, y \in X$.
```

```{prf:definition} Strong convexity with a gradient
:label: def-riemannian-optimization-core-strongly-gconvex
:nonumber:

The function $f$ is *$\mu$-strongly g-convex on $X$ with the gradient $g$* if for all
$x, y \in X$

$$
f(x) + \langle g(x), \log_x y \rangle + \frac{\mu}{2}\, d(x, y)^2 \le f(y) .
$$
```

```{prf:definition} Smoothness
:label: def-riemannian-optimization-core-gsmooth
:nonumber:

The function $f$ is *$L$-smooth on $X$ with the gradient $g$* if for all $x, y \in X$

$$
f(y) \le f(x) + \langle g(x), \log_x y \rangle + \frac{L}{2}\, d(x, y)^2 .
$$
```

```{prf:definition} Lipschitz gradient
:label: def-riemannian-optimization-core-lipschitz-grad
:nonumber:

The field $g$ is *$L$-Lipschitz on $X$* if $\|g(x) - \Gamma_y^x g(y)\| \le L\, d(x, y)$ for all
$x, y \in X$.
```

For a differentiable function on a Riemannian manifold and its gradient $g = \nabla f$ these are
the definitions of the papers. No derivative is defined here: a gradient is a field of vectors
for which the inequalities hold. The field is given on the whole space, and the inequalities are
required for points of $X$. For a function that is not differentiable, $g$ is a choice of
subgradients. For a function that is both convex and smooth, nothing is lost:

```{prf:proposition} The gradient is determined in the interior
:label: prop-riemannian-optimization-core-gradient-unique
:nonumber:

Let $f$ be g-convex on $X$ with the gradient $g$ and $L$-smooth on $X$ with the gradient $g'$.
Let $x \in X$, and let $X$ contain points $y$ with $\log_x y = t\, (g(x) - g'(x))$ for
arbitrarily small $t \gt 0$. Then $g(x) = g'(x)$.
```

For such a point $y$ and $v = g(x) - g'(x)$, the two inequalities give
$t \|v\|^2 \le \tfrac{L}{2} t^2 \|v\|^2$, which fails for small $t$ unless $v = 0$. The condition
on $X$ holds at every interior point when the space has an exponential map
([](#prop-riemannian-optimization-core-gradient-unique-interior)).

```{prf:proposition} The first-order inequality gives convexity along geodesics
:label: prop-riemannian-optimization-core-first-order-convex
:nonumber:

Let $X$ be geodesically convex. A function that is $\mu$-strongly g-convex on $X$ with some
gradient is strongly geodesically convex on $X$ with modulus $\mu$.
```

Let $z = \gamma_{xy}(t)$. The first-order inequalities at $z$ for the points $x$ and $y$, with the
weights $1 - t$ and $t$, add up to the claim: the inner products cancel by law 5, and
$d(z, x) = t\, d(x, y)$, $d(z, y) = (1 - t)\, d(x, y)$. The converse needs the derivative of $f$
along geodesics and is not part of the entry.

```{prf:proposition} The squared distance is smooth
:label: prop-riemannian-optimization-core-sq-dist-smooth
:nonumber:

Let the upper cosine inequality hold for $\kappa$. The function $\Phi_p(y) = \tfrac12 d(y, p)^2$
with the gradient $-\log_y p$ is $\zeta_D$-smooth on the closed ball of radius $D$ around $p$.
```

```{prf:proposition} The squared distance is strongly convex
:label: prop-riemannian-optimization-core-sq-dist-strongly-convex
:nonumber:

Let the lower cosine inequality hold for $\kappa$, and let $D$ bound the distance from $p$ along
the geodesics between points of $X$, with $D \sqrt{\kappa} \lt \pi$ if $\kappa \gt 0$. Then
$\Phi_p$ with the gradient $-\log_y p$ is $\delta_D$-strongly g-convex on $X$. For
$\kappa \le 0$ it is $1$-strongly g-convex on every set.
```

These are the two cosine inequalities, read as statements about $\Phi_p$. They are the
conclusion of Lemma 23 of @martinezrubio2024convergence, which derives it from the bounds on the
Hessian of $\Phi_p$.

```{prf:proposition} Sums
:label: prop-riemannian-optimization-core-sum-rules
:nonumber:

If $f_1$ is $\mu_1$-strongly g-convex and $f_2$ is $\mu_2$-strongly g-convex on $X$, with the
gradients $g_1$ and $g_2$, then $f_1 + f_2$ is $(\mu_1 + \mu_2)$-strongly g-convex with the
gradient $g_1 + g_2$. If $f_1$ is $L_1$-smooth and $f_2$ is $L_2$-smooth, then $f_1 + f_2$ is
$(L_1 + L_2)$-smooth with the gradient $g_1 + g_2$.
```

```{prf:proposition} Multiples
:label: prop-riemannian-optimization-core-scale-rules
:nonumber:

Let $c \ge 0$. If $f$ is $\mu$-strongly g-convex on $X$ with the gradient $g$, then $c f$ is
$c \mu$-strongly g-convex with the gradient $c g$. If $f$ is $L$-smooth, then $c f$ is
$c L$-smooth with the gradient $c g$.
```

The moduli may be negative, so the rules also cover a strongly convex function plus a weakly
convex one. With the two propositions on the squared distance they give the constants of the
regularized functions $f + \tfrac{1}{2\eta} d(\cdot, z)^2$ of proximal methods: on a ball of
radius $D$ around $z$, an $L$-smooth function becomes $(L + \zeta_D/\eta)$-smooth, and for
$\kappa_{\max} \le 0$ a g-convex function becomes $(1/\eta)$-strongly g-convex.

```{prf:proposition} Strong monotonicity of the gradient
:label: prop-riemannian-optimization-core-gradient-monotone
:nonumber:

If $f$ is $\mu$-strongly g-convex on $X$ with the gradient $g$, then for all $x, y \in X$

$$
\mu\, d(x, y)^2 \le \langle \Gamma_y^x g(y) - g(x), \log_x y \rangle
\qquad \text{and} \qquad \mu\, d(x, y) \le \|\Gamma_y^x g(y) - g(x)\| .
$$
```

```{prf:proposition} A Lipschitz gradient gives smoothness
:label: prop-riemannian-optimization-core-lipschitz-grad-smooth
:nonumber:

Let $X$ be geodesically convex, let $f$ be $\mu$-strongly g-convex on $X$ with the gradient $g$
for some $\mu$, which may be negative, and let $g$ be $L$-Lipschitz on $X$. Then $f$ is
$L$-smooth on $X$ with the gradient $g$.
```

The first is the sum of the first-order inequalities at $x$ and at $y$, with
$\langle g(y), \log_y x \rangle = -\langle \Gamma_y^x g(y), \log_x y \rangle$ by the laws 6 and 7;
it is the second part of Lemma 39 of @martinezrubio2025accelerated. For the second, the usual
proof integrates the derivative of $f$ along the geodesic. Here the geodesic from $x$ to $y$ is
cut into $n$ pieces with the points $z_k = \gamma_{xy}(k/n)$. The first-order inequality at
$z_{k+1}$ for the point $z_k$ bounds $f(z_{k+1}) - f(z_k)$ by
$\tfrac1n \langle \Gamma_{z_{k+1}}^x g(z_{k+1}), \log_x y \rangle + \tfrac{|\mu|}{2 n^2} d(x, y)^2$,
because $\log_{z_{k+1}} z_k = -\tfrac1n \Gamma_x^{z_{k+1}} \log_x y$, and the Lipschitz bound
between $x$ and $z_{k+1}$ replaces the gradient at $z_{k+1}$ by the one at $x$ at the cost
$\tfrac{k+1}{n^2} L\, d(x, y)^2$. The sum over $k$ is

$$
f(y) - f(x) \le \langle g(x), \log_x y \rangle
  + \frac{L}{2} \Bigl( 1 + \frac1n \Bigr) d(x, y)^2 + \frac{|\mu|}{2n}\, d(x, y)^2 ,
$$

and $n \to \infty$ gives the claim. The lower first-order inequality with any modulus is the
only regularity of $f$ that the argument uses.

```{prf:proposition} A point with gradient zero
:label: prop-riemannian-optimization-core-zero-gradient
:nonumber:

Let $x^\ast \in X$ with $g(x^\ast) = 0$, and let $y \in X$. If $f$ is $\mu$-strongly g-convex on
$X$ with the gradient $g$, then $f(x^\ast) + \tfrac{\mu}{2} d(x^\ast, y)^2 \le f(y)$. If $f$ is
$L$-smooth on $X$ with the gradient $g$, then $f(y) \le f(x^\ast) + \tfrac{L}{2} d(x^\ast, y)^2$.
```

```{prf:proposition} Gradient domination
:label: prop-riemannian-optimization-core-gradient-domination
:nonumber:

If $f$ is $\mu$-strongly g-convex on $X$ with the gradient $g$ and $\mu \gt 0$, then
$f(x) - f(y) \le \|g(x)\|^2 / (2 \mu)$ for all $x, y \in X$.
```

```{prf:proposition} First-order optimality
:label: prop-riemannian-optimization-core-first-order-optimality
:nonumber:

Let $X$ be geodesically convex, let $f$ be $L$-smooth on $X$ with the gradient $g$, and let
$x^\ast$ minimize $f$ over $X$. Then $\langle g(x^\ast), \log_{x^\ast} y \rangle \ge 0$ for all
$y \in X$.
```

```{prf:proposition} Quadratic growth at a minimizer
:label: prop-riemannian-optimization-core-quadratic-growth
:nonumber:

Let $X$ be geodesically convex, let $f$ be strongly geodesically convex on $X$ with modulus
$\mu$, and let $x^\ast$ minimize $f$ over $X$. Then
$f(x^\ast) + \tfrac{\mu}{2} d(x^\ast, y)^2 \le f(y)$ for all $y \in X$.
```

For the gradient domination, the first-order inequality and the Cauchy–Schwarz inequality give
$f(x) - f(y) \le \|g(x)\|\, d - \tfrac{\mu}{2} d^2$ with $d = d(x, y)$, and the right side is at
most $\|g(x)\|^2/(2\mu)$. The last two statements are proved along the geodesic from $x^\ast$ to
$y$: for the point $z_t$ at the parameter $t$, minimality gives $f(x^\ast) \le f(z_t)$, the
hypothesis bounds $f(z_t)$ by an expression that is quadratic in $t$, and dividing by $t$ and
letting $t$ tend to $0$ gives the claim. First-order optimality is Lemma 25 of
@martinezrubio2024convergence, where $f$ is differentiable and geodesically convex; here the
quadratic upper bound of smoothness takes the place of the derivative.

```{prf:proposition} Descent of a gradient step
:label: prop-riemannian-optimization-core-gradient-step
:nonumber:

Let $f$ be $L$-smooth on $X$ with the gradient $g$, and let $x, x^+ \in X$ with
$\log_x x^+ = -\eta\, g(x)$. Then

$$
f(x^+) \le f(x) - \eta \Bigl( 1 - \frac{L \eta}{2} \Bigr) \|g(x)\|^2 .
$$
```

So a gradient step with $0 \le \eta \le 2/L$ does not increase the function value, provided the
new point lies in the set where $f$ is smooth (Remark 12 of @martinezrubio2024convergence).

## Geodesic averages

In a vector space the average of points is used to turn a bound for the average of function
values into a bound for one point. On a geodesic space the average is built step by step.

```{prf:definition} Geodesic averages
:label: def-riemannian-optimization-core-geodesic-average
:nonumber:

For points $x_0, x_1, \dots$ and weights $w_0, w_1, \dots \gt 0$, the *geodesic averages* are
$\bar x_0 = x_0$ and

$$
\bar x_{t+1} = \gamma_{\bar x_t x_{t+1}}\Bigl( \frac{w_{t+1}}{w_0 + \dots + w_{t+1}} \Bigr) .
$$
```

```{prf:proposition} Jensen's inequality for geodesic averages
:label: prop-riemannian-optimization-core-geodesic-average-jensen
:nonumber:

Let $X$ be geodesically convex, let $f$ be geodesically convex on $X$, and let
$x_0, \dots, x_t$ lie in $X$. Then $\bar x_t$ lies in $X$, and

$$
(w_0 + \dots + w_t)\, f(\bar x_t) \le w_0 f(x_0) + \dots + w_t f(x_t) .
$$
```

```{prf:corollary} Uniform geodesic averages
:label: cor-riemannian-optimization-core-geodesic-average-uniform
:nonumber:

In the same situation, with all weights equal to $1$,
$(t + 1)\, f(\bar x_t) \le f(x_0) + \dots + f(x_t)$.
```

These are Lemma 27 and Corollary 28 of @martinezrubio2024convergence. The proof is an induction
with the definition of geodesic convexity. Only the points $x_0, \dots, x_t$ have to lie in
$X$, which matters for methods whose iterates are controlled up to a horizon only. The average
depends on the order of the points.

## Proximal points and projections

```{prf:definition} Proximal point
:label: def-riemannian-optimization-core-proximal-point
:nonumber:

Let $\eta \gt 0$. A point $p \in X$ is a *proximal point* of $z$ for $f$ on $X$ if it minimizes
$y \mapsto f(y) + \tfrac{1}{2\eta} d(y, z)^2$ over $X$.
```

```{prf:definition} Projection
:label: def-riemannian-optimization-core-projection
:nonumber:

A point $p \in X$ is a *projection* of $x$ onto $X$ if $d(p, x) \le d(y, x)$ for all $y \in X$.
```

Both are relations: the definitions do not claim that such a point exists or that it is unique.
In the papers the proximal point is written $\operatorname{prox}_{\eta f}(z)$, for the function
$f$ plus the indicator of $X$, and the projection $P_X(x)$.

```{prf:proposition} A proximal point is not farther than a minimizer
:label: prop-riemannian-optimization-core-prox-fejer
:nonumber:

Let $p$ be a proximal point of $z$ and let $z^\ast \in X$ with $f(z^\ast) \le f(p)$. Then
$d(p, z) \le d(z^\ast, z)$.
```

This is Lemma 29 of @martinezrubio2024convergence for minimization. It holds in every metric
space: $f(p) + \tfrac{1}{2\eta} d(p, z)^2 \le f(z^\ast) + \tfrac{1}{2\eta} d(z^\ast, z)^2$ and
$f(z^\ast) \le f(p)$.

```{prf:proposition} The optimality condition of the proximal problem
:label: prop-riemannian-optimization-core-prox-optimality
:nonumber:

Let the upper cosine inequality hold for $\kappa$. Let $X$ be geodesically convex, let $f$ be
strongly geodesically convex on $X$ with modulus $\mu$, and let $p$ be a proximal point of $z$.
Then $\tfrac{1}{\eta} \log_p z$ is a subgradient of $f$ at $p$ on $X$ with modulus $\mu$.
```

```{prf:proposition} The optimality condition gives a proximal point
:label: prop-riemannian-optimization-core-prox-of-subgradient
:nonumber:

Let the lower cosine inequality hold for $\kappa$. Let $p, y \in X$, let
$\tfrac{1}{\eta} \log_p z$ be a subgradient of $f$ at $p$ on $X$, and let $D$ bound the distance
from $z$ along the geodesic from $p$ to $y$, with $D \sqrt{\kappa} \lt \pi$ if $\kappa \gt 0$.
Then

$$
f(p) + \frac{1}{2\eta}\, d(p, z)^2 + \frac{\delta_D}{2\eta}\, d(p, y)^2
  \le f(y) + \frac{1}{2\eta}\, d(y, z)^2 .
$$
```

In a vector space the proximal point is characterized by $(z - p)/\eta \in \partial f(p)$. The
two propositions are the two directions here, and each uses one of the cosine inequalities. For
the first, compare $p$ with the points $p_t = \gamma_{py}(t)$: minimality of $p$, the convexity
of $f$ and the upper cosine inequality for $d(p_t, z)^2$ give an inequality that is quadratic in
$t$, and $t \to 0$ gives the claim. The second is the subgradient inequality plus the lower
cosine inequality at $p$. It shows that $p$ is a proximal point of $z$ when $\delta_D \ge 0$,
which holds for $\kappa \le 0$ and for $D \sqrt{\kappa} \le \pi/2$, and that the proximal problem
grows quadratically around $p$. An algorithm that computes $p$ from $z$ with
$\tfrac{1}{\eta} \log_p z \in \partial f(p)$ is an implicit subgradient step from $z$.

```{prf:proposition} The proximal map does not increase distances
:label: prop-riemannian-optimization-core-prox-nonexpansive
:nonumber:

Let the lower cosine inequality hold for some $\kappa \le 0$. Let $p_x, p_y \in X$, and let
$\tfrac{1}{\eta} \log_{p_x} x$ and $\tfrac{1}{\eta} \log_{p_y} y$ be subgradients of $f$ on $X$ at
$p_x$ and at $p_y$. Then $d(p_x, p_y) \le d(x, y)$.
```

```{prf:proposition} Proximal points of two points
:label: prop-riemannian-optimization-core-prox-nonexpansive-points
:nonumber:

Let the upper cosine inequality hold for $\kappa_{\min}$ and the lower cosine inequality for
some $\kappa_{\max} \le 0$. Let $X$ be geodesically convex, let $f$ be geodesically convex on
$X$, and let $p_x$ and $p_y$ be proximal points of $x$ and of $y$. Then
$d(p_x, p_y) \le d(x, y)$.
```

The second statement is Lemma 17 of @martinezrubio2024convergence, the nonexpansivity of the
proximal map on Hadamard manifolds; the paper attributes it to Jost and to Mayer and refers to
@bacak2014convex for a proof. It follows from the first by the optimality condition
([](#prop-riemannian-optimization-core-prox-optimality)), and in particular a point has at most
one proximal point. For the first, the two subgradient inequalities add up to
$\langle \log_{p_x} x, \log_{p_x} p_y \rangle + \langle \log_{p_y} y, \log_{p_y} p_x \rangle \le 0$.
The lower cosine inequalities at $p_x$ and at $p_y$ turn this into
$2\, d(p_x, p_y)^2 + d(x, p_x)^2 + d(y, p_y)^2 \le d(x, p_y)^2 + d(y, p_x)^2$, and the
quadrilateral inequality ([](#prop-riemannian-optimization-core-quadrilateral)) for $x$, $p_x$,
$p_y$, $y$ bounds the right side. The proof in the paper transports the subgradients and uses
that the logarithm does not increase distances.

```{prf:proposition} The projection makes an obtuse angle with the set
:label: prop-riemannian-optimization-core-projection-obtuse
:nonumber:

Let the upper cosine inequality hold for $\kappa$, let $X$ be geodesically convex, and let $p$ be
a projection of $x$ onto $X$. Then $\langle \log_p x, \log_p y \rangle \le 0$ for all $y \in X$.
```

```{prf:proposition} The projection for nonpositive curvature
:label: prop-riemannian-optimization-core-projection-nonexpansive
:nonumber:

Let the upper cosine inequality hold for $\kappa_{\min}$ and the lower cosine inequality for
some $\kappa_{\max} \le 0$. Let $X$ be geodesically convex and let $p$ be a projection of $x$
onto $X$. Then for all $y \in X$

$$
d(p, y)^2 + d(p, x)^2 \le d(x, y)^2 ,
$$

in particular $d(p, y) \le d(x, y)$, and $p$ is the only projection of $x$ onto $X$.
```

The first is Corollary 26 of @martinezrubio2024convergence. It is first-order optimality for the
function $\Phi_x$ on $X$, proved in the same way along the geodesic from $p$ to $y$. The paper
assumes a bound on the distances from $x$ if $\kappa_{\max} \gt 0$, which it needs for the
uniqueness of the projection; the inequality holds for every nearest point. The second
statement follows with the lower cosine inequality at $p$. Its consequence
$d(p, y) \le d(x, y)$ is the property that defines a metric projection in the papers.

## The exponential map

A geodesic space need not contain a point in every direction: an open hemisphere and a ball of
a Hadamard manifold are geodesic spaces. A space *has an exponential map* if every tangent
vector is a logarithm, and then $\exp_x(v)$ denotes the point with $\log_x \exp_x(v) = v$. In
Lean this is the class `HasExpMap M T`. Hadamard manifolds have an exponential map.

```{prf:definition} The exponential map of Euclidean space
:label: def-riemannian-optimization-core-euclidean-exp
:nonumber:

A real inner product space has the exponential map $\exp_x(v) = x + v$.
```

```{prf:proposition} The exponential map
:label: prop-riemannian-optimization-core-exp-map-spec
:nonumber:

In a space with an exponential map, $\log_x \exp_x(v) = v$, $\exp_x(\log_x y) = y$,
$d(x, \exp_x(v)) = \|v\|$, and $\gamma_{xy}(t) = \exp_x(t \log_x y)$ for $t \in [0, 1]$.
```

```{prf:proposition} The gradient is unique in the interior
:label: prop-riemannian-optimization-core-gradient-unique-interior
:nonumber:

In a space with an exponential map, let $f$ be g-convex on $X$ with the gradient $g$ and
$L$-smooth on $X$ with the gradient $g'$. Then $g(x) = g'(x)$ for every interior point $x$ of
$X$.
```

A small ball around an interior point of $X$ lies in $X$, and it contains the points
$\exp_x(t v)$ for small $t$, so the condition of
[](#prop-riemannian-optimization-core-gradient-unique) holds.

```{prf:proposition} Runs exist
:label: prop-riemannian-optimization-core-exp-map-runs
:nonumber:

In a space with an exponential map, let $V_t(x) \in T_x M$ be given for all $t$ and $x$. For
every $x_0$ there is a sequence $x_0, x_1, \dots$ with $\log_{x_t} x_{t+1} = V_t(x_t)$ for all
$t$.
```

The entries on algorithms state their results for *runs*: sequences that satisfy the update
rule, such as $\log_{x_t} x_{t+1} = -\eta\, g(x_t)$ for gradient descent. Such a result needs no
exponential map, and it applies to every sequence that an implementation may produce. The
proposition says that on a space with an exponential map the runs of explicit methods exist.

## Products

In a min-max problem $\min_x \max_y f(x, y)$ the two variables are points of two spaces $M$ and
$N$, and the analyses treat the pair $z = (x, y)$ as one point of the product.

```{prf:definition} The product metric
:label: def-riemannian-optimization-core-product-metric
:nonumber:

The product of two metric spaces $M$ and $N$ consists of the pairs $(x, y)$ with $x \in M$ and
$y \in N$, with the distance given by
$d((x, y), (x', y'))^2 = d(x, x')^2 + d(y, y')^2$.
```

```{prf:definition} The tangent spaces of a product
:label: def-riemannian-optimization-core-product-tangent
:nonumber:

The tangent space of the product at $z = (x, y)$ is $T_x M \times T_y N$ with the inner product
$\langle (a, b), (a', b') \rangle = \langle a, a' \rangle + \langle b, b' \rangle$.
```

```{prf:definition} The product of two geodesic spaces
:label: def-riemannian-optimization-core-product
:nonumber:

The product of two geodesic spaces is a geodesic space with the logarithm
$\log_{(x, y)} (x', y') = (\log_x x', \log_y y')$, the geodesics
$\gamma_{z z'}(t) = (\gamma_{x x'}(t), \gamma_{y y'}(t))$ and the transport
$\Gamma_z^{z'} (a, b) = (\Gamma_x^{x'} a, \Gamma_y^{y'} b)$.
```

```{prf:definition} The exponential map of a product
:label: def-riemannian-optimization-core-product-exp
:nonumber:

If both factors have an exponential map, so does the product:
$\exp_{(x, y)} (a, b) = (\exp_x a, \exp_y b)$.
```

```{prf:definition} The product of two sets
:label: def-riemannian-optimization-core-product-set
:nonumber:

For $X \subseteq M$ and $Y \subseteq N$, the set $X \times Y$ consists of the pairs $(x, y)$
with $x \in X$ and $y \in Y$.
```

In Lean the product is a type of its own, `GProd M N`, a structure with the two components
`fst` and `snd`, and its tangent spaces are `ProdTangent T S z`. It is not the type
`WithLp 2 (M × N)` that Mathlib uses for products with this distance: for two inner product
spaces that type is again an inner product space, hence already a geodesic space by the
Euclidean instance, and two instances on one type must be avoided.

```{prf:proposition} The components in a product
:label: prop-riemannian-optimization-core-product-spec
:nonumber:

In the product of two geodesic spaces, for points $z = (x, y)$, $z' = (x', y')$ and tangent
vectors at $z$: the squared distance $d(z, z')^2$ is $d(x, x')^2 + d(y, y')^2$, the inner
product is the sum of the inner products of the components, and the components of
$\log_z z'$, $\gamma_{z z'}(t)$ and $\Gamma_z^{z'} a$ are those of the definition.
```

```{prf:theorem} Curvature bounds of a product
:label: thm-riemannian-optimization-core-product-curvature
:nonumber:

If two geodesic spaces satisfy the upper cosine inequality for $\kappa_{\min}$, so does their
product. The same holds for the lower cosine inequality for $\kappa_{\max}$ and for the Hessian
bound for $[\kappa_{\min}, \kappa_{\max}]$. So the product of two spaces with curvature in
$[\kappa_{\min}, \kappa_{\max}]$ has curvature in $[\kappa_{\min}, \kappa_{\max}]$.
```

The eight laws hold in each component. For the cosine inequalities, add the inequalities of the
two factors: the distances $d(x, p_1)$ and $d(y, p_2)$ of the components are at most the
distance $d(z, p)$ in the product, $\zeta$ is increasing and $\delta$ is decreasing in the
distance, and a bound $D$ for the distance from $p$ along a geodesic of the product bounds the
distances in both components. For the Hessian bound, the vector on the left is the pair of the
vectors of the factors, so its squared norm is the sum of two squared norms, each at most
$\tfrac14 (\zeta_D - \delta_D)^2$ times the squared distance of the components. If the factors
have different bounds, the weaker ones hold for both
([](#prop-riemannian-optimization-core-curvature-bounds-mono)). As a Riemannian manifold the
product has planes of curvature zero, spanned by one vector of each factor. This is consistent:
the constant $\zeta$ depends only on $\min\{\kappa_{\min}, 0\}$ and $\delta$ only on
$\max\{\kappa_{\max}, 0\}$.

```{prf:proposition} Sets and averages in a product
:label: prop-riemannian-optimization-core-product-sets
:nonumber:

The product of two geodesically convex sets is geodesically convex. The components of a
geodesic average of points of the product are the geodesic averages of the components, for the
same weights.
```

## Saddle functions

Let $f \colon M \times N \to \mathbb{R}$, to be minimized in the first variable over
$X \subseteq M$ and maximized in the second over $Y \subseteq N$.

```{prf:definition} Saddle point
:label: def-riemannian-optimization-core-saddle-point
:nonumber:

A pair $(x^\ast, y^\ast)$ with $x^\ast \in X$ and $y^\ast \in Y$ is a *saddle point* of $f$ on
$X \times Y$ if $f(x^\ast, y) \le f(x^\ast, y^\ast) \le f(x, y^\ast)$ for all $x \in X$ and
$y \in Y$.
```

```{prf:definition} Approximate saddle point
:label: def-riemannian-optimization-core-approx-saddle-point
:nonumber:

A pair $(x, y)$ with $x \in X$ and $y \in Y$ is an *$\varepsilon$-saddle point* of $f$ on
$X \times Y$ if $f(x, b) - f(a, y) \le \varepsilon$ for all $a \in X$ and $b \in Y$.
```

```{prf:definition} Convex-concave function
:label: def-riemannian-optimization-core-convex-concave
:nonumber:

The function $f$ is *convex-concave* on $X \times Y$ if $f(\cdot, y)$ is geodesically convex on
$X$ for every $y \in Y$, and $-f(x, \cdot)$ is geodesically convex on $Y$ for every $x \in X$.
```

```{prf:definition} Saddle subgradient
:label: def-riemannian-optimization-core-saddle-subgradient
:nonumber:

A tangent vector $w = (w_1, w_2)$ of the product at $z = (x, y)$ is a *saddle subgradient with
modulus $\mu$* of $f$ on $X \times Y$ if $w_1$ is a subgradient with modulus $\mu$ of
$f(\cdot, y)$ at $x$ on $X$, and $w_2$ is a subgradient with modulus $\mu$ of $-f(x, \cdot)$ at
$y$ on $Y$.
```

```{prf:definition} Saddle proximal point
:label: def-riemannian-optimization-core-saddle-proximal-point
:nonumber:

Let $\eta \gt 0$. A pair $p = (p_1, p_2)$ is a *saddle proximal point* of $z = (x, y)$ if $p_1$
is a proximal point of $x$ for $f(\cdot, p_2)$ on $X$, and $p_2$ is a proximal point of $y$ for
$-f(p_1, \cdot)$ on $Y$.
```

For a differentiable function the saddle subgradient is $(\nabla_x f, -\nabla_y f)$, the
operator whose zeros are the saddle points; a method for a saddle point problem is a method for
this operator on the product. By the definitions, a saddle proximal point of $(x, y)$ is the
same as a saddle point on $X \times Y$ of the function
$f(a, b) + \tfrac{1}{2\eta} d(a, x)^2 - \tfrac{1}{2\eta} d(b, y)^2$ of $(a, b)$; the papers
define the proximal operator of a min-max problem through the min-max problem for this
function.

```{prf:proposition} Saddle points and approximate saddle points
:label: prop-riemannian-optimization-core-saddle-point-iff
:nonumber:

A pair is a saddle point of $f$ on $X \times Y$ if and only if it is a $0$-saddle point.
```

```{prf:proposition} The gap inequality
:label: prop-riemannian-optimization-core-saddle-gap
:nonumber:

Let $w$ be a saddle subgradient with modulus $\mu$ of $f$ at $z = (x, y)$, and let
$c = (a, b)$ with $a \in X$ and $b \in Y$. Then

$$
f(x, b) - f(a, y) + \frac{\mu}{2}\, d(z, c)^2 \le \langle -w, \log_z c \rangle .
$$
```

The two subgradient inequalities, for $f(\cdot, y)$ at the point $a$ and for $-f(x, \cdot)$ at
the point $b$, add up to the claim; the terms $f(x, y)$ cancel. For $c$ a saddle point the left
side is at least $\tfrac{\mu}{2} d(z, c)^2$. This is the inequality
$\mu\, d(z, z^\ast)^2 \le \langle -v(z), \log_z z^\ast \rangle$ that the analyses of min-max
methods start from, here with the gap on the left and for every comparator.

```{prf:proposition} A saddle proximal point is not farther than a saddle point
:label: prop-riemannian-optimization-core-saddle-prox-fejer
:nonumber:

Let $p$ be a saddle proximal point of $z$, and let $z^\ast$ be a saddle point of $f$ on
$X \times Y$. Then $d(p, z) \le d(z^\ast, z)$.
```

```{prf:proposition} The optimality condition of a saddle proximal point
:label: prop-riemannian-optimization-core-saddle-prox-optimality
:nonumber:

Let both factors satisfy an upper cosine inequality, let $X$ and $Y$ be geodesically convex and
$f$ convex-concave on $X \times Y$, and let $p$ be a saddle proximal point of $z$. Then
$\tfrac1\eta \log_p z$ is a saddle subgradient of $f$ at $p$, and
$\langle \log_p z, \log_p z^\ast \rangle \le 0$ for every saddle point $z^\ast$ of $f$ on
$X \times Y$.
```

The first is Lemma 29 of @martinezrubio2024convergence for min-max problems, and Lemma 37 of
@martinezrubio2025accelerated. It needs no geometry: add the two minimality properties of $p$,
evaluated at the components of $z^\ast$, and use the two inequalities of the saddle point. The
second is the optimality condition of the proximal problem
([](#prop-riemannian-optimization-core-prox-optimality)) in each variable, followed by the gap
inequality for $c = z^\ast$.

```{prf:proposition} Jensen's inequality for geodesic averages in two variables
:label: prop-riemannian-optimization-core-saddle-jensen
:nonumber:

Let $X$ and $Y$ be geodesically convex and $f$ convex-concave on $X \times Y$. Let
$z_0, \dots, z_t$ with $z_i = (x_i, y_i)$ and $c = (a, b)$ be points of $X \times Y$, and let
$(\bar x, \bar y)$ be the uniform geodesic average of $z_0, \dots, z_t$. Then
$(\bar x, \bar y) \in X \times Y$ and

$$
(t + 1) \bigl( f(\bar x, b) - f(a, \bar y) \bigr)
  \le \sum_{i=0}^{t} \bigl( f(x_i, b) - f(a, y_i) \bigr) .
$$
```

This is Jensen's inequality ([](#cor-riemannian-optimization-core-geodesic-average-uniform))
for $f(\cdot, b)$ and for $-f(a, \cdot)$, with the averages taken in each component. The papers
use it to pass from the iterates of a min-max method to one point
[@roux2025implicit, Fact 19].

## Two bounds for sequences

Inexact methods allow an error of relative size $(t + c)^{-2}$ in step $t$. Two elementary
bounds turn this into a constant factor.

```{prf:proposition} A product bound
:label: prop-riemannian-optimization-core-product-bound
:nonumber:

For $c \gt 1$ and $T \ge 0$,

$$
\prod_{t=0}^{T} \frac{1}{1 - (t + c)^{-2}} = \frac{c\, (c + T)}{(c - 1)(c + T + 1)}
  \le \frac{c}{c - 1} .
$$
```

```{prf:proposition} A sum bound
:label: prop-riemannian-optimization-core-sum-bound
:nonumber:

For $T \ge 0$, $\sum_{t=0}^{T-1} (t + 2)^{-2} \le 1$.
```

The first is Proposition 20 of @martinezrubio2024convergence, by induction on $T$. The second
is Proposition 14 of @roux2025implicit; the proof there uses the value $\pi^2/6$ of the full
series, and here the partial sums are bounded by $1 - 1/(T + 1)$ through
$(t + 2)^{-2} \le \tfrac{1}{t+1} - \tfrac{1}{t+2}$.

## Coverage

This entry contains the setting, the geometric lemmas and the convex analysis that the entries
on single papers share. The comparison inequalities are hypotheses. The only space for which
this entry proves them is Euclidean space, where they hold with equality. For hyperbolic spaces,
caps of radius less than $\pi/2$ in spheres, their rescalings and products they are proved in
[Spaces of constant curvature](../constant-curvature-spaces/index.md)
([](#thm-constant-curvature-spaces-hyperbolic-curvature),
[](#thm-constant-curvature-spaces-cap-curvature-bounds)); caps of radius $\pi/2$ or more are
not treated. Functions have no derivative here: gradients are fields of vectors that satisfy
first-order inequalities, and the equivalence of the two forms of convexity for differentiable
functions is not proved. The existence of proximal points and of projections needs
compactness, which is not part of the setting of this entry. On compact sets it is proved in
the entry on gradient descent and the proximal point method
([](#prop-riemannian-gd-proximal-point-proximal-exists),
[](#prop-riemannian-gd-proximal-point-projection-exists)). For functions of two variables this
entry has the definitions and the facts above, but no minimax theorem. A minimax theorem of
Sion's type for geodesic spaces is proved in the entry on min-max optimization
([](#thm-riemannian-min-max-acceleration-sion)), and saddle points of convex-concave
functions exist on compact sets ([](#prop-riemannian-implicit-optimism-saddle-exists)).

## The formal statements at a glance

```{literalinclude} ../../lean/Lemmata/Riemannian/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/riemannian-optimization-core.md
```

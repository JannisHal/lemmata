---
title: "Spaces of constant curvature"
numbering:
  headings: false
---

```{include} ../_generated/provenance/constant-curvature-spaces.md
```

:::{note}
This entry does not formalize one paper. It constructs the model spaces of constant curvature as
geodesic spaces in the sense of
[Riemannian optimization: the core](../riemannian-optimization-core/index.md), so that the
results of the core and of the entries built on it apply to spaces that are not flat. It
constructs hyperbolic space of curvature $-1$ in the hyperboloid model
[@ratcliffe2019foundations, Chapter 3; @bridson1999metric, Chapter I.2], over an arbitrary real
inner product space, with its distance, logarithm, exponential map, geodesics and parallel
transport, and proves the hyperbolic law of cosines. It then proves for this space the three
comparison inequalities that the core takes as hypotheses. One of them is the trigonometric
distance bound of Zhang and Sra [@zhang2016first, Lemma 18 and Corollary 19 of the arXiv
version], which is proved here in another way. Multiplying all distances by a constant gives
the hyperbolic spaces of every negative curvature, and with the products of the core the
inequalities hold for products of such spaces and Euclidean spaces. For positive curvature it
constructs the unit sphere of an arbitrary real inner product space with the angular distance,
its logarithm, exponential map and parallel transport, and proves that every closed cap of
radius less than $\pi/2$ is a geodesic space satisfying the three inequalities for the
curvature $1$; by scaling, caps of every positive curvature satisfy them.
:::

The core proves its results for a *geodesic space*: a metric space $M$ with an inner product
space $T_x M$ at every point, a logarithm $\log_x \colon M \to T_x M$, points $\gamma_{xy}(t)$ of
geodesics and isometries $\Gamma_x^y \colon T_x M \to T_y M$, subject to eight laws. The only
geodesic space that the core constructs is Euclidean space. This entry constructs hyperbolic
space, the simplest space of negative curvature, and with it the laws become theorems about
explicit formulas. The results of the core on optimization assume, in addition, three
*comparison inequalities* with constants that depend on bounds for the curvature. For
hyperbolic space they are proved below, first for the curvature $-1$ and then, by scaling, for
every negative curvature. The last part does the same for positive curvature, where the space
is a cap of the sphere: the whole sphere is not a geodesic space in the sense of the core,
because antipodal points are joined by many shortest arcs.

Throughout, $V$ is a real inner product space. Its dimension is arbitrary and may be infinite;
for $V = \mathbb{R}^n$ the space constructed here is the hyperbolic space of dimension $n$.

## The Minkowski form and the hyperboloid

The ambient space is $\mathbb{R} \times V$. A vector $\xi = (\xi_0, \xi_s)$ has the *time
coordinate* $\xi_0$ and the *spatial part* $\xi_s$.

```{prf:definition} The Minkowski form
:label: def-constant-curvature-spaces-mink
:nonumber:

The *Minkowski form* on $\mathbb{R} \times V$ is
$\langle \xi, \eta \rangle_L = \langle \xi_s, \eta_s \rangle - \xi_0 \eta_0$.
```

The points of hyperbolic space are the vectors $\xi$ with $\langle \xi, \xi \rangle_L = -1$ and
$\xi_0 \gt 0$, the upper sheet of a hyperboloid. Such a vector is determined by its spatial
part, because $\xi_0 = \sqrt{1 + \|\xi_s\|^2}$. In Lean a point of the type `Hyperbolic V` is
therefore a structure with the single field `space`, an element of $V$; the type is not $V$
itself, which already carries the distance of Euclidean space.

```{prf:definition} The time coordinate of a point
:label: def-constant-curvature-spaces-time
:nonumber:

The *time coordinate* of the point with the spatial part $v$ is $\sqrt{1 + \|v\|^2}$.
```

```{prf:definition} The vector of a point
:label: def-constant-curvature-spaces-vec
:nonumber:

The *vector* of the point with the spatial part $v$ is
$(\sqrt{1 + \|v\|^2},\, v) \in \mathbb{R} \times V$.
```

Below, a point $x$ is identified with its vector $(x_0, x_s)$.

```{prf:proposition} The points of the hyperboloid
:label: prop-constant-curvature-spaces-points
:nonumber:

Every point $x$ satisfies $\langle x, x \rangle_L = -1$ and $x_0 \gt 0$. Every vector $\xi$ of
$\mathbb{R} \times V$ with $\langle \xi, \xi \rangle_L = -1$ and $\xi_0 \gt 0$ is the vector of
a point, and a point is determined by its vector.
```

```{prf:proposition} The reverse Cauchy–Schwarz inequality
:label: prop-constant-curvature-spaces-reverse-cauchy-schwarz
:nonumber:

For two points $x$ and $y$, $\langle x, y \rangle_L \le -1$, with equality if and only if
$x = y$.
```

The vector $\xi = y + \langle x, y \rangle_L\, x$ satisfies $\langle x, \xi \rangle_L = 0$ and
$\langle \xi, \xi \rangle_L = \langle x, y \rangle_L^2 - 1$. On such vectors the Minkowski form is
positive definite, by the proposition on the tangent frame below, so
$\langle x, y \rangle_L^2 \ge 1$, and $\langle x, y \rangle_L \le \|x_s\| \|y_s\| - x_0 y_0 \le 0$.
In the case of equality $\xi = y - x$ has $\langle \xi, \xi \rangle_L = 0$, so it vanishes.

## Tangent vectors

The tangent space of the hyperboloid at $x$ consists of the vectors $\xi$ with
$\langle x, \xi \rangle_L = 0$. With the Minkowski form it is an inner product space, but the
form is not the restriction of an inner product of the ambient space. The core needs an inner
product space at every point, and here it is $V$ itself: two linear maps identify the tangent
space at $x$ with $V$.

```{prf:definition} The map onto the tangent space
:label: def-constant-curvature-spaces-push
:nonumber:

For a point $x$ the linear map $\tau_x \colon V \to \mathbb{R} \times V$ is

$$
\tau_x(w) = \Bigl( \langle x_s, w \rangle ,\; w + \frac{\langle x_s, w \rangle}{1 + x_0}\, x_s
\Bigr) .
$$
```

```{prf:definition} The map from the ambient space
:label: def-constant-curvature-spaces-pull
:nonumber:

For a point $x$ the linear map $\pi_x \colon \mathbb{R} \times V \to V$ is
$\pi_x(\xi) = \xi_s - \tfrac{\xi_0}{1 + x_0}\, x_s$.
```

```{prf:proposition} The tangent frame
:label: prop-constant-curvature-spaces-tangent-frame
:nonumber:

Let $x$ be a point. For all $w \in V$, $\langle x, \tau_x(w) \rangle_L = 0$ and
$\pi_x(\tau_x(w)) = w$. For all $\xi$ with $\langle x, \xi \rangle_L = 0$,
$\tau_x(\pi_x(\xi)) = \xi$. For all $\xi$, $\eta$ with
$\langle x, \xi \rangle_L = \langle x, \eta \rangle_L = 0$,

$$
\langle \pi_x(\xi), \pi_x(\eta) \rangle = \langle \xi, \eta \rangle_L .
$$
```

So $\tau_x$ is an isometry of $V$ onto the tangent space at $x$ with the inverse $\pi_x$. The
map $\tau_x$ is the restriction to $\{0\} \times V$ of the Lorentz boost that takes the point
$(1, 0)$ to $x$. The proposition is a computation with $\langle x_s, \xi_s \rangle = x_0 \xi_0$,
which is the condition $\langle x, \xi \rangle_L = 0$, and $\|x_s\|^2 = x_0^2 - 1$.

## The distance

```{prf:definition} Hyperbolic space as a metric space
:label: def-constant-curvature-spaces-metric-space
:nonumber:

The *hyperbolic distance* of two points is $d(x, y) = \operatorname{arcosh}(-\langle x, y
\rangle_L)$. With it the points form a metric space.
```

```{prf:proposition} The distance
:label: prop-constant-curvature-spaces-distance
:nonumber:

For two points $x$ and $y$, $\cosh d(x, y) = -\langle x, y \rangle_L$.
```

By the reverse Cauchy–Schwarz inequality the argument of $\operatorname{arcosh}$ is at least
$1$, and the distance vanishes only for $x = y$. For the triangle inequality let $a = d(x, y)$
and $b = d(y, z)$. The vectors
$\xi = x - \cosh a \cdot y$ and $\eta = z - \cosh b \cdot y$ are tangent at $y$, with
$\langle \xi, \xi \rangle_L = \sinh^2 a$, $\langle \eta, \eta \rangle_L = \sinh^2 b$ and
$\langle \xi, \eta \rangle_L = \langle x, z \rangle_L + \cosh a \cosh b$. The Cauchy–Schwarz
inequality in the tangent space at $y$ gives

$$
\cosh d(x, z) = -\langle x, z \rangle_L \le \cosh a \cosh b + \sinh a \sinh b = \cosh(a + b) .
$$

## Logarithm and exponential map

```{prf:definition} The logarithm in the ambient space
:label: def-constant-curvature-spaces-amb-log
:nonumber:

For two points $x$ and $y$ with the distance $d = d(x, y)$,

$$
\operatorname{Log}_x y = \frac{d}{\sinh d}\, (y - \cosh d \cdot x) ,
$$

and $\operatorname{Log}_x x = 0$.
```

```{prf:definition} The logarithm
:label: def-constant-curvature-spaces-log
:nonumber:

The *logarithm* of $y$ at $x$ is $\log_x y = \pi_x(\operatorname{Log}_x y) \in V$.
```

```{prf:definition} The exponential map
:label: def-constant-curvature-spaces-exp
:nonumber:

For a point $x$ and $w \in V$, $\exp_x w$ is the point with the spatial part of

$$
\cosh \|w\| \cdot x + \frac{\sinh \|w\|}{\|w\|}\, \tau_x(w) ,
$$

and $\exp_x 0 = x$.
```

In Lean a quotient with the denominator zero is zero. So the formulas give
$\operatorname{Log}_x x = 0$ and $\exp_x 0 = x$ without a case distinction.

```{prf:proposition} The logarithm
:label: prop-constant-curvature-spaces-logarithm
:nonumber:

For two points $x$ and $y$ with $d = d(x, y)$: $\langle x, \operatorname{Log}_x y \rangle_L = 0$,
$\langle \operatorname{Log}_x y, \operatorname{Log}_x y \rangle_L = d^2$, the logarithm of the
geodesic space below is $\pi_x(\operatorname{Log}_x y)$, and

$$
y = \cosh d \cdot x + \frac{\sinh d}{d}\, \operatorname{Log}_x y .
$$
```

```{prf:proposition} The exponential map
:label: prop-constant-curvature-spaces-exponential
:nonumber:

For a point $x$ and $w \in V$, the vector of $\exp_x w$ is
$\cosh \|w\| \cdot x + \tfrac{\sinh \|w\|}{\|w\|} \tau_x(w)$, its distance from $x$ is $\|w\|$,
and $\exp_x(\log_x y) = y$ for every point $y$.
```

The vector $\zeta = \cosh \|w\| \cdot x + \tfrac{\sinh \|w\|}{\|w\|} \tau_x(w)$ has
$\langle \zeta, \zeta \rangle_L = -\cosh^2 \|w\| + \sinh^2 \|w\| = -1$, because $\tau_x(w)$ is
tangent at $x$ and has the square $\|w\|^2$. Its time coordinate is positive, because
$\langle \zeta, x \rangle_L = -\cosh \|w\| \lt 0$ and a vector on the lower sheet has a positive
Minkowski product with every point. So $\zeta$ is the vector of a point, at the distance
$\operatorname{arcosh}(\cosh \|w\|) = \|w\|$ from $x$. Its logarithm at $x$ is $w$, and
conversely the formula for $y$ in the first proposition says $\exp_x(\log_x y) = y$.

## Geodesics

The geodesic from $x$ to $y$ is $\gamma_{xy}(t) = \exp_x(t \log_x y)$.

```{prf:proposition} The points of a geodesic
:label: prop-constant-curvature-spaces-geodesic
:nonumber:

Let $x \ne y$ be points with the distance $d$, and let $t \ge 0$. Then

$$
\gamma_{xy}(t) = \frac{\sinh((1 - t)\, d)}{\sinh d}\, x + \frac{\sinh(t d)}{\sinh d}\, y .
$$
```

A *line* through $x$ is the curve $\ell(s) = \cosh s \cdot x + \sinh s \cdot u$ for a vector $u$
that is tangent at $x$ with $\langle u, u \rangle_L = 1$. By the addition theorems,
$\langle \ell(s), \ell(s') \rangle_L = -\cosh(s' - s)$, so $d(\ell(s), \ell(s')) = |s' - s|$, and

$$
\operatorname{Log}_{\ell(s)} \ell(s') = (s' - s)\, \ell'(s) , \qquad
\ell'(s) = \sinh s \cdot x + \cosh s \cdot u .
$$

The geodesic from $x$ to $y$ is $t \mapsto \ell(t d)$ for $u = \operatorname{Log}_x y / d$. This
gives the proposition, and it gives the laws of a geodesic space that are about the points of a
geodesic: the logarithms at $x$ and at $y$ of the point $\gamma_{xy}(t)$ are
$t \log_x y$ and $(1 - t) \log_y x$, and the logarithms of $x$ and $y$ at this point are
opposite, with lengths in the ratio $t : (1 - t)$.

## Parallel transport

```{prf:definition} Parallel transport in the ambient space
:label: def-constant-curvature-spaces-amb-transport
:nonumber:

For two points $x$ and $y$ the linear map $P_x^y$ of $\mathbb{R} \times V$ is

$$
P_x^y(\xi) = \xi + \frac{\langle y, \xi \rangle_L}{1 - \langle x, y \rangle_L}\, (x + y) .
$$
```

```{prf:definition} Parallel transport
:label: def-constant-curvature-spaces-transport
:nonumber:

The *parallel transport* from $x$ to $y$ is the linear isometry
$\Gamma_x^y = \pi_y \circ P_x^y \circ \tau_x$ of $V$.
```

```{prf:proposition} Parallel transport
:label: prop-constant-curvature-spaces-transport-spec
:nonumber:

Let $x$ and $y$ be points. The transport of the geodesic space below is
$\pi_y \circ P_x^y \circ \tau_x$. For all $\xi$, $\langle y, P_x^y(\xi) \rangle_L = 0$. For all
$\xi$, $\eta$ that are tangent at $x$,
$\langle P_x^y(\xi), P_x^y(\eta) \rangle_L = \langle \xi, \eta \rangle_L$. If
$\langle y, \xi \rangle_L = 0$, then $P_x^y(\xi) = \xi$. And
$P_x^y(\operatorname{Log}_x y) = -\operatorname{Log}_y x$.
```

The map $P_x^y$ takes the tangent space at $x$ isometrically onto the tangent space at $y$. It
takes the direction of the geodesic at $x$ to its direction at $y$, and it fixes the tangent
vectors at $x$ that are orthogonal to this direction, since they are orthogonal to $y$ as
well. This is the parallel transport along the geodesic from $x$ to $y$. The transport back is
the inverse: $P_y^x(P_x^y(\xi)) = \xi$ for $\xi$ tangent at $x$.

## Hyperbolic space as a geodesic space

```{prf:definition} Hyperbolic space as a geodesic space
:label: def-constant-curvature-spaces-geodesic-space
:nonumber:

Hyperbolic space over $V$, with the tangent space $V$ at every point, the logarithm $\log_x y$,
the points $\gamma_{xy}(t) = \exp_x(t \log_x y)$ and the transport $\Gamma_x^y$, is a geodesic
space in the sense of the [core](../riemannian-optimization-core/index.md).
```

```{prf:definition} The exponential map of hyperbolic space
:label: def-constant-curvature-spaces-exp-map
:nonumber:

Hyperbolic space has an exponential map in the sense of the core: $\log_x(\exp_x w) = w$ for
every point $x$ and every $w \in V$.
```

The two definitions are instances in Lean, and their proofs are the eight laws of a geodesic
space and the law of the exponential map. After them every definition and every theorem of the
core applies to hyperbolic space. The tangent space is the same inner product space $V$ at
every point; a tangent vector $w \in V$ at $x$ stands for the vector $\tau_x(w)$ of the ambient
space.

```{prf:theorem} The hyperbolic law of cosines
:label: thm-constant-curvature-spaces-law-of-cosines
:nonumber:

For three points $x$, $y$, $p$ with $a = d(x, y)$ and $b = d(x, p)$,

$$
\cosh d(y, p) = \cosh a \cosh b - \frac{\sinh a}{a}\, \frac{\sinh b}{b}\,
  \langle \log_x y, \log_x p \rangle .
$$
```

The inner product is $a b \cos \theta$ for the angle $\theta$ at $x$ between the geodesics to
$y$ and to $p$, so this is the law $\cosh c = \cosh a \cosh b - \sinh a \sinh b \cos \theta$ of
hyperbolic trigonometry. It follows by taking the Minkowski product of
$y = \cosh a \cdot x + \tfrac{\sinh a}{a} \operatorname{Log}_x y$ and
$p = \cosh b \cdot x + \tfrac{\sinh b}{b} \operatorname{Log}_x p$. For $a = 0$ the quotient
$\sinh a / a$ is zero in Lean, and so is the logarithm of $y$.

## The comparison inequalities

The core takes three inequalities as hypotheses on a geodesic space: the upper cosine
inequality for a lower curvature bound, the lower cosine inequality for an upper curvature
bound, and the Hessian bound for both. For a Riemannian manifold they follow from comparison
theorems of Riemannian geometry, which are not available in Mathlib. For hyperbolic space they are
proved here, from the formulas of the previous sections. The constant of curvature $-1$ at the
distance $r$ is $\zeta_r = r \coth r$, with $\zeta_0 = 1$.

```{prf:theorem} The upper cosine inequality
:label: thm-constant-curvature-spaces-cosine-upper
:nonumber:

Hyperbolic space satisfies the upper cosine inequality of the core for the curvature $-1$: for
all points $x$, $y$, $p$,

$$
2 \langle \log_x y, \log_x p \rangle
  \le \zeta_{d(x, p)}\, d(x, y)^2 + d(x, p)^2 - d(y, p)^2 .
$$
```

```{prf:theorem} The lower cosine inequality
:label: thm-constant-curvature-spaces-cosine-lower
:nonumber:

Hyperbolic space satisfies the lower cosine inequality of the core for the curvature $-1$: for
all points $x$, $y$, $p$,

$$
d(x, y)^2 + d(x, p)^2 - d(y, p)^2 \le 2 \langle \log_x y, \log_x p \rangle .
$$
```

```{prf:theorem} The Hessian bound
:label: thm-constant-curvature-spaces-hessian-bound
:nonumber:

Hyperbolic space satisfies the Hessian bound of the core for the curvature bounds $-1$ and
$-1$: for all points $x$, $y$, $p$ and every $D$ with $d(p, \gamma_{xy}(t)) \le D$ for
$t \in [0, 1]$,

$$
\Bigl\| \Gamma_y^x \log_y p - \log_x p + \frac{\zeta_D + 1}{2} \log_x y \Bigr\|
  \le \frac{\zeta_D - 1}{2}\, d(x, y) .
$$
```

```{prf:theorem} The curvature bounds of hyperbolic space
:label: thm-constant-curvature-spaces-curvature-bounds
:nonumber:

For all real numbers $\kappa_{\min} \le -1 \le \kappa_{\max}$, hyperbolic space satisfies the
three comparison inequalities of the core for the curvature bounds $\kappa_{\min}$ and
$\kappa_{\max}$.
```

So every theorem of the core, and of the entries built on it, that assumes comparison
inequalities for bounds $\kappa_{\min} \le -1$ and $\kappa_{\max} \ge -1$ holds in hyperbolic
space of every dimension without a geometric hypothesis. The last theorem follows from the
first three, because the inequalities become weaker when $\kappa_{\min}$ decreases and
$\kappa_{\max}$ increases ([core](../riemannian-optimization-core/index.md)). For
$\kappa_{\max} = 0$ the second inequality says that hyperbolic space is a space of nonpositive
curvature in the sense of comparison geometry.

For real numbers the two cosine inequalities are a statement about the law of cosines.

```{prf:theorem} The trigonometric distance bound
:label: thm-constant-curvature-spaces-trigonometric-bound
:nonumber:

Let $\kappa \lt 0$ and $s = \sqrt{-\kappa}$. Let $a, b, c \ge 0$ and $k \in [-1, 1]$ with

$$
\cosh(s c) = \cosh(s a) \cosh(s b) - \sinh(s a) \sinh(s b)\, k .
$$

Then

$$
a^2 + b^2 - 2 a b k \le c^2 \le \zeta_b\, a^2 + b^2 - 2 a b k ,
\qquad \zeta_b = s b \coth(s b) .
$$
```

The equation is the law of cosines of the hyperbolic plane of curvature $\kappa$, for a
triangle with the sides $a$, $b$, $c$ and the angle of cosine $k$ between the sides $a$ and
$b$. The upper bound is the trigonometric distance bound of Zhang and Sra: their Lemma 18 for
$\kappa = -1$ and their Corollary 19 for $\kappa \lt 0$, which by the comparison theorem of
Toponogov give their Lemma 6 for spaces of curvature at least $\kappa$ [@zhang2016first]. The
lower bound says that the third side of a hyperbolic triangle is at least as long as in the
Euclidean triangle with the same two sides and the same angle.

**The frame of a line.** Let $x \ne y$, $a = d(x, y)$ and
$u = \operatorname{Log}_x y / a$, so that the geodesic from $x$ to $y$ is the line
$\ell(s) = \cosh s \cdot x + \sinh s \cdot u$ for $0 \le s \le a$. Write

$$
p = \alpha\, x + \beta\, u + n , \qquad \alpha = -\langle x, p \rangle_L = \cosh d(x, p) , \quad
\beta = \langle u, p \rangle_L ,
$$

with $n$ orthogonal to $x$ and $u$, and $m^2 = \langle n, n \rangle_L = \alpha^2 - \beta^2 - 1$.
The number $m$ is the hyperbolic sine of the distance from $p$ to the line. The distance
$\rho(s)$ from $p$ to $\ell(s)$ has
$\cosh \rho(s) = C(s) = \alpha \cosh s - \beta \sinh s$. With $\psi = \rho / \sinh \rho$ and
$j = \psi\, C' = \tfrac12 (\rho^2)'$, the logarithm of $p$ at $\ell(s)$, transported to $x$
along the line, is

$$
P_{\ell(s)}^x \bigl( \operatorname{Log}_{\ell(s)} p \bigr) = \psi(s)\, n - j(s)\, u .
$$

So the three inequalities for the points $x$, $y$, $p$ are statements about the two real
functions $\psi$ and $j$ on $[0, a]$: the inner product
$\langle \log_x y, \log_x p \rangle$ is $-a\, j(0)$, the squared distances are $\rho(0)^2$ and
$\rho(a)^2$, and the vector in the Hessian bound is the increment over $[0, a]$ of
$f(s) = \psi(s)\, n + (\tfrac{\zeta_D + 1}{2}\, s - j(s))\, u$.

**The derivatives.** If $p$ is not on the line, then $m \gt 0$, $\rho \gt 0$, and

$$
\psi' = -F(\rho)\, C' , \qquad j' = 1 + F(\rho)\, m^2 , \qquad
F(r) = \frac{r \cosh r - \sinh r}{\sinh^3 r} .
$$

The function $F$ is nonnegative, $F(r) \sinh^2 r = \zeta_r - 1$, and $F$ is decreasing. The
last fact is the inequality $3 \sinh r \cosh r \le r\, (1 + 2 \cosh^2 r)$ for $r \ge 0$, a
hyperbolic form of the Cusa–Huygens inequality; the derivative of the difference of its two
sides is $4 \sinh r\, (r \cosh r - \sinh r) \ge 0$. Since $\sinh^2 \rho - m^2 = C'^2$, also
$m^2 \le \sinh^2 \rho(s)$ for all $s$.

**The cosine inequalities.** With $b = \rho(0) = d(x, p)$ these facts give
$1 \le j' \le \zeta_b$. Where $\rho \le b$, $F(\rho)\, m^2 \le F(\rho) \sinh^2 \rho
= \zeta_\rho - 1 \le \zeta_b - 1$. Where $\rho \ge b$, $F(\rho)\, m^2 \le F(b) \sinh^2 b
= \zeta_b - 1$. Integrating $j' - 1 \ge 0$ and $j' - \zeta_b \le 0$ twice over $[0, a]$ gives

$$
a^2 \le \rho(a)^2 - \rho(0)^2 - 2 a\, j(0) \le \zeta_b\, a^2 ,
$$

which are the two cosine inequalities. The constant $\zeta$ is taken at the distance $d(x, p)$
of the starting point, although the distance from $p$ can grow along the geodesic; this is what
the monotonicity of $F$ is needed for.

**The Hessian bound.** With $\bar c = (\zeta_D + 1)/2$ and $h = (\zeta_D - 1)/2$,

$$
\|f'\|^2 = F(\rho)^2 C'^2 m^2 + (\bar c - j')^2
  = h^2 - F(\rho)\, m^2\, (\zeta_D - \zeta_\rho) \le h^2
$$

where $\rho \le D$, and the mean value inequality bounds the increment of $f$ over $[0, a]$ by
$h\, a$.

**A point on the line.** If $m = 0$, then $\alpha = \cosh s_0$ and $\beta = \sinh s_0$ for a
real number $s_0$, $\rho(s) = |s - s_0|$ and $j(s) = s - s_0$, and the three inequalities hold
by direct computation, the lower cosine inequality with equality.

**Comparison with the proof of Zhang and Sra.** They fix $b$ and $k$, consider
$g(a) = \cosh \sqrt{\zeta_b a^2 + b^2 - 2 a b k}$, show $g'' \ge g$, and compare $g$ with
$\cosh c$, which as a function of $a$ solves $f'' = f$ with the same initial values. The proof
here bounds the second derivative of the squared distance along the geodesic instead. It gives
the lower cosine inequality and the Hessian bound by the same computation.

## Scaling and other curvatures

Multiplying all distances of a space by $s \gt 0$ divides its curvature by $s^2$. For a metric
space $M$ the type `Scaled s M` is a structure with the single field `point`, a point of $M$;
below it is written $s M$.

```{prf:definition} The scaled metric
:label: def-constant-curvature-spaces-scaled-metric
:nonumber:

For a metric space $M$ and $s \gt 0$, the space $s M$ has the points of $M$ and the distance
$s\, d(x, y)$.
```

```{prf:definition} The scaled geodesic space
:label: def-constant-curvature-spaces-scaled-geodesic-space
:nonumber:

For a geodesic space $M$ and $s \gt 0$, the space $s M$ is a geodesic space with the tangent
spaces, the points of geodesics and the transport of $M$, and with the logarithm
$s \log_x y$.
```

```{prf:definition} The exponential map of the scaled space
:label: def-constant-curvature-spaces-scaled-exp-map
:nonumber:

If $M$ has an exponential map, then so does $s M$: the exponential of a tangent vector $a$ at
$x$ is the point $\exp_x(a / s)$ of $M$.
```

```{prf:proposition} The scaled space
:label: prop-constant-curvature-spaces-scaled-spec
:nonumber:

In $s M$ the distance of $x$ and $y$ is $s\, d(x, y)$, the logarithm of $y$ at $x$ is
$s \log_x y$, and the points $\gamma_{xy}(t)$ and the transport $\Gamma_x^y$ are those of $M$.
```

```{prf:proposition} The exponential map of the scaled space
:label: prop-constant-curvature-spaces-scaled-exponential
:nonumber:

If $M$ has an exponential map, the exponential of $a$ at $x$ in $s M$ is the point
$\exp_x(s^{-1} a)$ of $M$.
```

```{prf:proposition} The constants of the scaled space
:label: prop-constant-curvature-spaces-scaled-constants
:nonumber:

For $s \gt 0$ and all real $\kappa$ and $r$, the constants $\zeta$ and $\delta$ of the core for
the curvature $\kappa / s^2$ at $r$ are the constants for the curvature $\kappa$ at $r / s$.
```

```{prf:theorem} Scaling divides the curvature bounds by $s^2$
:label: thm-constant-curvature-spaces-scaled-curvature
:nonumber:

Let $M$ be a geodesic space and $s \gt 0$. If $M$ satisfies the upper cosine inequality for
$\kappa_{\min}$, then $s M$ satisfies it for $\kappa_{\min} / s^2$. If $M$ satisfies the lower
cosine inequality for $\kappa_{\max}$, then $s M$ satisfies it for $\kappa_{\max} / s^2$. If $M$
satisfies the Hessian bound for $\kappa_{\min}$ and $\kappa_{\max}$, then $s M$ satisfies it
for $\kappa_{\min} / s^2$ and $\kappa_{\max} / s^2$.
```

Every term of the three inequalities is homogeneous: the inner products and the squared
distances are multiplied by $s^2$, the vectors in the Hessian bound by $s$, and the constants
are unchanged, because a distance $s r$ in $s M$ is the distance $r$ in $M$. The condition on
the bound $D$ of the distances along a geodesic, and for positive $\kappa_{\max}$ the condition
$D \sqrt{\kappa_{\max}} \lt \pi$, are equivalent to the conditions for $D / s$ in $M$.

```{prf:theorem} Hyperbolic space of curvature $-1/s^2$
:label: thm-constant-curvature-spaces-hyperbolic-curvature
:nonumber:

For $s \gt 0$, the scaled hyperbolic space $s H$, with $H$ the hyperbolic space over $V$,
satisfies the three comparison inequalities of the core for all curvature bounds
$\kappa_{\min} \le -1/s^2 \le \kappa_{\max}$.
```

```{prf:theorem} A model space for every nonpositive curvature
:label: thm-constant-curvature-spaces-model-space
:nonumber:

For every real inner product space $V$ and every $\kappa \le 0$ there is a geodesic space with
an exponential map, with the tangent space $V$ at every point, that satisfies the three
comparison inequalities for the curvature bounds $\kappa_{\min} = \kappa_{\max} = \kappa$.
```

For $\kappa \lt 0$ the space is the hyperbolic space over $V$ scaled by $s = 1/\sqrt{-\kappa}$,
and for $\kappa = 0$ it is $V$ with the Euclidean structure of the core. Its upper cosine
inequality has the constant
$\zeta_r = r \sqrt{-\kappa}\, \coth(r \sqrt{-\kappa})$ of the core.

```{prf:theorem} Products
:label: thm-constant-curvature-spaces-product
:nonumber:

Let $H$ and $H'$ be the hyperbolic spaces over $V$ and over $W$, and let $s, s' \gt 0$. Let
$\kappa_{\min} \le -1/s^2$, $\kappa_{\min} \le -1/s'^2$ and $\kappa_{\max} \ge 0$. Then the
products $s H \times s' H'$ and $s H \times W$, with $W$ as a Euclidean space, satisfy the three
comparison inequalities for the curvature bounds $\kappa_{\min}$ and $\kappa_{\max}$.
```

The products are those of the [core](../riemannian-optimization-core/index.md), which proves
that a product satisfies a comparison inequality if both factors do, for the same bounds. They
are the spaces of min-max problems. A product of two hyperbolic planes contains flat planes, so
its curvature is not constant: it lies between the smaller of the two curvatures and $0$. The
comparison inequalities for an upper bound $\kappa_{\max} \le 0$ do not depend on
$\kappa_{\max}$, since the constant $\delta$ is $1$ for all of them; they say that the
curvature is nonpositive. This is why the last theorem of the previous section holds for
$\kappa_{\max} = -1$ and the statement for products is made for $\kappa_{\max} \ge 0$.

## The sphere

Positive curvature is modelled on the unit sphere. Its points are the unit vectors of the real
inner product space $V$, and the distance of two points is the angle between them. In Lean a
point of the type `Sphere V` is a structure with the fields `vec`, a vector of $V$, and `unit`,
the proof that it has norm $1$. The sphere of Mathlib, `Metric.sphere 0 1`, inherits the
distance of $V$, which is the length of the chord rather than of the arc.

```{prf:definition} The sphere as a metric space
:label: def-constant-curvature-spaces-sphere-metric
:nonumber:

The *angular distance* of two points of the sphere is the angle
$d(x, y) = \arccos \langle x, y \rangle \in [0, \pi]$. With it the points form a metric
space.
```

```{prf:proposition} The angular distance
:label: prop-constant-curvature-spaces-sphere-distance
:nonumber:

For two points $x$ and $y$ of the sphere, $d(x, y)$ is the angle between $x$ and $y$,
$\cos d(x, y) = \langle x, y \rangle$, and $d(x, y) \le \pi$.
```

The triangle inequality for angles between unit vectors is in Mathlib. Two facts about a cap
$\{x : d(x, c) \le r\}$ with $r \lt \pi/2$ are used throughout. Two of its points have distance at
most $2 r \lt \pi$, so no two are antipodal. And if $d(x, y) = d(x, z) + d(z, y)$ for two points
$x$, $y$ of the cap, then $z$ is in the cap as well: such a $z$ is a nonnegative combination
$a x + b y$ with $a + b \ge 1$, so $\langle z, c \rangle \ge (a + b) \cos r \ge \cos r$.

## Tangent spaces, logarithm and exponential map of the sphere

```{prf:definition} The tangent spaces of the sphere
:label: def-constant-curvature-spaces-sphere-tangent
:nonumber:

The tangent space at a point $x$ of the sphere is the hyperplane
$T_x = \{w \in V : \langle x, w \rangle = 0\}$ with the inner product of $V$.
```

Unlike in hyperbolic space, the tangent spaces at different points are different subspaces of
$V$; the core allows this. Below, $\operatorname{sinc} s = \sin s / s$ with
$\operatorname{sinc} 0 = 1$.

```{prf:definition} The logarithm of the sphere
:label: def-constant-curvature-spaces-sphere-log
:nonumber:

For two points $x$ and $y$ with $d = d(x, y)$, the *logarithm* of $y$ at $x$ is

$$
\log_x y = \frac{1}{\operatorname{sinc} d}\, (y - \cos d \cdot x) \in T_x .
$$
```

```{prf:definition} The exponential map of the sphere
:label: def-constant-curvature-spaces-sphere-exp
:nonumber:

For a point $x$ and $w \in T_x$, the *exponential* $\exp_x w$ is the point
$\cos \|w\| \cdot x + \operatorname{sinc} \|w\| \cdot w$ of the sphere.
```

For $d = \pi$ the factor $1 / \operatorname{sinc} \pi$ is $1/0$, which is $0$ in Lean; the
logarithm is used only for $d \lt \pi$, where the shortest arc from $x$ to $y$ is unique. The
exponential map is defined on the whole tangent space; it goes around the great circle and is
injective only on the ball of radius $\pi$.

```{prf:proposition} The logarithm of the sphere
:label: prop-constant-curvature-spaces-sphere-logarithm
:nonumber:

For two points $x$ and $y$ with $d = d(x, y)$, $\log_x y$ is the vector
$(y - \cos d \cdot x) / \operatorname{sinc} d$, orthogonal to $x$. If $d \lt \pi$, then
$\|\log_x y\| = d$ and

$$
y = \cos d \cdot x + \operatorname{sinc} d \cdot \log_x y .
$$
```

```{prf:proposition} The exponential map of the sphere
:label: prop-constant-curvature-spaces-sphere-exponential
:nonumber:

For a point $x$ and $w \in T_x$, the vector of $\exp_x w$ is
$\cos \|w\| \cdot x + \operatorname{sinc} \|w\| \cdot w$. If $\|w\| \le \pi$, then
$d(x, \exp_x w) = \|w\|$; if $\|w\| \lt \pi$, then $\log_x (\exp_x w) = w$. And
$\exp_x(\log_x y) = y$ for every point $y$ with $d(x, y) \lt \pi$.
```

The vector $y - \cos d \cdot x$ has the square $1 - \cos^2 d = \sin^2 d$, so the logarithm has the
norm $\sin d / \operatorname{sinc} d = d$. The exponential is a unit vector because $w$ is
orthogonal to $x$, and $\langle x, \exp_x w \rangle = \cos \|w\|$ gives its distance from $x$.

## Great circles and parallel transport

A unit vector $u$ orthogonal to $x$ gives the *great circle*
$C(t) = \cos t \cdot x + \sin t \cdot u$. By the addition theorems
$\langle C(s), C(t) \rangle = \cos(t - s)$, so $d(C(s), C(t)) = |t - s|$ when $|t - s| \le \pi$,
and

$$
\log_{C(s)} C(t) = (t - s)\, C'(s) , \qquad C'(s) = -\sin s \cdot x + \cos s \cdot u ,
$$

when $|t - s| \lt \pi$. For $0 \lt d(x, y) \lt \pi$ the shortest arc from $x$ to $y$ is the great
circle with $u = \log_x y / d(x, y)$, for $0 \le t \le d(x, y)$, and its points are
$\exp_x(t \log_x y)$. This gives the laws of a geodesic space about the points of a geodesic, as
for hyperbolic space.

```{prf:definition} The ambient transport on the sphere
:label: def-constant-curvature-spaces-sphere-move
:nonumber:

For two points $x$ and $y$ of the sphere, the linear map $Q_x^y$ of $V$ is

$$
Q_x^y(w) = w - \frac{\langle y, w \rangle}{1 + \langle x, y \rangle}\, (x + y) .
$$
```

```{prf:definition} Parallel transport on the sphere
:label: def-constant-curvature-spaces-sphere-parallel
:nonumber:

For $d(x, y) \lt \pi$, the *parallel transport* $\Gamma_x^y \colon T_x \to T_y$ is the
restriction of $Q_x^y$, a linear isometry.
```

```{prf:proposition} Parallel transport on the sphere
:label: prop-constant-curvature-spaces-sphere-transport
:nonumber:

Let $d(x, y) \lt \pi$. The transport $\Gamma_x^y$ is $Q_x^y$ on $T_x$, and it preserves inner
products. For $w \in T_x$, $\Gamma_y^x(\Gamma_x^y w) = w$, and $\Gamma_x^y w = w$ if
$\langle y, w \rangle = 0$. And $\Gamma_x^y(\log_x y) = -\log_y x$.
```

The denominator $1 + \langle x, y \rangle$ is positive because $y \ne -x$. The map $Q_x^y$ is the
rotation of the plane of $x$ and $y$ that takes $x$ to $y$, and it fixes the vectors orthogonal
to both. It takes the direction of the arc at $x$ to its direction at $y$, so it is the parallel
transport along the arc. The formula is that of hyperbolic space with the Minkowski form
replaced by the inner product of $V$ and the sign of the correction reversed.

## Caps as geodesic spaces

The whole sphere is not a geodesic space in the sense of the core: two antipodal points are
joined by infinitely many shortest arcs, and a logarithm must have the norm of the distance and
be injective. A closed cap of radius less than $\pi/2$ has neither problem. In Lean the type
`Sphere.Cap c r hr` has the points of the sphere at distance at most $r$ from $c$, where `hr` is
the proof of $r \lt \pi/2$.

```{prf:definition} Caps as metric spaces
:label: def-constant-curvature-spaces-cap-metric
:nonumber:

For a point $c$ of the sphere and $r \lt \pi/2$, the *cap* of radius $r$ around $c$ consists of
the points $x$ with $d(x, c) \le r$, with the angular distance.
```

```{prf:definition} The geodesics of a cap
:label: def-constant-curvature-spaces-cap-arc
:nonumber:

For two points $x$ and $y$ of a cap and $t \in [0, 1]$, the point $\gamma_{xy}(t)$ is
$\exp_x(t \log_x y)$, which lies in the cap; for other $t$ it is $x$.
```

```{prf:definition} Caps as geodesic spaces
:label: def-constant-curvature-spaces-cap-geodesic-space
:nonumber:

A cap of radius $r \lt \pi/2$, with the tangent spaces $T_x$, the logarithm $\log_x y$, the
points $\gamma_{xy}(t)$ and the transport $\Gamma_x^y$, is a geodesic space in the sense of the
[core](../riemannian-optimization-core/index.md).
```

```{prf:proposition} The geodesics of a cap
:label: prop-constant-curvature-spaces-cap-geodesic
:nonumber:

In a cap of radius $r \lt \pi/2$ the distance is that of the sphere and at most $2 r$, the
logarithm is $\log_x y$, and the transport from $x$ to $y$ is $Q_x^y$ on $T_x$. For
$t \in [0, 1]$ the point of the geodesic from $x$ to $y$ is $\exp_x(t \log_x y)$, and if
$x \ne y$, with $d = d(x, y)$,

$$
\gamma_{xy}(t) = \frac{\sin((1 - t)\, d)}{\sin d}\, x + \frac{\sin(t d)}{\sin d}\, y .
$$
```

The point $\gamma_{xy}(t)$ lies in the cap because $d(x, y) = d(x, \gamma_{xy}(t)) +
d(\gamma_{xy}(t), y)$. In contrast to hyperbolic space, a cap has no exponential map in the
sense of the core, which requires $\log_x(\exp_x w) = w$ for every tangent vector $w$. The
results of the core that use the exponential map, such as the existence of exact gradient
steps, do not apply to caps; the others do.

```{prf:proposition} The logarithms of a cap
:label: prop-constant-curvature-spaces-cap-logarithms
:nonumber:

Let $x$ be a point of a cap of radius $r \lt \pi/2$ around $c$, and $w \in T_x$. Then $w$ is
the logarithm at $x$ of a point of the cap if and only if $\|w\| \lt \pi$ and
$d(\exp_x w, c) \le r$. If $w \ne 0$, the cap has no exponential map in the sense of the
core.
```

The second statement follows from the first applied to the vector of the norm $\pi$ in the
direction of $w$: its exponential map would be a point of the cap with this logarithm. So in a
cap a gradient step $\exp_x(-\eta g)$ with $\eta \|g\| \lt \pi$ is a point of the space exactly
when it stays in the cap, and this has to be proved for each algorithm.

```{prf:theorem} The spherical law of cosines
:label: thm-constant-curvature-spaces-sphere-law-of-cosines
:nonumber:

For three points $x$, $y$, $p$ of a cap,

$$
\cos d(y, p) = \cos d(x, y) \cos d(x, p) + \operatorname{sinc} d(x, y)\,
  \operatorname{sinc} d(x, p)\, \langle \log_x y, \log_x p \rangle .
$$
```

The inner product is $d(x, y)\, d(x, p) \cos \theta$ for the angle $\theta$ at $x$, so this is the
law $\cos c = \cos a \cos b + \sin a \sin b \cos \theta$ of spherical trigonometry. It holds
also when a point coincides with $x$.

## The comparison inequalities for caps

For curvature $1$ the constants of the core are $\zeta = 1$ and
$\delta_D = D \cot D$ for $0 \lt D \lt \pi$, with $\delta_0 = 1$. The constant $\delta_D$ is
negative for $D \gt \pi/2$, and the inequalities below hold for every $D \lt \pi$.

```{prf:theorem} The comparison inequalities for a cap
:label: thm-constant-curvature-spaces-cap-comparison
:nonumber:

Let $x$, $y$, $p$ be points of a cap and let $D \lt \pi$ with $d(p, \gamma_{xy}(t)) \le D$ for
$t \in [0, 1]$. Then

$$
D \cot D \cdot d(x, y)^2 + d(x, p)^2 - d(y, p)^2 \le 2 \langle \log_x y, \log_x p \rangle
  \le d(x, y)^2 + d(x, p)^2 - d(y, p)^2
$$

and

$$
\Bigl\| \Gamma_y^x \log_y p - \log_x p + \frac{1 + D \cot D}{2} \log_x y \Bigr\|
  \le \frac{1 - D \cot D}{2}\, d(x, y) .
$$
```

```{prf:theorem} The curvature bounds of caps
:label: thm-constant-curvature-spaces-cap-curvature-bounds
:nonumber:

For all real numbers $\kappa_{\min} \le 1 \le \kappa_{\max}$, every cap of radius less than
$\pi/2$ satisfies the three comparison inequalities of the core for the curvature bounds
$\kappa_{\min}$ and $\kappa_{\max}$.
```

The proof follows the hyperbolic one. Let $x \ne y$, $a = d(x, y)$ and $C$ the great circle
from $x$ with $u = \log_x y / a$. Write $p = \langle x, p \rangle x + \langle u, p \rangle u + n$
with $n$ orthogonal to $x$ and $u$. The distance $\rho(s)$ from $p$ to $C(s)$ has
$\cos \rho(s) = \langle C(s), p \rangle$, and with $\psi = \rho / \sin \rho$ and
$j = \psi \langle C', p \rangle$ the logarithm of $p$ at $C(s)$, transported to $x$, is

$$
Q_{C(s)}^x \bigl( \log_{C(s)} p \bigr) = \psi(s)\, n + j(s)\, u ,
$$

because the transport fixes $n$ and takes $C'(s)$ to $u$. As long as $\rho \lt \pi$,

$$
(\rho^2)' = -2 j , \qquad j' = H(\rho)\, \|n\|^2 - 1 , \qquad
(\psi n)' = -H(\rho) \langle C', p \rangle\, n , \qquad
H(r) = \frac{1 - r \cot r}{\sin^2 r} ,
$$

and $\sin^2 \rho = \|n\|^2 + \langle C', p \rangle^2$. At $p$ itself, where $\arccos$ is not
differentiable, the derivatives are computed directly: there $n = 0$ and $j(s) = s_0 - s$ near
the point $s_0$ of the circle at $p$.

With $\bar c = (1 + D \cot D)/2$ and $h = (1 - D \cot D)/2$, the derivative of
$f(s) = \psi(s)\, n + (j(s) + \bar c\, s)\, u$ has

$$
\|f'\|^2 = H^2 \langle C', p \rangle^2 \|n\|^2 + (H \|n\|^2 - 1 + \bar c)^2 \le h^2 ,
$$

because $H \ge 0$ and $H\, (\|n\|^2 + \langle C', p \rangle^2) = 1 - \rho \cot \rho \le
1 - D \cot D$ where $\rho \le D$. The mean value inequality bounds the increment of $f$ over
$[0, a]$ by $h\, a$, which is the Hessian bound. Its component along $u$ gives
$-1 \le j' \le -D \cot D$, and integrating twice gives both cosine inequalities. The upper
cosine inequality needs no bound: every point of the segment is in the cap, so $D = 2 r \lt
\pi$ works. Unlike the hyperbolic proof, no monotonicity of $H$ is needed, because the
constant $\zeta = 1$ does not depend on the distance.

```{prf:proposition} Balls in a cap
:label: prop-constant-curvature-spaces-cap-balls
:nonumber:

In a cap, the points within distance $\rho \lt \pi/2$ of a point $p$ form a geodesically convex
set.
```

The points of a geodesic lie between its endpoints, so the second fact about caps of the
section on the sphere applies to the cap of radius $\rho$ around $p$.

## Positive curvature and products

```{prf:theorem} Caps of curvature $1/s^2$
:label: thm-constant-curvature-spaces-spherical-curvature
:nonumber:

For $s \gt 0$, a cap of radius less than $\pi/2$ scaled by $s$ satisfies the three comparison
inequalities for all curvature bounds $\kappa_{\min} \le 1/s^2 \le \kappa_{\max}$.
```

The scaled cap is the cap of radius $s r$ in the sphere of radius $s$. With
$s = 1/\sqrt{\kappa}$ and $r = \rho \sqrt{\kappa}$ it is the ball of radius
$\rho \lt \pi / (2 \sqrt{\kappa})$ in the sphere of curvature $\kappa \gt 0$, which therefore
satisfies the comparison inequalities for the bounds $\kappa$, $\kappa$. Its distances are at
most $2 \rho$, so $D = 2 \rho$ satisfies the condition $D \sqrt{\kappa} \lt \pi$ of the lower
cosine inequality and of the Hessian bound for every triangle in it.

```{prf:theorem} Products of positive and negative curvature
:label: thm-constant-curvature-spaces-mixed-product
:nonumber:

Let $s, s' \gt 0$, let $C$ be a cap of radius less than $\pi/2$ and $H$ the hyperbolic space
over $W$. Then $s C \times s' H$ satisfies the three comparison inequalities for all curvature
bounds $\kappa_{\min} \le -1/s'^2$ and $\kappa_{\max} \ge 1/s^2$.
```

Both factors satisfy the inequalities for these bounds, and the core proves them for the
product. Such products are the spaces of min-max problems with one player on a sphere and the
other in hyperbolic space.

## Coverage

Covered: the hyperboloid model of hyperbolic space of curvature $-1$ over an arbitrary real
inner product space, as a metric space and as a geodesic space of the core with an exponential
map, with the formulas for the distance, the logarithm, the exponential map, the points of
geodesics and the parallel transport, and the hyperbolic law of cosines; the three comparison
inequalities of the core for this space; the trigonometric distance bound for the hyperbolic
plane of every negative curvature; the scaling of a geodesic space and its effect on the
comparison inequalities; the hyperbolic spaces of every negative curvature; and products of
hyperbolic and Euclidean spaces. For positive curvature: the unit sphere of an arbitrary real
inner product space with the angular distance, its tangent spaces, logarithm, exponential map,
great circles and parallel transport; closed caps of radius less than $\pi/2$ as geodesic
spaces, the exact range of their logarithms and the absence of an exponential map; the
spherical law of cosines; the three comparison inequalities for caps, with the bound $D$ up
to $\pi$; the geodesic convexity of balls of radius less than $\pi/2$; caps of every positive
curvature; and products of caps with hyperbolic spaces.

Not covered: caps of radius $\pi/2$ or more and the whole sphere, which contain antipodal
points joined by many shortest arcs; the comparison inequalities for general Riemannian
manifolds with bounded curvature, which need the comparison theorems of Rauch and Toponogov;
that the spaces constructed here are Riemannian manifolds of constant sectional curvature $-1$
and $1$ in the sense of differential geometry, for which Mathlib has no definition yet; the
other models of hyperbolic space and its isometry group; and the relation to the upper half
plane of Mathlib.

## The formal statements at a glance

```{literalinclude} ../../lean/Lemmata/ConstantCurvature/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/constant-curvature-spaces.md
```

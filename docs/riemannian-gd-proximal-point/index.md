---
title: "Convergence and trade-offs in Riemannian gradient descent and Riemannian proximal point [formalization]"
numbering:
  headings: false
---

```{include} ../_generated/provenance/riemannian-gd-proximal-point.md
```

:::{note}
This entry formalizes results of the paper *Convergence and Trade-Offs in Riemannian Gradient
Descent and Riemannian Proximal Point* by David Martínez-Rubio, Christophe Roux and Sebastian
Pokutta [@martinezrubio2024convergence]. For Riemannian gradient descent: Theorem 1 (with the
step size $1/L$ the iterates stay in a ball of radius $\varphi R \zeta_R$ around the
minimizer), Proposition 2 (the rates that follow), Theorem 3 (the step size $1/(\zeta L)$ and
the radius $\sqrt{3/2}\, R$) and Theorem 4 (the subgradient method). For the proximal point
method: Proposition 6 (the exact method never moves away from a minimizer) and Theorem 7 (the
inexact method), both for minimization and for saddle point problems on a product of two
spaces, and Theorem 7 also for variational inequalities. For the implementation of the inexact
method: Proposition 5 (the composite method), Lemma 14 and the first half of Proposition 8.
For the Moreau envelope: Theorem 11 (smoothness), Lemma 10 (its gradient) in corrected form
for every curvature together with a corrected Proposition 31, and Proposition 18 for
nonpositive curvature. Also the reduction of Remark 13, Proposition 30 on the Karcher
mean and the spherical example of Remark 16. The $O$-notation of the paper is replaced by
explicit bounds. The entry builds on
[Riemannian optimization: the core](../riemannian-optimization-core/index.md). The manifolds of
the paper are replaced by geodesic spaces that satisfy the cosine inequalities; that the
manifolds of the paper satisfy them is a theorem of Riemannian geometry, which the core states
and does not prove. For hyperbolic spaces of every dimension and every negative curvature the
inequalities are proved in
[Spaces of constant curvature](../constant-curvature-spaces/index.md), and Theorem 1 with
Proposition 2 is stated below for these spaces without a geometric hypothesis. Numbers refer
to the arXiv version.
:::

:::{admonition} Errata
:class: warning

**Theorem 1, the statement for hyperbolic space.** The theorem states that on a hyperbolic space
the iterates stay in the ball of radius $\varphi R$ around $x^\ast$. The proof repeats the
argument of the general case for curvature $-1$, with a constant $\zeta \ge \zeta_{\varphi R}$
(the paper takes $\varphi \zeta_R$), and needs

$$
(\zeta - 1)\, \Delta_0 + \frac{L R^2}{2} \le \frac{\varphi^2 L R^2}{2} ,
\qquad \Delta_0 = f(x_0) - f(x^\ast) .
$$

For this it quotes Proposition 13 of @criscitiello2023curvature as
$\Delta_0 \le \varphi L R^2/(2 \zeta_R)$ and uses $(\zeta - 1)/\zeta_R \le \varphi$. Three points
fail. First, that proposition has the constant $8$ in place of $\varphi$, which is also how
Remark 13 of the paper quotes it. Second, with the constant $\varphi$ the two bounds give
$(\varphi^2 + 1) L R^2/2$ on the right; the step needs $\Delta_0 \le L R^2/(2 \zeta_R)$. Third,
the displayed inequality is false in general. On hyperbolic space of curvature $-1$ the
function $f = L \log\cosh d(\cdot, x^\ast)$ is g-convex and $L$-smooth, since its Hessian at
distance $d$ from $x^\ast$ has the eigenvalues $L/\cosh^2 d$ and $L$. For $d(x_0, x^\ast) = R$
it has $\Delta_0 = L \log\cosh R$, and the inequality fails for $R \ge 2.22$, even with the
smallest constant $\zeta = \zeta_{\varphi R}$. This example is a computation and is not
formalized. The proposition of Criscitiello and Boumal also assumes that
$f$ is smooth on the ball of radius $R$ around $x_0$, which the ball of radius $\varphi R$
around $x^\ast$ does not contain. So the radius $\varphi R$ is not established, and neither is
Proposition 2 for hyperbolic space. The statement is not refuted: for the function above
gradient descent moves towards $x^\ast$. Formalized here: if
$\zeta_R \Delta_0 \le C\, L R^2/2$ and $C c + 1 \le c^2$, the iterates stay in the ball of radius
$c R$ ([](#thm-riemannian-gd-proximal-point-initial-gap)). The constant $C = 1$ would give
$c = \varphi$. The constant $C = 8$ gives $c = 4 + \sqrt{17} \approx 8.12$ and the rate
$O(L R^2/\varepsilon)$ of Proposition 2, for functions that are smooth on this larger ball
([](#cor-riemannian-gd-proximal-point-hyperbolic)).

**Proof of Theorem 3.** The proof says that $C - 1 + \zeta$ is increasing in $\zeta$ with the
limit $3/2$, for $C = \zeta^2/(2\zeta - 1)$. This holds for $(C - 1 + \zeta)/\zeta$, which is
what the estimate uses.

**Theorem 4.** The statement omits the hypothesis that $f$ is g-convex in the ball, which the
sentence before the theorem has and the proof uses. In the proof the induction hypothesis is
written as $d(x_t, x^\ast) \le R$ and the constant as $\zeta_R$. The induction gives
$d(x_t, x^\ast) \le \sqrt2 R$, so the constant has to be $\zeta_{\sqrt2 R}$, as in the step size
of the statement.

**Proposition 5.** The proposition states that the composite method reaches accuracy
$\varepsilon$ in $O(\tfrac{L}{\mu} \log \tfrac{F(x_0) - F(x^\ast)}{\varepsilon})$ iterations. The
proof takes $\alpha = \mu/(2L)$ in a minimum over $\alpha \in [0, 1]$, which needs
$\mu \le 2L$, and obtains the factor $1 - \mu/(4L)$, which is negative for $\mu \gt 4L$. The
hypotheses allow $\mu \gt 2L$, because $\mu$ is the modulus of $F = f + g$ and not of $f$, and
the stated bound does not hold uniformly in $\mu/L$. On the real line let $f = 0$, which is
convex and $L$-smooth for every $L \gt 0$, and $g(x) = \tfrac{\mu}{2} x^2$. The update is
$x_{t+1} = \tfrac{L}{L + \mu} x_t$, so the gap contracts by exactly $(L/(L + \mu))^2$ per step.
For $\varepsilon = (F(x_0) - F(x^\ast))\, e^{-\mu/L}$ the quantity
$\tfrac{L}{\mu} \log \tfrac{F(x_0) - F(x^\ast)}{\varepsilon}$ is $1$, and the method needs
$\tfrac{\mu/L}{2 \ln(1 + \mu/L)}$ steps, which is unbounded as $\mu/L \to \infty$. This example is
a computation and is not formalized. Formalized here: the
factor $1 - \min\{\mu/(4L), 1/2\}$ for every $\mu \gt 0$
([](#prop-riemannian-gd-proximal-point-composite-rate)). In Proposition 8, where the paper
applies the method, $\mu \le L$. The authors have corrected the statement themselves: a later
paper says that Proposition 5 "contains a minor error" and restates it with this factor
[@roux2025implicit, Proposition 22].

**Proofs of Propositions 5 and 8.** Both proofs give the number of iterations as
$T \ge \tfrac{L}{4\mu} \log(\cdot)$. The contraction factor $1 - \mu/(4L)$ gives
$T \ge \tfrac{4L}{\mu} \log(\cdot)$. In the proof of Proposition 8 the modulus of strong
convexity of $\tfrac{L}{2} d(x_t, \cdot)^2$ is written $L/\delta_{2R}$; it is $L\, \delta_{2R}$.

**Proof of Proposition 6.** The last step drops the term
$-\tfrac12 \delta_{2R}\, d(z_{t+1}, z_t)^2$ as negative. It is negative only if
$\delta_{2R} \ge 0$, that is $2 R \sqrt{\kappa_{\max}} \le \pi/2$ if $\kappa_{\max} \gt 0$. This is
not among the hypotheses. On a sphere of curvature $\kappa_{\max}$ it is automatic, because a
uniquely geodesic subset of a sphere contains no closed hemisphere. In general it is not. A
rotationally symmetric plane whose curvature lies in $[-\kappa, \kappa]$, is $\kappa$ at the
centre and is $-\kappa$ outside the disc of radius $1/(4 \sqrt{\kappa})$ around the centre has no
conjugate points, by a comparison argument for the Riccati equation along its geodesics. So it
is uniquely geodesic, and it contains balls of every radius. This example is an argument on
paper, supported by a numerical integration of the Jacobi equation; it is not formalized, and
it does not refute the proposition. Theorem 7 uses Proposition 6 at its iterates, and its second
criterion can be met by a point $z_{t+1} \ne z_t$ only if $\delta_{5R} \ge 0$. Here
Proposition 6 assumes $\delta_{2R} \ge 0$ and Theorem 7 assumes $\delta_{5R} \ge 0$
([](#prop-riemannian-gd-proximal-point-rppa-monotone),
[](#thm-riemannian-gd-proximal-point-rippa-variational)).

**Theorem 7, saddle point problems.** The theorem states that for a saddle point problem the
output $(\bar x, \bar y)$ of the method is an $\varepsilon$-saddle point. The proof bounds
$f(\bar x, y^\ast) - f(x^\ast, \bar y)$, the gap against the saddle point $(x^\ast, y^\ast)$
alone. An $\varepsilon$-saddle point has to satisfy
$f(\bar x, y) - f(x, \bar y) \le \varepsilon$ for all comparators $(x, y)$: in a set
$\mathcal{X}$ in the preliminaries of the paper, in the whole space in its Definition 15. With
comparators in the whole space the claim is false. For $f(x, y) = \langle x, y \rangle$ on
$\mathbb{R}^n \times \mathbb{R}^n$ the exact method is $z_{t+1} = A z_t$ with the invertible
linear map $A (x, y) = (x - \eta y, y + \eta x)/(1 + \eta^2)$ of norm $(1 + \eta^2)^{-1/2}$. The
average of $z_1, \dots, z_N$ is the image of $z_0$ under
$\tfrac1N A (I - A^N)(I - A)^{-1}$, which is invertible, so the average $(\bar x, \bar y)$ is
not zero when $z_0 \ne 0$, and then
$\sup_y f(\bar x, y) - \inf_x f(x, \bar y) = \infty$. With comparators in a bounded set the
claim is not established by the proof. Formalized here: the bound for the gap against the saddle
point, which is what the proof gives ([](#thm-riemannian-gd-proximal-point-rippa-saddle)); and,
for $\kappa_{\max} \le 0$ and a set $X \times Y$ whose points have distance at most $\rho$ from
the saddle point, that the average is an $\varepsilon$-saddle point on $X \times Y$ with
$\varepsilon = ((R + \rho)^2 + (\sqrt2 R + \rho)^2)/(2 \eta N)$
([](#thm-riemannian-gd-proximal-point-rippa-saddle-approx)). The example is a computation and
is not formalized.

**Proof of Theorem 7.** In the case $\mu = 0$, the three displays that follow the bound
$d(z_{t+1}, z^\ast)^2 \le 2 R^2$ have the inner product
$\langle v_{t+1}, \operatorname{Log}_{z_{t+1}}(z^\ast) \rangle$ where its negative is meant:
g-convexity gives
$f(x_{t+1}) - f(x^\ast) \le -\langle v_{t+1}, \operatorname{Log}_{x_{t+1}}(x^\ast) \rangle$.

**Proof of Theorem 11.** In the line of the display that is marked 3, the inner product
$\langle \operatorname{Log}_x(\operatorname{prox}(x)), \operatorname{Log}_x(y) \rangle$ lacks
the factor $1/\eta$, which the cosine inequality gives and the next line uses.

**Remark 12.** The display has the factor $-\eta + L \eta^2$. It should be
$-\eta + L \eta^2/2$, which is negative exactly for $\eta \lt 2/L$, as the remark says.

**Lemma 14.** The constant $C_t$ of the lemma is defined with $\delta_{3R}$, and the proof shows
$\|r_{t+1}\|^2 \le \Delta_{t+1} \delta_{3R}\, d(x_t, x_{t+1})^2$, with the stated aim of the
bound with $\delta_{5R/2}$. The criterion of Algorithm 1, which the lemma claims, has
$\delta_{5R}$, and $\delta_{5R} \lt \delta_{3R}$ if $\kappa_{\max} \gt 0$. With $\delta_{5R}$ in
the definition of $C_t$ the proof gives the criterion. Here the lemma has an arbitrary constant
in this place ([](#lem-riemannian-gd-proximal-point-prox-criterion)).

**Proposition 30.** The proof assumes that the minimizer $x^\ast$ of the Karcher function lies
outside $\mathcal{X}$, shows $F(\bar x^\ast) \le F(x^\ast)$ for its projection $\bar x^\ast$, and
calls this a contradiction. It is one only if the minimizer is unique, which the section on
the experiments takes from the strong convexity of $F$. The checked proof compares with the
midpoint of $x^\ast$ and $\bar x^\ast$ ([](#prop-riemannian-gd-proximal-point-karcher)).

**Remark 16.** The point at distance more than $r$ from the segment is the midpoint of the
geodesic from $\hat x$ to $\hat y$; the remark writes $z = \operatorname{Exp}_x(\tfrac12
\operatorname{Exp}_x^{-1}(y))$, the midpoint of the segment itself, whose distance to the
segment is $0$ ([](#prop-riemannian-gd-proximal-point-sphere-arc)).

**Lemma 10.** The lemma is stated for every uniquely geodesic manifold. Its proof takes the
uniqueness of the proximal point from the strong convexity of $y \mapsto d(\hat x, y)^2/(2\eta)$.
In positive curvature this function is strongly convex only near $\hat x$, and the lemma fails.
In a cap of the unit sphere of radius less than $\pi/2$, a point on the far side of a short arc
has both endpoints of the arc as proximal points for $f = 0$. There the Moreau envelope, half
the squared distance to the arc, has no gradient
([](#prop-riemannian-gd-proximal-point-moreau-gradient-fails)). With a unique proximal point
and a continuous logarithm the formula holds in every curvature
([](#lem-riemannian-gd-proximal-point-moreau-gradient-curved)).

**Proposition 31.** The generalized Danskin theorem that the paper adapts
(Bertsekas, Proposition 4.5.1) assumes that the functions $f(\cdot, y)$ are convex. The
proposition drops this hypothesis, with the remark that the theorem does not need it, and is
then false in both parts. For $f(x, y) = -y + 2 \min(|x|, y)$ on $\mathbb{R} \times [0, 1]$,
which is continuous, $y = 0$ is the unique maximizer at $x = 0$ and $f(\cdot, 0) = 0$. But
$\max_y f(t, y) = t$ for $t \in [0, 1]$. So the directional derivative in the direction $1$ is
$1$, not the printed $0$, and the maximum is not differentiable at $0$
([](#prop-riemannian-gd-proximal-point-danskin-printed)). The version proved here assumes
first-order expansions that are uniform in $y$, with derivatives continuous at the maximizer
([](#prop-riemannian-gd-proximal-point-danskin)). This holds for the proximal problem.
:::

The rate of a first-order method is stated in terms of constants of the function: its
smoothness $L$, its strong convexity $\mu$, a bound on its gradients. On a Riemannian manifold
with negative curvature these constants depend on the set on which they are measured, and for a
strongly convex function the ratio $L/\mu$ grows with the size of the set. A rate is therefore
complete only together with a set that contains the iterates. Earlier analyses of Riemannian
gradient descent assumed such a set, or assumed a bound on the distances from the iterates to
the minimizer. The paper proves that the iterates of gradient descent stay in a ball around the
minimizer whose radius is determined by the initial distance $R$ and the curvature, so that
convexity and smoothness are needed on this ball only.

Throughout, $M$ is a geodesic space in the sense of the core, with the logarithm $\log_x y$ and
the distance $d$, and it satisfies the upper cosine inequality for a lower curvature bound
$\kappa$:

$$
2 \langle \log_x y, \log_x p \rangle \le \zeta_{d(x, p)}\, d(x, y)^2 + d(x, p)^2 - d(y, p)^2 ,
\qquad \zeta_r = r \sqrt{|\kappa|}\, \coth\bigl(r \sqrt{|\kappa|}\bigr)
$$

for $\kappa \lt 0$, and $\zeta_r = 1$ for $\kappa \ge 0$. A function $f$ comes with a field $g$
of tangent vectors, its gradient, and is *g-convex* or *$L$-smooth* on a set if the first-order
inequalities

$$
f(x) + \langle g(x), \log_x y \rangle \le f(y) , \qquad
f(y) \le f(x) + \langle g(x), \log_x y \rangle + \frac{L}{2}\, d(x, y)^2
$$

hold for the points of the set. The point $x^\ast$ is a minimizer, $R$ bounds the distance
$d(x_0, x^\ast)$ of the starting point, and $\varphi = (1 + \sqrt5)/2$ is the golden ratio.

## Gradient descent

```{prf:definition} Riemannian gradient descent
:label: def-riemannian-gd-proximal-point-run
:nonumber:

Let $g$ assign to every point $x$ a vector $g(x) \in T_x M$, and let $\eta$ be a real number. A
sequence $x_0, x_1, \dots$ of points is a *run of gradient descent* with step size $\eta$ for
$g$ if $\log_{x_t} x_{t+1} = -\eta\, g(x_t)$ for all $t$.
```

```{prf:proposition} Runs exist
:label: prop-riemannian-gd-proximal-point-run-exists
:nonumber:

In a space with an exponential map there is, for every field $g$, every $\eta$ and every point
$x_0$, a run of gradient descent with step size $\eta$ for $g$ that starts at $x_0$.
```

With an exponential map the update is $x_{t+1} = \exp_{x_t}(-\eta\, g(x_t))$, as in the paper.
The results below are about runs and need no exponential map, so they also hold on spaces that
are not complete, such as a ball of a manifold. For a field of subgradients the same definition
is the subgradient method.

## One step

```{prf:lemma} The inequality of one step
:label: lem-riemannian-gd-proximal-point-step
:nonumber:

Let $f$ be g-convex and $L$-smooth on the closed ball $B$ of radius $\rho$ around $x^\ast$,
with the gradient $g$. Let $y, y' \in B$ with $\log_y y' = -\sigma\, g(y)$ for some
$\sigma \ge 0$, and let $\lambda \ge 0$ with $\zeta_\rho \le \lambda (2 - L \sigma)$. Then

$$
\sigma \bigl( \lambda\, (f(y') - f(x^\ast)) - (\lambda - 1)(f(y) - f(x^\ast)) \bigr)
  \le \tfrac12 \bigl( d(y, x^\ast)^2 - d(y', x^\ast)^2 \bigr) .
$$
```

Three inequalities are added. Convexity at $y$ gives
$f(y) - f(x^\ast) \le \langle -g(y), \log_y x^\ast \rangle$. The upper cosine inequality for the
points $y$, $y'$, $x^\ast$, with $\log_y y' = -\sigma g(y)$ and $d(y, x^\ast) \le \rho$, turns
this into

$$
2 \sigma\, (f(y) - f(x^\ast)) \le \zeta_\rho\, \sigma^2 \|g(y)\|^2 + d(y, x^\ast)^2
  - d(y', x^\ast)^2 .
$$

Smoothness gives the descent
$f(y') \le f(y) - \sigma (1 - L \sigma/2) \|g(y)\|^2$. Adding $2 \sigma \lambda$ times the
descent to the display leaves the term
$(\zeta_\rho - \lambda (2 - L \sigma))\, \sigma^2 \|g(y)\|^2 \le 0$. The paper makes this
combination with $\lambda = \zeta$ for the step size $1/L$ and with
$\lambda = \zeta^2/(2\zeta - 1)$ for the step size $1/(\zeta L)$.

## Gradient descent stays in a ball

```{prf:theorem} Gradient descent stays in a ball
:label: thm-riemannian-gd-proximal-point-bounded
:nonumber:

Let $f$ be g-convex and $L$-smooth, $L \ge 0$, on the closed ball $B$ of radius $\rho$ around
$x^\ast$, with the gradient $g$, and let $f(x^\ast) \le f(y)$ for all $y \in B$. Let
$\eta \ge 0$ and $\lambda \ge 1$ with $\zeta_\rho \le \lambda (2 - L \eta)$. Let
$x_0, x_1, \dots$ be a run of gradient descent with step size $\eta$ that starts in $B$ with

$$
2 \eta (\lambda - 1)\, (f(x_0) - f(x^\ast)) + d(x_0, x^\ast)^2 \lt \rho^2 .
$$

Then for all $t$ the point $x_t$ lies in $B$, $f(x_{t+1}) \le f(x_t)$, and

$$
\begin{aligned}
& \eta\, (t + \lambda - 1)\, (f(x_t) - f(x^\ast)) + \tfrac12 d(x_t, x^\ast)^2 \\
& \qquad \le \eta (\lambda - 1)\, (f(x_0) - f(x^\ast)) + \tfrac12 d(x_0, x^\ast)^2 .
\end{aligned}
$$
```

Write $\Delta_t = f(x_t) - f(x^\ast)$ and $d_t = d(x_t, x^\ast)$. As long as the points lie in
$B$, the step inequality with $\sigma = \eta$ says that the potential

$$
\Phi_t = \eta \bigl( (\lambda - 1) \Delta_t + \Delta_1 + \dots + \Delta_t \bigr) + \tfrac12 d_t^2
$$

does not increase. Suppose that $x_0, \dots, x_t$ lie in $B$ and $x_{t+1}$ does not. The distance
to $x^\ast$ is continuous along the geodesic from $x_t$ to $x_{t+1}$, so some point $y$ of this
geodesic has distance exactly $\rho$ from $x^\ast$
([core](../riemannian-optimization-core/index.md)). This point is a gradient step from $x_t$
with a step size $s \eta$, $0 \le s \le 1$, and the step inequality applies to it. Since the gap
at $y$ is nonnegative, it gives
$\tfrac12 \rho^2 \le \tfrac12 d_t^2 + s \eta (\lambda - 1) \Delta_t \le \Phi_t \le \Phi_0$, which
contradicts the condition on the starting point. So the run stays in $B$. The function values
decrease because $L \eta \lt 2$, hence $t \Delta_t \le \Delta_1 + \dots + \Delta_t$, and
$\Phi_t \le \Phi_0$ is the last claim. The argument needs neither compactness nor geodesic
convexity of the ball.

```{prf:theorem} The linear rate
:label: thm-riemannian-gd-proximal-point-linear
:nonumber:

In the same situation, let $f$ also be $\mu$-strongly g-convex on $B$ with the gradient $g$,
$\mu \gt 0$. Then for all $t$

$$
f(x_t) - f(x^\ast) \le \bigl( 1 - \mu \eta\, (2 - L \eta) \bigr)^t\, (f(x_0) - f(x^\ast)) .
$$
```

The points stay in $B$ by the theorem. There the gradient dominates the gap,
$f(x) - f(x^\ast) \le \|g(x)\|^2/(2\mu)$ ([core](../riemannian-optimization-core/index.md)), and
the descent $f(x_{t+1}) \le f(x_t) - \eta (1 - L \eta/2) \|g(x_t)\|^2$ contracts the gap by the
factor $1 - \mu \eta (2 - L \eta)$.

```{prf:proposition} Monotone distances
:label: prop-riemannian-gd-proximal-point-fejer
:nonumber:

In the situation of the theorem, let $\zeta_\rho \le 2 - L \eta$ and $d(x_0, x^\ast) \lt \rho$.
Then for all $t$

$$
d(x_{t+1}, x^\ast) \le d(x_t, x^\ast) \qquad \text{and} \qquad
2 \eta\, t\, (f(x_t) - f(x^\ast)) + d(x_t, x^\ast)^2 \le d(x_0, x^\ast)^2 .
$$
```

This is the case $\lambda = 1$. For $\kappa \ge 0$ the constant $\zeta$ is $1$ and the
condition is $L \eta \le 1$: the distance to a minimizer never increases, as in Euclidean space.
For $\kappa \lt 0$ the condition can hold only on balls with $\zeta_\rho \le 2$. The paper
reports that in its experiments the distances to the minimizer decreased monotonically; the
proposition proves this in the stated range only.

## The step size $1/L$

For the step size $1/L$ the condition of the theorem is $\zeta_\rho \le \lambda$, and the
natural choice $\lambda = \zeta_\rho$ makes the condition on the starting point a condition on
the radius: by smoothness $f(x_0) - f(x^\ast) \le L R^2/2$, so it suffices that
$\zeta_\rho R^2 \lt \rho^2$. The constant $\zeta_\rho$ grows at most linearly with $\rho$, and
the inequality holds at the radius $\varphi R \zeta_R$.

```{prf:lemma} The constant at the radius $\varphi R \zeta_R$
:label: lem-riemannian-gd-proximal-point-zeta-golden
:nonumber:

For $R \ge 0$, $\zeta_{\varphi R \zeta_R} \le 1 + \varphi\, \zeta_R^2 \le \varphi^2 \zeta_R^2$.
```

```{prf:theorem} The iterates of gradient descent
:label: thm-riemannian-gd-proximal-point-iterates
:enumerator: 1

Let $f$ be g-convex and $L$-smooth, $L \gt 0$, on the closed ball of radius
$\varphi R \zeta_R$ around a point $x^\ast$ with $g(x^\ast) = 0$. Let $x_0, x_1, \dots$ be a run
of gradient descent with step size $1/L$ and $d(x_0, x^\ast) \le R$. Then
$d(x_t, x^\ast) \le \varphi R \zeta_R$ for all $t$.
```

The lemma uses $r \sqrt{|\kappa|} \le \zeta_r \le 1 + r \sqrt{|\kappa|}$, $\zeta_R \ge 1$ and
$\varphi^2 = \varphi + 1$. For $R \gt 0$ its first inequality is strict, so
$\zeta_\rho R^2 \lt \rho^2$ for $\rho = \varphi R \zeta_R$, and the theorem above applies with
$\eta = 1/L$ and $\lambda = \zeta_\rho$. For $R = 0$ the run stays at $x^\ast$.

```{prf:proposition} The rate for the step size $1/L$
:label: prop-riemannian-gd-proximal-point-rate
:nonumber:

In the situation of Theorem 1, with $\rho = \varphi R \zeta_R$, for all $t$

$$
t\, (f(x_t) - f(x^\ast)) \le \frac{\zeta_\rho\, L R^2}{2} .
$$
```

```{prf:proposition} The number of steps, convex case
:label: prop-riemannian-gd-proximal-point-complexity
:enumerator: 2

In the situation of Theorem 1, let $\varepsilon \gt 0$. Then
$f(x_t) - f(x^\ast) \le \varepsilon$ for all

$$
t \ge \frac{\varphi^2 \zeta_R^2\, L R^2}{2 \varepsilon} .
$$
```

```{prf:proposition} The rate for the step size $1/L$, strongly convex case
:label: prop-riemannian-gd-proximal-point-strongly-convex
:nonumber:

In the situation of Theorem 1, let $f$ also be $\mu$-strongly g-convex on the ball, with
$\mu \gt 0$. Then $f(x_t) - f(x^\ast) \le (1 - \mu/L)^t\, (f(x_0) - f(x^\ast))$ for all $t$.
```

```{prf:proposition} The number of steps, strongly convex case
:label: prop-riemannian-gd-proximal-point-strongly-convex-complexity
:enumerator: 2

In the same situation, let $\varepsilon \gt 0$. Then $f(x_t) - f(x^\ast) \le \varepsilon$ for
all

$$
t \ge \frac{L}{\mu}\, \ln \frac{L R^2}{2 \varepsilon} .
$$
```

The rate is the potential inequality of the general theorem, multiplied by $L$, with
$f(x_0) - f(x^\ast) \le L R^2/2$. With $\zeta_\rho \le \varphi^2 \zeta_R^2$ it gives the number
of steps $O(\zeta_R^2 L R^2/\varepsilon)$ of the paper. The strongly convex case is the linear
rate with $\eta = 1/L$, and $(1 - q)^t \le e^{-q t}$ gives the number of steps. The paper
obtains Proposition 2 from the iterate bound and rates proved in other papers
[@zhang2016first; @martinezrubio2023accelerated].

### A bound on the initial gap

The radius $\varphi R \zeta_R$ comes from the bound $f(x_0) - f(x^\ast) \le L R^2/2$. A better
bound on the initial gap gives a smaller ball.

```{prf:theorem} Gradient descent with a bound on the initial gap
:label: thm-riemannian-gd-proximal-point-initial-gap
:nonumber:

Let $c \gt 1$ and $C$ be numbers with $C c + 1 \le c^2$. Let $f$ be g-convex and $L$-smooth,
$L \gt 0$, on the closed ball of radius $c R$ around a point $x^\ast$ with $g(x^\ast) = 0$. Let
$x_0, x_1, \dots$ be a run of gradient descent with step size $1/L$, with
$d(x_0, x^\ast) \le R$ and

$$
\zeta_R\, (f(x_0) - f(x^\ast)) \le C\, \frac{L R^2}{2} .
$$

Then for all $t$

$$
d(x_t, x^\ast) \le c R \qquad \text{and} \qquad
t\, (f(x_t) - f(x^\ast)) \le \frac{c^2 L R^2}{2} .
$$
```

```{prf:proposition} The strongly convex case with a bound on the initial gap
:label: prop-riemannian-gd-proximal-point-initial-gap-strongly-convex
:nonumber:

In the same situation, let $f$ also be $\mu$-strongly g-convex on the ball of radius $c R$,
with $\mu \gt 0$. Then $f(x_t) - f(x^\ast) \le (1 - \mu/L)^t\, (f(x_0) - f(x^\ast))$ for all $t$.
```

```{prf:corollary} The radius with the bound of Criscitiello and Boumal
:label: cor-riemannian-gd-proximal-point-hyperbolic
:nonumber:

Let $f$ be g-convex and $L$-smooth, $L \gt 0$, on the closed ball of radius
$(4 + \sqrt{17}) R$ around a point $x^\ast$ with $g(x^\ast) = 0$. Let $x_0, x_1, \dots$ be a
run of gradient descent with step size $1/L$, with $d(x_0, x^\ast) \le R$ and
$\zeta_R\, (f(x_0) - f(x^\ast)) \le 4 L R^2$. Then for all $t$

$$
d(x_t, x^\ast) \le (4 + \sqrt{17})\, R \qquad \text{and} \qquad
t\, (f(x_t) - f(x^\ast)) \le \frac{(4 + \sqrt{17})^2 L R^2}{2} .
$$
```

The constant satisfies $\zeta_{c R} \le c\, \zeta_R$ for $c \ge 1$
([core](../riemannian-optimization-core/index.md)). So
$(\zeta_{c R} - 1)(f(x_0) - f(x^\ast)) \lt c\, \zeta_R (f(x_0) - f(x^\ast)) \le C c\, L R^2/2$
when the gap is positive, the condition on the starting point of the general theorem holds with
$\rho = c R$ and $\lambda = \zeta_{c R}$ because $C c + 1 \le c^2$, and the same numbers bound
the potential.

The hypothesis on the gap says that it is smaller than the bound of smoothness by the factor
$C/\zeta_R$. In Euclidean space $\zeta = 1$ and nothing is gained. In hyperbolic space of
curvature $-1$ such a bound holds with $C = 8$, by Proposition 13 of
@criscitiello2023curvature, for functions that are g-convex on the whole space and $L$-smooth
on the ball of radius $R$ around $x_0$. The corollary takes this bound as its hypothesis;
$4 + \sqrt{17}$ is the positive solution of $c^2 = 8 c + 1$, and the ball of the corollary
contains the ball around $x_0$. The paper states the radius $\varphi R$ for hyperbolic space,
which is the case $C = 1$, $c = \varphi$ of the theorem; see the errata. For the function
$L \log\cosh d(\cdot, x^\ast)$ on hyperbolic space of curvature $-1$ the quotient
$\zeta_R \Delta_0/(L R^2/2) = 2 \log\cosh R/(R \tanh R)$ is larger than $1$ for every $R \gt 0$
and tends to $2$, so no constant $C \lt 2$ works for all $R$, and this argument cannot give a
radius below $(1 + \sqrt2) R$ for all $R$. The hypothesis on the gap is not derived here: the
proposition of Criscitiello and Boumal is not formalized.

### In hyperbolic space

The results of this entry assume the cosine inequalities. For hyperbolic space they are
theorems: the entry
[Spaces of constant curvature](../constant-curvature-spaces/index.md) constructs hyperbolic
space over an arbitrary real inner product space $V$, in the hyperboloid model, and proves the
three comparison inequalities of the core for it. With the distances multiplied by $s \gt 0$
the space has the curvature $\kappa = -1/s^2$. So every result of this entry holds there
without a hypothesis on the geometry. One of them is stated in this form.

```{prf:corollary} Theorem 1 and Proposition 2 in hyperbolic space
:label: cor-riemannian-gd-proximal-point-hyperbolic-space
:nonumber:

Let $H$ be the hyperbolic space of curvature $\kappa = -1/s^2$ over a real inner product space
$V$, with $\zeta$ for $\kappa$. Let $f \colon H \to \mathbb{R}$ be g-convex and $L$-smooth,
$L \gt 0$, on the closed ball of radius $\rho = \varphi R \zeta_R$ around a point $x^\ast$ with
$g(x^\ast) = 0$, and let $x_0$ be a point with $d(x_0, x^\ast) \le R$. Then there is a run
$x_0, x_1, \dots$ of gradient descent with step size $1/L$ that starts at $x_0$, and for all $t$

$$
d(x_t, x^\ast) \le \varphi R \zeta_R \qquad \text{and} \qquad
t\, (f(x_t) - f(x^\ast)) \le \frac{\zeta_\rho\, L R^2}{2} .
$$
```

The upper cosine inequality for $\kappa$ is a theorem for $H$, and the run exists because $H$
has an exponential map: $x_{t+1} = \exp_{x_t}(-\tfrac1L g(x_t))$. The tangent space at every
point of $H$ is $V$, so the gradient is a map $g \colon H \to V$. The radius is the radius
$\varphi R \zeta_R$ of the general theorem. The smaller radius $\varphi R$ that the paper states
for hyperbolic space is not established; see the errata.

## The step size $1/(\zeta L)$

A smaller step size keeps the iterates in a smaller ball, at the price of a rate that is
worse by the factor $\zeta$; whether this is a loss depends on the function, since the two
smoothness constants are measured on different balls.

```{prf:theorem} Gradient descent with the step size $1/(\zeta L)$
:label: thm-riemannian-gd-proximal-point-zeta
:enumerator: 3

Let $\zeta = \zeta_{\sqrt{3/2}\, R}$. Let $f$ be g-convex and $L$-smooth, $L \gt 0$, on the
closed ball of radius $\sqrt{3/2}\, R$ around a point $x^\ast$ with $g(x^\ast) = 0$. Let
$x_0, x_1, \dots$ be a run of gradient descent with step size $1/(\zeta L)$ and
$d(x_0, x^\ast) \le R$. Then for all $t$

$$
d(x_t, x^\ast) \le \sqrt{3/2}\, R \qquad \text{and} \qquad
t\, (f(x_t) - f(x^\ast)) \le \frac{3\, \zeta L R^2}{4} .
$$
```

```{prf:theorem} The step size $1/(\zeta L)$, strongly convex case
:label: thm-riemannian-gd-proximal-point-zeta-strongly-convex
:enumerator: 3

In the same situation, let $f$ also be $\mu$-strongly g-convex on the ball, with $\mu \gt 0$.
Then for all $t$

$$
f(x_t) - f(x^\ast) \le \Bigl( 1 - \frac{\mu}{\zeta L} \Bigr)^t (f(x_0) - f(x^\ast)) .
$$
```

```{prf:theorem} The numbers of steps for the step size $1/(\zeta L)$
:label: thm-riemannian-gd-proximal-point-zeta-steps
:enumerator: 3

In the situation of Theorem 3, let $\varepsilon \gt 0$. Then
$f(x_t) - f(x^\ast) \le \varepsilon$ for all $t \ge 3 \zeta L R^2/(4 \varepsilon)$. If $f$ is
also $\mu$-strongly g-convex on the ball, with $\mu \gt 0$, the same holds for all

$$
t \ge \frac{\zeta L}{\mu}\, \ln \frac{L R^2}{2 \varepsilon} .
$$
```

The general theorem applies with $\eta = 1/(\zeta L)$ and
$\lambda = \zeta^2/(2 \zeta - 1)$, for which $\lambda (2 - 1/\zeta) = \zeta$ and
$\lambda \ge 1$. With $f(x_0) - f(x^\ast) \le L R^2/2$ the condition on the starting point is
$((\lambda - 1)/\zeta + 1) R^2 \lt \tfrac32 R^2$, and it holds because
$(\lambda - 1)/\zeta = (\zeta - 1)^2/(\zeta (2 \zeta - 1)) \lt \tfrac12$. The potential
inequality, multiplied by $\zeta L$, gives
$t\, (f(x_t) - f(x^\ast)) \le (\lambda - 1 + \zeta)\, L R^2/2 \le \tfrac32 \zeta\, L R^2/2$. In the
strongly convex case the factor of the linear rate is
$1 - \tfrac{\mu}{\zeta L} (2 - \tfrac1\zeta) \le 1 - \tfrac{\mu}{\zeta L}$.

## The subgradient method

For a function that is not smooth, $g$ is a field of subgradients, and the method needs the
number $N$ of steps in advance.

```{prf:theorem} The subgradient method
:label: thm-riemannian-gd-proximal-point-subgradient
:nonumber:

Let $B$ be the closed ball of radius $\sqrt2 R$ around $x^\ast$ and $\zeta = \zeta_{\sqrt2 R}$.
Let $B$ be geodesically convex, let $f$ be g-convex on $B$ with the field $g$, let
$\|g(y)\| \le G$ and $f(x^\ast) \le f(y)$ for all $y \in B$. Let $\eta \ge 0$ and $N \ge 1$ with
$\zeta N (\eta G)^2 \le R^2$. Let $x_0, x_1, \dots$ be points with
$\log_{x_t} x_{t+1} = -\eta\, g(x_t)$ for all $t \lt N$ and $d(x_0, x^\ast) \le R$. Then
$d(x_t, x^\ast) \le \sqrt2 R$ for all $t \le N$, and the uniform geodesic average $\bar x$ of
$x_0, \dots, x_{N-1}$ satisfies

$$
2 \eta N\, (f(\bar x) - f(x^\ast)) \le R^2 + \zeta N (\eta G)^2 .
$$
```

```{prf:theorem} The rate of the subgradient method
:label: thm-riemannian-gd-proximal-point-subgradient-rate
:enumerator: 4

In the same situation with $G, R \gt 0$ and the step size $\eta = R/(G \sqrt{\zeta N})$, the
points $x_0, \dots, x_N$ lie in $B$, and

$$
f(\bar x) - f(x^\ast) \le \frac{\sqrt{\zeta}\, G R}{\sqrt N} .
$$
```

```{prf:theorem} The number of steps of the subgradient method
:label: thm-riemannian-gd-proximal-point-subgradient-steps
:enumerator: 4

In the situation of Theorem 4, let $\varepsilon \gt 0$. If
$N \ge \zeta\, G^2 R^2/\varepsilon^2$, then $f(\bar x) - f(x^\ast) \le \varepsilon$.
```

As in the step inequality, convexity and the upper cosine inequality give, for a point $x_i$
in $B$,

$$
2 \eta\, (f(x_i) - f(x^\ast)) \le \zeta\, (\eta G)^2 + d(x_i, x^\ast)^2 - d(x_{i+1}, x^\ast)^2 .
$$

The sum over $i \lt t$ is
$2 \eta \sum_{i \lt t} (f(x_i) - f(x^\ast)) + d(x_t, x^\ast)^2 \le R^2 + \zeta\, t\, (\eta G)^2$,
which is at most $2 R^2$ for $t \le N$. Since the gaps are nonnegative, $x_t$ lies in $B$, and
the induction continues. For $t = N$ the inequality bounds the average of the gaps, and
Jensen's inequality for geodesic averages
([core](../riemannian-optimization-core/index.md)) bounds the gap of the average. The
geodesic average is $\bar x_0 = x_0$ and
$\bar x_{t+1} = \gamma_{\bar x_t x_{t+1}}(1/(t + 2))$, the point of the geodesic from
$\bar x_t$ to $x_{t+1}$ at the parameter $1/(t+2)$.

## The proximal point method

The proximal point method replaces the gradient step by the solution of a regularized problem:
$z_{t+1}$ is a proximal point of $z_t$, a minimizer of $y \mapsto f(y) + \tfrac{1}{2\eta}
d(y, z_t)^2$. The function need not be smooth, and $\eta \gt 0$ is arbitrary. For an upper
curvature bound $\kappa_{\max} \le 0$ the proximal map does not increase distances
([core](../riemannian-optimization-core/index.md)), so the distance from the iterates to every
minimizer does not increase. In positive curvature the proximal map can increase distances;
the paper recalls an example on the sphere in its Remark 16. It shows that the distance to a
minimizer still does not increase.

In this section and the next, $M$ satisfies the upper cosine inequality for $\kappa_{\min}$ and
the lower cosine inequality for $\kappa_{\max}$,

$$
\delta_D\, d(x, y)^2 + d(x, p)^2 - d(y, p)^2 \le 2 \langle \log_x y, \log_x p \rangle ,
\qquad \delta_r = r \sqrt{\kappa_{\max}}\, \cot\bigl(r \sqrt{\kappa_{\max}}\bigr)
$$

for $\kappa_{\max} \gt 0$, and $\delta_r = 1$ for $\kappa_{\max} \le 0$; here $D$ bounds the
distance from $p$ along the geodesic from $x$ to $y$, and $D \sqrt{\kappa_{\max}} \lt \pi$ if
$\kappa_{\max} \gt 0$. Proximal points are taken over a geodesically convex set $X$, which may
be the whole space; a point $p \in X$ is a proximal point of $z$ if it minimizes
$f + \tfrac{1}{2\eta} d(\cdot, z)^2$ over $X$.

```{prf:proposition} The exact proximal point method
:label: prop-riemannian-gd-proximal-point-rppa-monotone
:enumerator: 6

Let $f$ be geodesically convex on the geodesically convex set $X$, and let $z^\ast \in X$
minimize $f$ over $X$. Let $z_{t+1}$ be a proximal point of $z_t$ for all $t$, and let
$d(z_0, z^\ast) \le R$, where $\delta_{2R} \ge 0$, and $2 R \sqrt{\kappa_{\max}} \lt \pi$ if
$\kappa_{\max} \gt 0$. Then for all $t$

$$
d(z_{t+1}, z^\ast) \le d(z_t, z^\ast) \le R .
$$
```

```{prf:proposition} The rate of the exact proximal point method
:label: prop-riemannian-gd-proximal-point-rppa-rate
:nonumber:

In the same situation, let $z_0 \in X$ and let $f$ be strongly geodesically convex on $X$ with
modulus $\mu \ge 0$. Then for all $t$

$$
2 \eta\, (f(z_{t+1}) - f(z^\ast)) + (1 + \eta \mu)\, d(z_{t+1}, z^\ast)^2 \le d(z_t, z^\ast)^2
$$

and

$$
2 \eta\, t\, (f(z_t) - f(z^\ast)) + d(z_t, z^\ast)^2 \le d(z_0, z^\ast)^2 .
$$
```

Let $p$ be a proximal point of $z$. By the optimality condition of the proximal problem
([core](../riemannian-optimization-core/index.md)), which uses the upper cosine inequality,
the vector $\tfrac1\eta \log_p z$ is a subgradient of $f$ at $p$ with modulus $\mu$, so

$$
f(p) - f(z^\ast) + \frac{\mu}{2}\, d(p, z^\ast)^2
  \le \frac1\eta \langle -\log_p z, \log_p z^\ast \rangle .
$$

A proximal point is not farther from $z$ than a minimizer, $d(p, z) \le d(z^\ast, z)$, so the
geodesic from $p$ to $z$ stays within distance $2\, d(z, z^\ast)$ of $z^\ast$, and the lower
cosine inequality at $p$ gives

$$
2 \langle -\log_p z, \log_p z^\ast \rangle
  \le d(z, z^\ast)^2 - d(p, z^\ast)^2 - \delta_{2R}\, d(p, z)^2 .
$$

The last term is dropped, which needs $\delta_{2R} \ge 0$. This gives the first inequality of
the second proposition, and Proposition 6 is its consequence for $\mu = 0$. The function values
decrease along the method, so the sum of the first inequalities bounds the last gap.

## The inexact proximal point method

In practice the proximal problem is solved up to an error. Algorithm 1 of the paper accepts a
point $z_{t+1}$ with a subgradient $v_{t+1}$ of $f$ at $z_{t+1}$ if

$$
\begin{aligned}
d(z_{t+1}, z_{t+1}^\ast)^2 & \le \tfrac14\, d(z_t, z_{t+1}^\ast)^2 , \\
\|\eta\, v_{t+1} - \log_{z_{t+1}} z_t\|^2 & \le \Delta_{t+1}\, \delta_{5R}\, d(z_{t+1}, z_t)^2 ,
\end{aligned}
$$

where $z_{t+1}^\ast$ is the exact proximal point of $z_t$, and $\Delta_{t+1} = (t + 2)^{-2}$ or,
for a $\mu$-strongly convex problem, $\Delta_{t+1} = \eta \mu/2$. For the exact proximal point
the vector $\eta\, v_{t+1} - \log_{z_{t+1}} z_t$ is zero. The first criterion keeps the new
point in a ball in which the constant $\delta$ is under control; the second is the one that
drives the convergence.

```{prf:lemma} An inexact proximal step
:label: lem-riemannian-gd-proximal-point-prox-step-inexact
:nonumber:

Let $z$, $z'$, $z^\ast$ be points and $w \in T_{z'} M$. Let $D$ bound the distance from
$z^\ast$ along the geodesic from $z'$ to $z$, with $D \sqrt{\kappa_{\max}} \lt \pi$ if
$\kappa_{\max} \gt 0$. Let $0 \le \beta \le \delta_D$, $\Delta \ge 0$ and
$\|\eta\, w - \log_{z'} z\|^2 \le \Delta \beta\, d(z', z)^2$. Then

$$
2 \eta\, \langle -w, \log_{z'} z^\ast \rangle \le d(z, z^\ast)^2 - (1 - \Delta)\, d(z', z^\ast)^2 .
$$
```

With $r = \eta w - \log_{z'} z$, the left side is
$-2 \langle \log_{z'} z, \log_{z'} z^\ast \rangle - 2 \langle r, \log_{z'} z^\ast \rangle$. The
lower cosine inequality bounds the first term by
$d(z, z^\ast)^2 - d(z', z^\ast)^2 - \delta_D\, d(z', z)^2$, and Young's inequality bounds the
second by $\beta\, d(z', z)^2 + \Delta\, d(z', z^\ast)^2$.

The lemma does not mention a function. The function enters through a lower bound for
$\langle -w, \log_{z'} z^\ast \rangle$, and this is the form in which the paper treats
minimization and saddle point problems together.

```{prf:theorem} The inexact method for a variational inequality
:label: thm-riemannian-gd-proximal-point-rippa-variational
:enumerator: 7

Let $z^\ast$ be a point with $d(z_0, z^\ast) \le R$, where $\delta_{5R} \ge 0$, and
$5 R \sqrt{\kappa_{\max}} \lt \pi$ if $\kappa_{\max} \gt 0$. Let $\eta \ge 0$, and for all $t$
let $p_t$ be a point with

$$
d(p_t, z_t) \le d(z^\ast, z_t) \qquad \text{and} \qquad
\langle \log_{p_t} z_t, \log_{p_t} z^\ast \rangle \le 0 ,
$$

let $w_t \in T_{z_{t+1}} M$ with

$$
d(z_{t+1}, p_t) \le \tfrac12\, d(z_t, p_t) \qquad \text{and} \qquad
\|\eta\, w_t - \log_{z_{t+1}} z_t\|^2 \le \frac{\delta_{5R}}{(t + 2)^2}\, d(z_{t+1}, z_t)^2 ,
$$

and let $g_t$ be a number with
$0 \le g_t \le \langle -w_t, \log_{z_{t+1}} z^\ast \rangle$ whenever
$d(z_{t+1}, z^\ast) \le 5 R$. Then for all $t$

$$
d(z_t, z^\ast)^2 \le 2 R^2 \qquad \text{and} \qquad
2 \eta\, (g_0 + \dots + g_{t-1}) + d(z_t, z^\ast)^2 \le 3 R^2 .
$$
```

```{prf:theorem} The inexact method for a variational inequality, strongly monotone case
:label: thm-riemannian-gd-proximal-point-rippa-variational-strongly
:enumerator: 7

In the same situation, let $\mu \ge 0$, let the second criterion hold with $\eta \mu/2$ in
place of $(t + 2)^{-2}$, and let $g_t \ge 0$ and
$g_t + \tfrac{\mu}{2} d(z_{t+1}, z^\ast)^2 \le \langle -w_t, \log_{z_{t+1}} z^\ast \rangle$
whenever $d(z_{t+1}, z^\ast) \le 5 R$. Then for all $t$

$$
2 \eta\, g_t + \Bigl( 1 + \frac{\eta \mu}{2} \Bigr) d(z_{t+1}, z^\ast)^2 \le d(z_t, z^\ast)^2
\qquad \text{and} \qquad
d(z_t, z^\ast)^2 \le \frac{d(z_0, z^\ast)^2}{(1 + \eta \mu/2)^t} .
$$
```

The points $p_t$ stand for the exact proximal points: both of their properties hold for the
proximal point of $z_t$ and a minimizer $z^\ast$. They imply
$d(p_t, z^\ast) \le d(z_t, z^\ast)$ as in Proposition 6, and with the first criterion
$d(z_{t+1}, z^\ast) \le \tfrac32 d(z_t, z^\ast)$. So if $d(z_t, z^\ast)^2 \le 2 R^2$, the
geodesic from $z_{t+1}$ to $z_t$ stays within distance
$(2 + \tfrac32) \sqrt2 R \le 5 R$ of $z^\ast$, the lemma applies with $D = 5R$ and
$\beta = \delta_{5R}$, and

$$
2 \eta\, g_t + (1 - \Delta_{t+1})\, d(z_{t+1}, z^\ast)^2 \le d(z_t, z^\ast)^2 .
$$

For $\Delta_{t+1} = (t + 2)^{-2}$ the products of the factors $1/(1 - \Delta_{i+1})$ are at
most $2$ and the sum of the $\Delta_{i+1}$ is at most $1$
([core](../riemannian-optimization-core/index.md)). The first fact gives
$d(z_t, z^\ast)^2 \le 2 R^2$ by induction, and then the sum of the inequalities gives
$2 \eta \sum_{i \lt t} g_i + d(z_t, z^\ast)^2 \le R^2 + 2 R^2 \sum_i \Delta_{i+1} \le 3 R^2$.
In the strongly monotone case the inequality has the additional term
$\eta \mu\, d(z_{t+1}, z^\ast)^2$ on the left, and $\Delta_{t+1} = \eta \mu/2$ leaves the factor
$1 + \eta \mu/2$.

```{prf:proposition} The inexact method for nonpositive curvature
:label: prop-riemannian-gd-proximal-point-rippa-nonpos
:nonumber:

Let $\kappa_{\max} \le 0$. Then the conclusions of the two theorems hold without the points
$p_t$ and the first criterion, with the second criterion in the form
$\|\eta\, w_t - \log_{z_{t+1}} z_t\|^2 \le \Delta_{t+1}\, d(z_{t+1}, z_t)^2$, and with the
conditions on $g_t$ for all $t$.
```

```{prf:proposition} A bound against any comparator
:label: prop-riemannian-gd-proximal-point-rippa-comparator
:nonumber:

Let $\kappa_{\max} \le 0$ and $\eta \ge 0$, and let
$\|\eta\, w_t - \log_{z_{t+1}} z_t\|^2 \le (t + 2)^{-2}\, d(z_{t+1}, z_t)^2$ for all $t$. Let $c$
be any point, let $d(z_t, c) \le B$ for all $t$, and let $h_t$ be numbers, of any sign, with
$h_t \le \langle -w_t, \log_{z_{t+1}} c \rangle$. Then for all $t$

$$
2 \eta\, (h_0 + \dots + h_{t-1}) + d(z_t, c)^2 \le d(z_0, c)^2 + B^2 .
$$
```

For $\kappa_{\max} \le 0$ the constant $\delta$ is $1$ on every ball, so the lemma needs no
bound on distances; the paper notes this in its proof of Proposition 9. The lemma also holds
for every point in place of $z^\ast$, which gives the second proposition: a comparator $c$ need
not be a solution, but then the sequence is not known to approach it, and the bound $B$ takes
the place of $2 R^2$.

For minimization, $w_t$ is a subgradient of $f$ at $z_{t+1}$ and $g_t$ is the gap.

```{prf:theorem} The inexact method for minimization
:label: thm-riemannian-gd-proximal-point-rippa-convex
:enumerator: 7

Let $X$ be a geodesically convex set that contains the closed ball of radius $5R$ around
$z^\ast$, let $f$ be geodesically convex on $X$, and let $z^\ast$ minimize $f$ over $X$. Let
$\eta \gt 0$ and $d(z_0, z^\ast) \le R$, where $\delta_{5R} \ge 0$, and
$5 R \sqrt{\kappa_{\max}} \lt \pi$ if $\kappa_{\max} \gt 0$. For all $t$ let $p_t$ be a proximal
point of $z_t$ and $w_t$ a subgradient of $f$ at $z_{t+1}$ on $X$, with

$$
d(z_{t+1}, p_t) \le \tfrac12\, d(z_t, p_t) \qquad \text{and} \qquad
\|\eta\, w_t - \log_{z_{t+1}} z_t\|^2 \le \frac{\delta_{5R}}{(t + 2)^2}\, d(z_{t+1}, z_t)^2 .
$$

Then for all $t$

$$
d(z_t, z^\ast)^2 \le 2 R^2 \qquad \text{and} \qquad
2 \eta \sum_{i=1}^{t} (f(z_i) - f(z^\ast)) + d(z_t, z^\ast)^2 \le 3 R^2 ,
$$

and for $N \ge 1$ the uniform geodesic average $\bar z$ of $z_1, \dots, z_N$ satisfies

$$
f(\bar z) - f(z^\ast) \le \frac{3 R^2}{2 \eta N} .
$$
```

```{prf:theorem} The inexact method for minimization, strongly convex case
:label: thm-riemannian-gd-proximal-point-rippa-strongly-convex
:enumerator: 7

In the same situation, let $\mu \ge 0$, let $w_t$ be a subgradient of $f$ at $z_{t+1}$ with
modulus $\mu$ on the ball of radius $\sqrt2 R$ around $z^\ast$, and let the second criterion
hold with $\eta \mu/2$ in place of $(t + 2)^{-2}$. Then for all $t$

$$
d(z_{t+1}, z^\ast)^2 \le \frac{d(z_t, z^\ast)^2}{1 + \eta \mu/2}
\qquad \text{and} \qquad
d(z_t, z^\ast)^2 \le \frac{R^2}{(1 + \eta \mu/2)^t} .
$$

If $\mu \gt 0$, $R \gt 0$ and $\varepsilon \gt 0$, then $d(z_t, z^\ast)^2 \le \varepsilon$ for
all

$$
t \ge \Bigl( 1 + \frac{2}{\eta \mu} \Bigr) \ln \frac{R^2}{\varepsilon} .
$$
```

Both are the theorems for a variational inequality with $g_t = f(z_{t+1}) - f(z^\ast)$: the
subgradient inequality at $z_{t+1}$ for the point $z^\ast$ is the condition on $g_t$, the
proximal points have the two properties by the core, and the average is handled by Jensen's
inequality for geodesic averages.

## Saddle point problems

For a saddle point problem $\min_{x \in X} \max_{y \in Y} f(x, y)$ the pair $z = (x, y)$ is a
point of the product of two geodesic spaces $M$ and $N$, with the distance
$d(z, z')^2 = d(x, x')^2 + d(y, y')^2$
([core](../riemannian-optimization-core/index.md)). The function $f$ is convex-concave on
$X \times Y$: geodesically convex in $x$ and geodesically concave in $y$. A saddle point
$z^\ast = (x^\ast, y^\ast)$ satisfies $f(x^\ast, y) \le f(x^\ast, y^\ast) \le f(x, y^\ast)$ on
$X \times Y$. A saddle subgradient at $z = (x, y)$ is a pair $w = (w_1, w_2)$ of a subgradient
of $f(\cdot, y)$ at $x$ and a subgradient of $-f(x, \cdot)$ at $y$; for a differentiable function
it is $(\nabla_x f, -\nabla_y f)$. A saddle proximal point of $z = (x, y)$ is a saddle point
of $f(a, b) + \tfrac{1}{2\eta} d(a, x)^2 - \tfrac{1}{2\eta} d(b, y)^2$ on $X \times Y$. In this
section both factors satisfy an upper cosine inequality and the lower cosine inequality for
$\kappa_{\max}$; the product then satisfies them too.

```{prf:proposition} The exact method for saddle point problems
:label: prop-riemannian-gd-proximal-point-rppa-saddle
:enumerator: 6

Let $X$ and $Y$ be geodesically convex, let $f$ be convex-concave on $X \times Y$, and let
$z^\ast$ be a saddle point of $f$ on $X \times Y$. Let $z_{t+1}$ be a saddle proximal point of
$z_t$ for all $t$, and let $d(z_0, z^\ast) \le R$, where $\delta_{2R} \ge 0$, and
$2 R \sqrt{\kappa_{\max}} \lt \pi$ if $\kappa_{\max} \gt 0$. Then for all $t$

$$
d(z_{t+1}, z^\ast) \le d(z_t, z^\ast) \le R .
$$
```

```{prf:theorem} The inexact method for saddle point problems
:label: thm-riemannian-gd-proximal-point-rippa-saddle
:enumerator: 7

Let $X$ and $Y$ be geodesically convex sets whose product contains the closed ball of radius
$5R$ around $z^\ast$, let $f$ be convex-concave on $X \times Y$ with the saddle point
$z^\ast = (x^\ast, y^\ast)$. Let $\eta \gt 0$ and $d(z_0, z^\ast) \le R$, where
$\delta_{5R} \ge 0$, and $5 R \sqrt{\kappa_{\max}} \lt \pi$ if $\kappa_{\max} \gt 0$. For all $t$
let $p_t$ be a saddle proximal point of $z_t$ and $w_t$ a saddle subgradient of $f$ at
$z_{t+1} = (x_{t+1}, y_{t+1})$, with

$$
d(z_{t+1}, p_t) \le \tfrac12\, d(z_t, p_t) \qquad \text{and} \qquad
\|\eta\, w_t - \log_{z_{t+1}} z_t\|^2 \le \frac{\delta_{5R}}{(t + 2)^2}\, d(z_{t+1}, z_t)^2 .
$$

Then for all $t$

$$
d(z_t, z^\ast)^2 \le 2 R^2 \qquad \text{and} \qquad
2 \eta \sum_{i=1}^{t} \bigl( f(x_i, y^\ast) - f(x^\ast, y_i) \bigr) + d(z_t, z^\ast)^2 \le 3 R^2 ,
$$

and for $N \ge 1$ the uniform geodesic average $(\bar x, \bar y)$ of $z_1, \dots, z_N$
satisfies

$$
f(\bar x, y^\ast) - f(x^\ast, \bar y) \le \frac{3 R^2}{2 \eta N} .
$$
```

```{prf:theorem} The inexact method for saddle point problems, strongly convex-concave case
:label: thm-riemannian-gd-proximal-point-rippa-saddle-strongly
:enumerator: 7

In the same situation, let $\mu \ge 0$, let $w_t$ be a saddle subgradient of $f$ at $z_{t+1}$
with modulus $\mu$ on a product of sets that contains $z^\ast$, and let the second criterion
hold with $\eta \mu/2$ in place of $(t + 2)^{-2}$. Then for all $t$

$$
d(z_{t+1}, z^\ast)^2 \le \frac{d(z_t, z^\ast)^2}{1 + \eta \mu/2}
\qquad \text{and} \qquad
d(z_t, z^\ast)^2 \le \frac{R^2}{(1 + \eta \mu/2)^t} .
$$

If $\mu \gt 0$, $R \gt 0$ and $\varepsilon \gt 0$, then $d(z_t, z^\ast)^2 \le \varepsilon$ for
all $t \ge (1 + \tfrac{2}{\eta \mu}) \ln (R^2/\varepsilon)$.
```

These are the statements of the previous sections for the product space. A saddle proximal
point is not farther from $z_t$ than a saddle point, and
$\langle \log_{p_t} z_t, \log_{p_t} z^\ast \rangle \le 0$; the gap inequality of saddle
subgradients,

$$
f(x, y^\ast) - f(x^\ast, y) + \frac{\mu}{2}\, d(z, z^\ast)^2 \le \langle -w, \log_z z^\ast \rangle ,
$$

is the condition on $g_t$ with $g_t = f(x_{t+1}, y^\ast) - f(x^\ast, y_{t+1}) \ge 0$; and
geodesic averages in the product are taken in each component
([core](../riemannian-optimization-core/index.md)).

The quantity $f(\bar x, y^\ast) - f(x^\ast, \bar y)$ is nonnegative and vanishes at the saddle
point, but it does not measure how far $(\bar x, \bar y)$ is from being a saddle point: for
$f(x, y) = x y$ on $\mathbb{R} \times \mathbb{R}$ it is zero for every point. A point is an
$\varepsilon$-saddle point on $X \times Y$ if $f(\bar x, b) - f(a, \bar y) \le \varepsilon$ for
all $a \in X$ and $b \in Y$. For $\kappa_{\max} \le 0$ this can be shown for bounded sets.

```{prf:theorem} An approximate saddle point, for nonpositive curvature
:label: thm-riemannian-gd-proximal-point-rippa-saddle-approx
:nonumber:

Let $\kappa_{\max} \le 0$. Let $X$ and $Y$ be geodesically convex, let $f$ be convex-concave on
$X \times Y$ with the saddle point $z^\ast$, and let every point of $X \times Y$ have distance
at most $\rho$ from $z^\ast$. Let $\eta \gt 0$ and $d(z_0, z^\ast) \le R$. For all $t$ let
$z_{t+1} \in X \times Y$, with a saddle subgradient $w_t$ of $f$ at $z_{t+1}$ and

$$
\|\eta\, w_t - \log_{z_{t+1}} z_t\|^2 \le \frac{1}{(t + 2)^2}\, d(z_{t+1}, z_t)^2 .
$$

Then for $N \ge 1$ the uniform geodesic average $(\bar x, \bar y)$ of $z_1, \dots, z_N$ lies in
$X \times Y$, and for all $a \in X$ and $b \in Y$

$$
f(\bar x, b) - f(a, \bar y) \le \frac{(R + \rho)^2 + (\sqrt2 R + \rho)^2}{2 \eta N} .
$$
```

By the inexact method for nonpositive curvature the iterates stay within distance $\sqrt2 R$ of
$z^\ast$, hence within $\sqrt2 R + \rho$ of any comparator $c = (a, b)$ in $X \times Y$. The gap
inequality for the comparator $c$ gives
$f(x_{t+1}, b) - f(a, y_{t+1}) \le \langle -w_t, \log_{z_{t+1}} c \rangle$, and the bound against
a comparator ([](#prop-riemannian-gd-proximal-point-rippa-comparator)) gives
$2 \eta \sum_{i=1}^{N} (f(x_i, b) - f(a, y_i)) \le d(z_0, c)^2 + (\sqrt2 R + \rho)^2$. Jensen's
inequality in two variables passes to the average. For example, the product of the balls of
radius $5R/\sqrt2$ around $x^\ast$ and $y^\ast$ lies in the ball of radius $5R$ around $z^\ast$
and contains the ball of radius $\sqrt2 R$, in which the iterates lie; for this set
$\rho = 5R$, and the bound is less than $39 R^2/(\eta N)$.

## The composite method

Gradient descent minimizes, in every step, the quadratic upper bound of a smooth function. If
the objective is a sum $F = f + h$ in which only $f$ is smooth, the composite method replaces
only $f$ by its upper bound and keeps $h$:

$$
x_{t+1} \in \operatorname*{arg\,min}_{y \in X}
  \Bigl\{ \langle g(x_t), \log_{x_t} y \rangle + \frac{L}{2}\, d(x_t, y)^2 + h(y) \Bigr\} ,
$$

where $g$ is the gradient of $f$. A step uses one gradient of $f$; the minimization itself may
be a hard problem. The paper introduces the method to bound the number of gradients that an
implementation of the inexact proximal point method needs.

```{prf:definition} Step of the composite method
:label: def-riemannian-gd-proximal-point-composite-step
:nonumber:

A point $x' \in X$ is a *step of the composite method* from $x$, for the field $g$, the
function $h$ and the constant $L$, if it minimizes
$y \mapsto \langle g(x), \log_x y \rangle + \tfrac{L}{2} d(x, y)^2 + h(y)$ over $X$.
```

```{prf:lemma} One step of the composite method
:label: lem-riemannian-gd-proximal-point-composite-step
:nonumber:

Let $X$ be geodesically convex, let $f$ be g-convex and $L$-smooth on $X$ with the gradient
$g$, $L \ge 0$, let $F = f + h$ be strongly geodesically convex on $X$ with modulus
$\mu \gt 0$, and let $x^\ast$ minimize $F$ over $X$. Let $x'$ be a step of the composite method
from $x \in X$. Then for every $\alpha \in [0, 1]$

$$
F(x') - F(x^\ast) \le \Bigl( 1 - \alpha + \alpha^2\, \frac{L}{\mu} \Bigr) (F(x) - F(x^\ast)) .
$$
```

```{prf:proposition} The composite method
:label: prop-riemannian-gd-proximal-point-composite-rate
:enumerator: 5

In the same situation with $L \gt 0$, let $x_0 \in X$ and let $x_{t+1}$ be a step of the
composite method from $x_t$ for all $t$. With $q = \min\{\mu/(4L), 1/2\}$, for all $t$

$$
\begin{aligned}
F(x_{t+1}) - F(x^\ast) & \le (1 - q)\, (F(x_t) - F(x^\ast)) , \\
F(x_t) - F(x^\ast) & \le (1 - q)^t\, (F(x_0) - F(x^\ast)) ,
\end{aligned}
$$

and for $\varepsilon \gt 0$, $F(x_t) - F(x^\ast) \le \varepsilon$ for all
$t \ge \max\{4L/\mu, 2\}\, \ln \tfrac{F(x_0) - F(x^\ast)}{\varepsilon}$.
```

By the smoothness of $f$ and the minimality of the step,
$F(x') \le f(x) + \langle g(x), \log_x y \rangle + \tfrac{L}{2} d(x, y)^2 + h(y)$ for every
$y \in X$, and by the convexity of $f$ the right side is at most $F(y) + \tfrac{L}{2} d(x, y)^2$.
For the point $y$ at the parameter $\alpha$ of the geodesic from $x$ to $x^\ast$, the convexity
of $F$ gives $F(y) \le (1 - \alpha) F(x) + \alpha F(x^\ast)$, and
$d(x, y)^2 = \alpha^2 d(x, x^\ast)^2 \le \alpha^2 \tfrac{2}{\mu} (F(x) - F(x^\ast))$ by quadratic
growth ([core](../riemannian-optimization-core/index.md)). This is the lemma. For
$\mu \le 2L$ the choice $\alpha = \mu/(2L)$ gives the factor $1 - \mu/(4L)$, and for
$\mu \gt 2L$ the choice $\alpha = 1$ gives $L/\mu \lt 1/2$.

## Implementing the inexact method

Theorem 7 does not say how a point that satisfies its two criteria is found. For a smooth
function the paper shows that it is enough to solve the proximal problem up to a relative error
in the distance to its solution (Lemma 14), and that the composite method reaches this accuracy
in a number of steps that does not depend on $L$ (Proposition 8). In this section $f$ has the
gradient $g$, the current point is $z$, and $p$ is the exact proximal point of $z$.

```{prf:lemma} The error of an approximate proximal point
:label: lem-riemannian-gd-proximal-point-prox-error
:nonumber:

Let $M$ satisfy the Hessian bound for $[\kappa_{\min}, \kappa_{\max}]$. Let $\eta \ge 0$, let
$p$ be a point with $\eta\, g(p) = \log_p z$, and let $z'$ be a point with
$\|g(z') - \Gamma_p^{z'} g(p)\| \le L\, d(z', p)$. Let $D$ bound the distance from $z$ along the
geodesic from $z'$ to $p$, with $D \sqrt{\kappa_{\max}} \lt \pi$ if $\kappa_{\max} \gt 0$. Then

$$
\|\eta\, g(z') - \log_{z'} z\| \le \bigl( \eta L + \max\{\zeta_D, -\delta_D\} \bigr)\, d(z', p) .
$$
```

```{prf:lemma} Accuracy in distance gives the criteria
:label: lem-riemannian-gd-proximal-point-prox-criterion
:enumerator: 14

In the same situation, let $K = \eta L + \max\{\zeta_D, -\delta_D\}$, let
$C, \Delta, \beta \ge 0$ with $C\, (2 K^2 + 2 \Delta \beta) \le \Delta \beta$, and let
$d(z', p)^2 \le C\, d(z, p)^2$. Then

$$
\|\eta\, g(z') - \log_{z'} z\|^2 \le \Delta \beta\, d(z', z)^2 ,
$$

and if $C \le 1/4$, then $d(z', p) \le \tfrac12 d(z, p)$.
```

The vector $\eta\, g(z') - \log_{z'} z$ is the gradient at $z'$ of $\eta f + \Phi_z$, the
proximal function multiplied by $\eta$, and the condition on $p$ says that this gradient
vanishes at $p$. Between $p$ and $z'$ the gradient of $\eta f$ changes by at most
$\eta L\, d(z', p)$ and that of $\Phi_z$ by at most $\max\{\zeta_D, -\delta_D\}\, d(z', p)$
([core](../riemannian-optimization-core/index.md)). For the second lemma,
$d(z, p)^2 \le 2 d(z, z')^2 + 2 d(z', p)^2$ turns the assumption into
$(1 - 2C)\, d(z', p)^2 \le 2C\, d(z', z)^2$, and the condition on $C$ is
$\tfrac{2C}{1 - 2C} K^2 \le \Delta \beta$. With $\Delta = \Delta_{t+1}$ and
$\beta = \delta_{5R}$ these are the two criteria of the method. The paper takes
$C = \min\{1/4, \Delta \delta/(2 (\eta L + \zeta)^2 + 2 \Delta \delta)\}$.

```{prf:proposition} The composite method for the proximal problem
:label: prop-riemannian-gd-proximal-point-composite-prox
:nonumber:

Let $M$ satisfy the lower cosine inequality for $\kappa_{\max}$. Let $X$ be geodesically convex
and $z \in X$, let $D$ bound the distance from $z$ along the geodesics between points of $X$,
with $D \sqrt{\kappa_{\max}} \lt \pi$ if $\kappa_{\max} \gt 0$, and let $\delta_D \gt 0$. Let
$f$ be g-convex and $L$-smooth on $X$ with the gradient $g$, $L \gt 0$, and let $p \in X$
minimize $f + \tfrac{L}{2} d(\cdot, z)^2$ over $X$, with $g(p) = L \log_p z$. Let $y_0 = z$, and
let $y_{s+1}$ be a step of the composite method from $y_s$ for $f$, $h = \tfrac{L}{2}
d(\cdot, z)^2$ and $L$. Then for all $s$

$$
d(y_s, p)^2 \le \frac{2}{\delta_D} \Bigl( 1 - \frac{\delta_D}{4} \Bigr)^{s} d(z, p)^2 .
$$
```

```{prf:proposition} The composite method implements the inexact step
:label: prop-riemannian-gd-proximal-point-composite-implements
:enumerator: 8

In the same situation, let $M$ also satisfy the Hessian bound for
$[\kappa_{\min}, \kappa_{\max}]$, and let $f$ be g-convex on $X$ with a gradient $g$ that is
$L$-Lipschitz on $X$. Let $0 \lt C \le 1/4$ and $\Delta, \beta \ge 0$ with
$C\, (2 (1 + \zeta_D)^2 + 2 \Delta \beta) \le \Delta \beta$. Then for all

$$
s \ge \frac{4}{\delta_D}\, \ln \frac{2}{\delta_D\, C}
$$

the point $y_s$ satisfies the two criteria for the step from $z$ with $\eta = 1/L$:
$d(y_s, p) \le \tfrac12 d(z, p)$ and
$\|\tfrac1L g(y_s) - \log_{y_s} z\|^2 \le \Delta \beta\, d(y_s, z)^2$.
```

The function $F = f + \tfrac{L}{2} d(\cdot, z)^2$ is strongly geodesically convex on $X$ with
modulus $\mu = L\, \delta_D$, because the squared distance is $\delta_D$-strongly g-convex
([core](../riemannian-optimization-core/index.md)). So Proposition 5 applies with
$\mu/(4L) = \delta_D/4$. The initial gap is $F(z) - F(p) \le L\, d(z, p)^2$, by the smoothness
of $f$ at $p$ with $g(p) = L \log_p z$, and quadratic growth gives
$\tfrac{L \delta_D}{2} d(y_s, p)^2 \le F(y_s) - F(p)$. This proves the first proposition; the
second follows with the lemma above for $\eta = 1/L$, where $K = 1 + \zeta_D$, and a Lipschitz
gradient gives smoothness ([core](../riemannian-optimization-core/index.md)). The number of
steps, hence of gradients of $f$ per step of the proximal point method, depends on the
curvature and on the tolerance only. For $\kappa_{\max} \le 0$ it is $4 \ln(2/C)$. For a ball
$X$ of radius $2R$ around $z$ that is geodesically convex, $D = 2R$; the paper states
$\tilde O(1/\delta_{4R})$ gradient evaluations. The second half of the proposition, with
projected gradient descent in nonpositive curvature, is
[](#prop-riemannian-min-max-acceleration-prgd-implements).

## The Moreau envelope

The value of the proximal problem, as a function of the point, is the Moreau envelope of $f$.
The proximal point method is gradient descent on it, so its smoothness explains why the method
works for every $\eta$.

```{prf:definition} Moreau envelope
:label: def-riemannian-gd-proximal-point-moreau-envelope
:nonumber:

The *Moreau envelope* of $f$ on $X$ with the parameter $\eta \gt 0$ is

$$
M(x) = \inf_{z \in X} \Bigl\{ f(z) + \frac{1}{2\eta}\, d(z, x)^2 \Bigr\} .
$$
```

```{prf:proposition} The value of the Moreau envelope
:label: prop-riemannian-gd-proximal-point-moreau-value
:nonumber:

If $p$ is a proximal point of $x$, then $M(x) = f(p) + \tfrac{1}{2\eta} d(p, x)^2$.
```

In Lean the infimum of a set of real numbers that is empty or not bounded below is $0$ by
convention. The statements below are about points that have a proximal point, where the infimum
is attained.

```{prf:theorem} The Moreau envelope is smooth
:label: thm-riemannian-gd-proximal-point-moreau-smooth
:enumerator: 11

Let $M$ satisfy the upper cosine inequality for $\kappa_{\min}$. Let $p$ be a proximal point
of $x$ and $q$ a proximal point of $y$. Then

$$
M(y) \le M(x) + \Bigl\langle -\frac1\eta \log_x p, \log_x y \Bigr\rangle
  + \frac{\zeta_{d(x, p)}}{2\eta}\, d(x, y)^2 .
$$
```

```{prf:theorem} The Moreau envelope is smooth on a set
:label: thm-riemannian-gd-proximal-point-moreau-smooth-on
:enumerator: 11

Let $M$ satisfy the upper cosine inequality for $\kappa_{\min}$. Let every point $x$ of a set
$X'$ have the proximal point $\operatorname{prox}(x)$, with
$d(x, \operatorname{prox}(x)) \le D$. Then the Moreau envelope is $(\zeta_D/\eta)$-smooth on
$X'$ with the gradient $g(x) = -\tfrac1\eta \log_x \operatorname{prox}(x)$.
```

The point $p$ is feasible for the proximal problem of $y$, so
$M(y) \le f(p) + \tfrac{1}{2\eta} d(p, y)^2 = M(x) + \tfrac{1}{2\eta} (d(p, y)^2 - d(p, x)^2)$,
and the upper cosine inequality at $x$ for the points $y$ and $p$ bounds the difference of
the squared distances. Only the upper cosine inequality is used, so the theorem holds in
positive curvature, where the envelope need not be g-convex (Remark 16 of the paper); for
$\kappa_{\min} \ge 0$ the envelope is $(1/\eta)$-smooth. If $X$ has diameter $D$ and every
point of $X$ has a proximal point, the second form applies with $X' = X$, because proximal
points lie in $X$.

The field $g$ in the theorem is the gradient of the envelope. The paper states this for
uniquely geodesic manifolds (Lemma 10) and derives it from a Riemannian version of Danskin's
theorem. This entry has no derivatives. For nonpositive curvature it proves that the envelope
agrees with its first-order model at $x$, with the vector $g(x)$, up to a multiple of
$d(x, y)^2$, and that $g$ is Lipschitz.

```{prf:proposition} The gradient of the Moreau envelope is Lipschitz
:label: prop-riemannian-gd-proximal-point-moreau-grad-lipschitz
:enumerator: 18

Let $M$ satisfy the upper cosine inequality for $\kappa_{\min}$, the lower cosine inequality
for some $\kappa_{\max} \le 0$ and the Hessian bound for $[\kappa_{\min}, \kappa_{\max}]$. Let
$X$ be geodesically convex and $f$ geodesically convex on $X$. Let $p$ and $q$ be proximal
points of $x$ and $y$, and let $d(x, q) \le D$ and $d(y, q) \le D$. Then

$$
\Bigl\| \frac1\eta \log_x p - \Gamma_y^x \Bigl( \frac1\eta \log_y q \Bigr) \Bigr\|
  \le \frac{1 + \zeta_D}{\eta}\, d(x, y) .
$$
```

```{prf:lemma} The gradient of the Moreau envelope
:label: lem-riemannian-gd-proximal-point-moreau-gradient
:enumerator: 10

In the same situation, let also $d(x, p) \le D$. Then

$$
\Bigl| M(y) - M(x) - \Bigl\langle -\frac1\eta \log_x p, \log_x y \Bigr\rangle \Bigr|
  \le \frac{3 \zeta_D + 2}{2 \eta}\, d(x, y)^2 .
$$
```

For the proposition, the vector $\log_x p - \Gamma_y^x \log_y q$ is the sum of
$\log_x p - \log_x q$ and $\log_x q - \Gamma_y^x \log_y q$. The first has norm at most
$d(p, q) \le d(x, y)$, because the logarithm and the proximal map do not increase distances for
$\kappa_{\max} \le 0$, and the second has norm at most $\zeta_D\, d(x, y)$ by the Hessian bound
([core](../riemannian-optimization-core/index.md)). For the lemma, the upper bound is
Theorem 11. Theorem 11 with the roles of $x$ and $y$ exchanged gives
$M(x) \le M(y) + \langle g(y), \log_y x \rangle + \tfrac{\zeta_D}{2\eta} d(x, y)^2$, the transport
turns $\langle g(y), \log_y x \rangle$ into $-\langle \Gamma_y^x g(y), \log_x y \rangle$, and the
proposition replaces $\Gamma_y^x g(y)$ by $g(x)$ at the cost
$\tfrac{1 + \zeta_D}{\eta} d(x, y)^2$.

```{prf:proposition} The proximal point method is gradient descent on the envelope
:label: prop-riemannian-gd-proximal-point-moreau-proximal-gd
:nonumber:

Let $\eta \ne 0$, and let $\operatorname{prox}$ be any map from $M$ to $M$. A sequence
$z_0, z_1, \dots$ is a run of gradient descent with step size $\eta$ for the field
$g(x) = -\tfrac1\eta \log_x \operatorname{prox}(x)$ if and only if
$z_{t+1} = \operatorname{prox}(z_t)$ for all $t$.
```

With the step size $\eta$ and the smoothness constant $\zeta_D/\eta$ the product $L \eta$ is
$\zeta_D$, which is less than $2$ only for small $D$. So the theorem on gradient descent of
this entry applies to the envelope only then, and the results on the proximal point method are
proved directly above.

## The gradient of the Moreau envelope in every curvature

Lemma 10 of the paper gives the gradient $-\tfrac1\eta \log_x \operatorname{prox}(x)$ of the
Moreau envelope on every uniquely geodesic manifold, and derives it from a version of
Danskin's theorem (Proposition 31). Neither statement holds as printed; see the errata. Here a
function $h$ has the *first-order expansion* at $x$ with the vector $v \in T_x$ if
$(h(y) - h(x) - \langle v, \log_x y\rangle)/d(x, y) \to 0$ as $y \to x$, for all points $y$ of
the space. With an exponential map this says that $v$ is the gradient of $h \circ \exp_x$ at
$0$ ([](#lem-riemannian-min-max-acceleration-pullback)).

```{prf:proposition} Danskin's theorem
:label: prop-riemannian-gd-proximal-point-danskin
:nonumber:

Let $Y$ be a compact subset of a topological space, $h(x', y)$ a family of functions of $x'$
indexed by $y \in Y$, and $\varphi(x') = \max_{y \in Y} h(x', y)$, attained for $x'$ near $x$. Let $y^\ast$
be the unique maximizer of $h(x, \cdot)$, and let $h(x, \cdot)$ be upper semicontinuous on $Y$.
Let there be vectors $G(y) \in T_x$, bounded on $Y$ and continuous at $y^\ast$, such that for
every $\varepsilon \gt 0$ and all $x'$ near $x$ and all $y \in Y$:
$|h(x', y) - h(x, y) - \langle G(y), \log_x x'\rangle| \le \varepsilon\, d(x, x')$. Then $\varphi$
has the first-order expansion at $x$ with the vector $G(y^\ast)$.
```

For $x'$ near $x$ every maximizer at $x'$ lies near $y^\ast$. Otherwise its value at $x$ would
stay below the maximum by a fixed gap, by compactness and uniqueness, while the members of the
family change by less than the gap. With a maximizer $y'$ at $x'$, the difference
$\varphi(x') - \varphi(x)$ lies between $h(x', y^\ast) - h(x, y^\ast)$ and
$h(x', y') - h(x, y')$, and the expansions with $G(y')$ close to $G(y^\ast)$ finish the proof.
Convexity is not needed. The uniformity and the continuity of $G$ are, as the next example
shows.

```{prf:definition} The example to Proposition 31
:label: def-riemannian-gd-proximal-point-danskin-example
:nonumber:

$h(x, y) = -y + 2 \min(|x|, y)$ for real $x$ and $y$.
```

```{prf:proposition} Proposition 31 as printed fails
:label: prop-riemannian-gd-proximal-point-danskin-printed
:nonumber:

The function $h$ is continuous, $y = 0$ is the unique maximizer of $h(0, \cdot)$ on $[0, 1]$, and
$h(\cdot, 0) = 0$. For $t \in [0, 1]$ the maximum of $h(t, \cdot)$ on $[0, 1]$ is $t$, attained
at $y = t$.
```

So $\max_y h(t, y) = t$ for $t \in [0, 1]$, whereas the printed proposition gives the
directional derivative $0$ in the direction $1$ and the gradient $0$ at $x = 0$. Here
$h(\cdot, y)$ is not convex for $y \gt 0$, and the family has no uniform first-order expansion
at $0$: for $y \gt 0$ the function $h(\cdot, y)$ has a corner there.

For the proximal problem the family is $h(x', y) = -f(y) - d(y, x')^2/(2\eta)$ with $y \in X$.
The two cosine inequalities at $x$ expand $d(y, x')^2$ uniformly in $y$, with the vectors
$G(y) = \tfrac1\eta \log_x y$. Upper semicontinuity comes from the lower semicontinuity of
$f$, and the continuity of $G$ at the proximal point is the continuity of the logarithm.

```{prf:lemma} Lemma 10 in every curvature
:label: lem-riemannian-gd-proximal-point-moreau-gradient-curved
:nonumber:

Let $M$ satisfy the upper cosine inequality for $\kappa_{\min}$ and the lower one for
$\kappa_{\max}$. Let $X$ be compact, $f$ lower semicontinuous on $X$, $\eta \gt 0$, and let $p$
be the unique proximal point of $x$. Let $d(a, x) \le D$ for $a \in X$, $r \gt 0$ with
$(D + r)\sqrt{\kappa_{\max}} \lt \pi$ if $\kappa_{\max} \gt 0$, and let $\log_x$ be continuous at
$p$ on $X$. Then the Moreau envelope has the first-order expansion at $x$ with the vector
$-\tfrac1\eta \log_x p$.
```

Neither convexity of $f$ nor of $X$ is used. Uniqueness follows from strong convexity of the
proximal problem.

```{prf:proposition} Unique proximal points
:label: prop-riemannian-gd-proximal-point-prox-unique
:nonumber:

Let $X$ be geodesically convex and $f$ $(-\rho)$-strongly convex along geodesics in $X$. Let
$D$ bound the distances from $x$ to the points of geodesics of $X$, with
$D\sqrt{\kappa_{\max}} \lt \pi$ if $\kappa_{\max} \gt 0$, and let $\eta^{-1} \delta_D \gt \rho$.
Then $x$ has at most one proximal point.
```

Without uniqueness the lemma fails, and in positive curvature uniqueness can fail for convex
$f$.

```{prf:proposition} Lemma 10 fails without a unique proximal point
:label: prop-riemannian-gd-proximal-point-moreau-gradient-fails
:nonumber:

In a real inner product space with three orthonormal vectors there are a cap of the unit sphere
of radius less than $\pi/2$, a compact geodesically convex set $X$ in it and a point $y$ with two
different proximal points for $f = 0$ and $\eta = 1$. The Moreau envelope has no first-order
expansion at $y$.
```

With orthonormal $e_1, e_2, e_3$, the cap has the center $\cos(\pi/3) e_1 + \sin(\pi/3) e_3$ and
the radius $\pi/2 - 1/4$. The set $X$ is the arc $\{\cos\theta\, e_1 + \sin\theta\, e_2 :
|\theta| \le \pi/4\}$, and $y = \cos(2\pi/3) e_1 + \sin(2\pi/3) e_3$. Its inner product with
$\cos\theta\, e_1 + \sin\theta\, e_2$ is $-\tfrac12 \cos\theta$, so the endpoints $a$ and $b$ of
the arc are the nearest points. The envelope $M = \tfrac12 d(\cdot, X)^2$ lies below
$\tfrac12 d(\cdot, a)^2$ and touches it at $y$. So a first-order vector of $M$ at $y$ would have
to be $-\log_y a$, since $y$ is an interior point of the cap. For the same reason it would have
to be $-\log_y b$, and $\log_y a \ne \log_y b$.

On caps the logarithm is continuous, so the lemma applies whenever the proximal point is
unique.

```{prf:proposition} Lemma 10 on caps
:label: prop-riemannian-gd-proximal-point-moreau-gradient-cap
:nonumber:

In a cap of the unit sphere of radius less than $\pi/2$, let $X$ be compact, $f$ lower
semicontinuous on $X$ and $\eta \gt 0$. If $x$ has a unique proximal point $p$, the Moreau
envelope has the first-order expansion at $x$ with the vector $-\tfrac1\eta \log_x p$.
```

## Existence on compact sets

The methods above take proximal points, projections and composite steps as given points with
their defining properties. On a compact set these points exist. For proximal points and
projections, lower semicontinuity of the objective suffices.

```{prf:proposition} Proximal points on compact sets
:label: prop-riemannian-gd-proximal-point-proximal-exists
:nonumber:

Let $X$ be compact and nonempty and let $h$ be lower semicontinuous on $X$. For every $\eta$
and every point $z$, the function $h$ has a proximal point of $z$ on $X$.
```

```{prf:proposition} Projections on compact sets
:label: prop-riemannian-gd-proximal-point-projection-exists
:nonumber:

Every point has a metric projection onto a compact nonempty set.
```

The objective of a composite step also contains the linear term
$\langle g(x), \log_x y\rangle$. In nonpositive curvature the logarithm $\log_x$ is
$1$-Lipschitz ([](#prop-riemannian-optimization-core-logmap-nonexpansive)), so this term is
continuous in $y$.

```{prf:proposition} Composite steps on compact sets
:label: prop-riemannian-gd-proximal-point-composite-exists
:nonumber:

Let the lower cosine inequality hold for some $\kappa \le 0$, let $X$ be compact and nonempty
and let $h$ be lower semicontinuous on $X$. For every point $x$, every field $g$ and every $L$
there is a step of the composite method from $x$.
```

## Examples and reductions

**The reduction of Remark 13.** If a bound $R \ge d(x_0, x^\ast)$ is known, a convex problem
becomes strongly convex by adding $\tfrac{\varepsilon}{2R^2} d(\cdot, x_0)^2$.

```{prf:proposition} Approximate minimizers of the regularized function
:label: prop-riemannian-gd-proximal-point-regularized-reduction
:nonumber:

Let $R \gt 0$, $\varepsilon \ge 0$ and $F = f + \tfrac{\varepsilon}{2R^2} d(\cdot, x_0)^2$. If
$F(\hat x) \le F(z) + \varepsilon/2$ for all $z$, then $f(\hat x) \le f(x) + \varepsilon$ for
every point $x$ with $d(x, x_0) \le R$.
```

```{prf:proposition} The minimizer of the regularized function
:label: prop-riemannian-gd-proximal-point-regularized-distance
:nonumber:

Let $R, \varepsilon \gt 0$. A minimizer of $F = f + \tfrac{\varepsilon}{2R^2} d(\cdot, x_0)^2$
is at most as far from $x_0$ as every minimizer of $f$.
```

```{prf:proposition} The constants of the regularized function
:label: prop-riemannian-gd-proximal-point-regularized-constants
:nonumber:

Let $M$ satisfy the upper cosine inequality for $\kappa_{\min}$ and the lower one for
$\kappa_{\max}$, and let $X$ lie in the ball of radius $D$ around $x_0$, with its geodesics
within distance $D$ of $x_0$ ($D \sqrt{\kappa_{\max}} \lt \pi$ if $\kappa_{\max} \gt 0$). If $f$
is $L$-smooth and $\mu$-strongly convex on $X$, then
$f + \tfrac{\varepsilon}{R^2} \cdot \tfrac12 d(\cdot, x_0)^2$ is
$(L + \zeta_D \varepsilon / R^2)$-smooth and $(\mu + \delta_D \varepsilon/R^2)$-strongly convex
on $X$, with the gradient $g - \tfrac{\varepsilon}{R^2} \log_x x_0$.
```

The first proposition holds for every comparison point within distance $R$, not only for a
minimizer. With the second, the minimizer of $F$ lies within $R$ of $x_0$, and the third gives
the condition number on a ball around it, as in the remark.

**The Karcher mean.** For points $y_1, \dots, y_n$ the Karcher mean minimizes the function of
the experiments.

```{prf:definition} The Karcher function
:label: def-riemannian-gd-proximal-point-karcher
:nonumber:

The *Karcher function* of $y_1, \dots, y_n$ is
$F(x) = \tfrac{1}{2n} \sum_{i=1}^n d(x, y_i)^2$.
```

```{prf:proposition} The Karcher mean lies in the convex hull
:label: prop-riemannian-gd-proximal-point-karcher
:nonumber:

Let $M$ satisfy the cosine inequalities for $\kappa_{\min}$ and for some $\kappa_{\max} \le 0$,
let $X$ be geodesically convex and $y_1, \dots, y_n \in X$, $n \ge 1$. A minimizer of the
Karcher function that has a metric projection onto $X$ lies in $X$.
```

This is Proposition 30. The projection $p$ of the minimizer $x^\ast$ is not farther from any
$y_i$, so $F(p) \le F(x^\ast)$. Since $\tfrac12 d(\cdot, y_i)^2$ is $1$-strongly convex along
geodesics in nonpositive curvature, the midpoint $m$ of $x^\ast$ and $p$ has
$F(m) \le F(x^\ast) - \tfrac18 d(x^\ast, p)^2$, and the minimality of $x^\ast$ forces $p = x^\ast$.

**Remark 16: the sphere.** In nonpositive curvature the proximal map of a convex function and
the projection onto a geodesically convex set are nonexpansive
([](#prop-riemannian-optimization-core-prox-nonexpansive-points),
[](#prop-riemannian-optimization-core-projection-nonexpansive)). On the sphere they are not,
already for a geodesic segment.

```{prf:proposition} The projection onto an arc of the sphere
:label: prop-riemannian-gd-proximal-point-sphere-arc
:nonumber:

In a real inner product space with three orthonormal vectors there are a cap of the sphere of
radius less than $\pi/2$, a geodesically convex arc $X$ of a great circle in it and two points
$\hat x$, $\hat y$ of the cap whose metric projections $x$, $y$ onto $X$ satisfy
$d(\hat x, \hat y) \lt d(x, y)$. The Moreau envelope of the indicator of $X$ is not
geodesically convex on the cap.
```

The construction follows the remark of the paper. With orthonormal $e_1, e_2, e_3$ the arc is
$\{\cos\theta\, e_1 + \sin\theta\, e_2 : |\theta| \le a\}$ with endpoints $x$, $y$, and
$\hat x$, $\hat y$ are the points at distance $r$ from $x$, $y$ in the direction $e_3$, in the cap
of radius $a + r \lt \pi/2$ around $e_1$ (the proof takes $a = r = \pi/8$). Their inner product
is $\cos^2 r \cos 2a + \sin^2 r \gt \cos 2a$, so they are closer than $x$ and $y$. The
midpoint of $\hat x$ and $\hat y$ has inner product at most
$\cos r \cos a / \cos(d(\hat x, \hat y)/2) \lt \cos r$ with every point of the arc, so its
distance to the arc exceeds $r$, while the distances of $\hat x$ and $\hat y$ are $r$. The Moreau
envelope of the indicator is half the squared distance to the arc, and it is larger at the
midpoint than at the two ends.

:::{admonition} Stronger than the paper
:class: tip

- **Theorems 1 and 3.** Both are cases of one statement for every step size $\eta$ with
  $L \eta \lt 2$ ([](#thm-riemannian-gd-proximal-point-bounded)), which also bounds
  $d(x_t, x^\ast)^2/2$ together with the gap. The paper proves the two theorems separately.
- **Proposition 2 and Theorem 3.** The rates have explicit constants:
  $f(x_t) - f(x^\ast) \le \zeta_\rho L R^2/(2t) \le \varphi^2 \zeta_R^2 L R^2/(2t)$
  ([](#prop-riemannian-gd-proximal-point-rate)) and
  $f(x_t) - f(x^\ast) \le 3 \zeta L R^2/(4t)$ ([](#thm-riemannian-gd-proximal-point-zeta)), and
  $(L/\mu) \ln(L R^2/(2 \varepsilon))$ steps under strong convexity
  ([](#prop-riemannian-gd-proximal-point-strongly-convex-complexity)). The paper states the
  rates in $O$-notation; the constant $3/4$ is the one of its proof of Theorem 3.
- **Theorem 3, strongly convex case.** The gap contracts by the factor $1 - \mu/(\zeta L)$ in
  every step, which gives $(\zeta L/\mu) \ln(L R^2/(2 \varepsilon))$ steps
  ([](#thm-riemannian-gd-proximal-point-zeta-steps)). The argument of the paper, by restarts,
  gives $\lceil 3 \zeta L/\mu \rceil \lceil \log_2(L R^2/\varepsilon) \rceil$ steps.
- **Proposition 6.** For the exact method the entry also proves the rate of the last iterate,
  $f(z_t) - f(z^\ast) \le d(z_0, z^\ast)^2/(2 \eta t)$, and the contraction factor
  $1/(1 + \eta \mu)$ under strong convexity
  ([](#prop-riemannian-gd-proximal-point-rppa-rate)). The paper obtains the rates of the exact
  method from Theorem 7: for the average of the iterates, and with the factor
  $1/(1 + \eta \mu/2)$.
- **Theorem 7.** The gap of the average is at most $3 R^2/(2 \eta N)$, for minimization and
  for the gap against the saddle point ([](#thm-riemannian-gd-proximal-point-rippa-convex),
  [](#thm-riemannian-gd-proximal-point-rippa-saddle)); the proof in the paper gives
  $3 R^2/(\eta N)$, with the sum of the tolerances bounded by $2$ where it is at most $1$.
- **Proposition 8.** The number of steps of the composite method is explicit,
  $\tfrac{4}{\delta_D} \ln \tfrac{2}{\delta_D C}$ for the relative accuracy $C$
  ([](#prop-riemannian-gd-proximal-point-composite-implements)); the paper has
  $\tilde O(1/\delta_{4R})$.
:::

:::{note}
**Differences from the paper.**

- *The setting.* The paper works on uniquely geodesic Riemannian manifolds with sectional
  curvature bounded below by $\kappa_{\min}$. Here $M$ is a geodesic space of the core with the
  upper cosine inequality for $\kappa$ as a hypothesis. That the manifolds of the paper satisfy
  it is the lemma of Zhang and Sra that the paper also uses (its Remark 22); it is not
  formalized.
- *Functions.* The paper assumes that $f$ is differentiable on an open set that contains the
  ball. Here $f$ comes with a field $g$ that satisfies the first-order inequalities on the
  ball, and no derivative is defined.
- *The minimizer.* In the paper $x^\ast$ is a minimizer of $f$, so its gradient vanishes. Here
  the hypothesis of the results for smooth functions is $g(x^\ast) = 0$, which with convexity
  makes $x^\ast$ a minimizer over the ball; the general theorem and the subgradient method
  assume that $x^\ast$ minimizes $f$ over the ball.
- *Iterates.* The paper defines the iterates with the exponential map. Here the statements are
  about sequences that satisfy $\log_{x_t} x_{t+1} = -\eta\, g(x_t)$, which exist when there is
  an exponential map ([](#prop-riemannian-gd-proximal-point-run-exists)).
- *Proofs of Theorems 1 and 3.* The paper takes the largest step size $\eta_\ast$ for which the
  step ends in the ball, which uses that the ball is compact, and shows that it is at least the
  step size of the method. This gives the claim when the step sizes that end in the ball form
  an interval, as for a geodesically convex ball. Here the argument is run from the other end:
  if the step left the ball, the intermediate value theorem gives a shorter step that ends on
  the boundary of the ball, and the estimate of the paper excludes this. Neither compactness
  nor convexity of the ball is used.
- *Proposition 2.* The paper refers to rates proved elsewhere. Here the rates follow from the
  potential of the general theorem and from the contraction of the gap.
- *Theorem 4.* The paper assumes that $f$ is $L_p$-Lipschitz on the ball and uses that the
  subgradients have norm at most $L_p$. Here the bound $G$ on the norms of the subgradients is
  the hypothesis. That the ball is geodesically convex is a hypothesis; for an upper curvature
  bound $\kappa_{\max} \le 0$ it follows from the lower cosine inequality
  ([core](../riemannian-optimization-core/index.md)). The update rule is required for the
  first $N$ steps only.
- *Hyperbolic space.* The statements of Theorem 1 and Proposition 2 for hyperbolic space are
  replaced by statements with a hypothesis on the initial gap; see the errata.
- *Proximal points.* The paper defines the proximal point as the minimizer over the manifold,
  for functions with values in $\mathbb{R} \cup \{+\infty\}$, and notes that it exists in its
  setting. Here functions are real-valued, proximal points are taken over a geodesically convex
  set $X$, and the statements are about sequences whose terms are proximal points; their
  existence is not proved. In Theorem 7 the exact proximal points $p_t$ and the subgradients
  $w_t$ are part of the data.
- *Positive curvature.* Proposition 6 has the hypothesis $\delta_{2R} \ge 0$ and Theorem 7 the
  hypothesis $\delta_{5R} \ge 0$, which the paper does not state; see the errata. For
  $\kappa_{\max} \le 0$ both hold. The paper remarks in its preliminaries that in positive
  curvature the radii of the balls it assumes may be restricted.
- *Saddle point problems.* The paper states Proposition 6 and Theorem 7 for minimization and
  for saddle point problems together. Here Theorem 7 is proved for a variational inequality on
  one geodesic space and then specialized to minimization and to saddle point problems on the
  product of two geodesic spaces; Proposition 6 has one statement for each. In the paper the
  feasible set of a saddle point problem is a ball of the product; here it is a product
  $X \times Y$ of two geodesically convex sets that contains this ball. For saddle point
  problems the conclusion of Theorem 7 is the bound for the gap against the saddle point, and
  the $\varepsilon$-saddle point property is proved for $\kappa_{\max} \le 0$ only; see the
  errata.
- *The composite method.* The paper assumes that the second function is proper, lower
  semicontinuous and g-convex, and proves that the minimizer in the update rule exists. Here a
  step of the method is a relation, its existence is not proved, and the second function is an
  arbitrary real function; the hypothesis is that the sum is strongly geodesically convex.
- *Lemma 14 and Proposition 8.* The paper bounds the gradient of the proximal function at the
  new point through the smoothness of this function and the minimality of the exact proximal
  point. Here the gradient of $f$ is assumed to be $L$-Lipschitz, and the exact proximal point
  $p$ enters through $\eta\, g(p) = \log_p z$; in Proposition 8 it also minimizes the proximal
  function over $X$. Both hold for the proximal point over the whole space when it lies in $X$,
  which is the situation of the paper. The constants are $\zeta_D$ and $\delta_D$ for a bound
  $D$ on the distances from $z$, in place of $\zeta_{3R}$ and $\delta_{2R}$, and the initial
  gap is bounded by $L\, d(z, p)^2$, where the paper has $\tfrac{L (1 + \zeta_{2R})}{2} d(z, p)^2$.
- *The Moreau envelope.* The envelope is an infimum over $X$, and the statements assume
  proximal points at the points involved. The paper proves Lemma 10, the formula for the
  gradient, on uniquely geodesic manifolds from a Riemannian version of Danskin's theorem (its
  Proposition 31). For $\kappa_{\max} \le 0$ the lemma is proved here as a two-sided bound with
  an explicit constant. In every curvature it is proved as a first-order expansion, from a
  corrected Danskin theorem, for a unique proximal point and a continuous logarithm; the
  gradient is not defined through charts. In Proposition 18
  the paper writes the constant as $\zeta$ without a distance; here it is $\zeta_D$ for
  $D \ge d(x, q), d(y, q)$.
- *Additions.* The proposition on monotone distances
  ([](#prop-riemannian-gd-proximal-point-fejer)), the rate of the exact proximal point method
  ([](#prop-riemannian-gd-proximal-point-rppa-rate)), the lemma on one step of the composite
  method for every $\alpha$ ([](#lem-riemannian-gd-proximal-point-composite-step)), the bound
  against a comparator
  ([](#prop-riemannian-gd-proximal-point-rippa-comparator)) and the theorem on approximate
  saddle points ([](#thm-riemannian-gd-proximal-point-rippa-saddle-approx)) are not in the
  paper.
:::

## Coverage

Covered: the results of the paper on gradient descent (Theorem 1, Proposition 2, Theorem 3,
Theorem 4, and Remark 12 through the descent of a gradient step); on the composite method
(Proposition 5); on the proximal point method (Proposition 6, Theorem 7), for minimization and
for saddle point problems, with Theorem 7 also in the form for variational inequalities; on
the implementation of the inexact method by the composite method (Lemma 14 and the first half
of Proposition 8); and on the Moreau envelope (Theorem 11, Proposition 18 for nonpositive
curvature, and Lemma 10 with Proposition 31 in corrected form for every curvature, with
counterexamples to the printed versions). Of the auxiliary results of the paper, Proposition 20, Lemmas 17,
24, 25, 27 and 29, Corollaries 26 and 28 and Definition 15 are in the
[core](../riemannian-optimization-core/index.md), in the forms stated there; Lemma 21,
Remark 22 and Lemma 23 are the comparison inequalities that the core takes as hypotheses. For
hyperbolic spaces these are proved in
[Spaces of constant curvature](../constant-curvature-spaces/index.md), and Theorem 1 with
Proposition 2 is also stated for hyperbolic space itself
([](#cor-riemannian-gd-proximal-point-hyperbolic-space)). The reduction of Remark 13,
Proposition 30 on the Karcher mean, and the example of Remark 16 on the sphere of
[Spaces of constant curvature](../constant-curvature-spaces/index.md) are covered as well, and
so is the existence of proximal points, projections and composite steps on compact sets.

The second half of Proposition 8, for projected gradient descent on Hadamard manifolds, is
proved in the entry on Riemannian min-max optimization, where that method is formalized
([](#prop-riemannian-min-max-acceleration-prgd-implements)).

Not covered: Proposition 9 (gradient descent ascent for min-max problems), which rests on
rates proved in other papers; the existence of the minimizers in the composite method and in
the proximal problem on sets that are not compact; and Proposition 19, which the paper obtains
by differentiating the optimality condition.

## The formal statements at a glance

```{literalinclude} ../../lean/Lemmata/RiemannianGD/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/riemannian-gd-proximal-point.md
```

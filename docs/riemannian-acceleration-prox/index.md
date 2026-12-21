---
title: "Accelerated Riemannian optimization: handling constraints with a prox to bound geometric penalties [formalization]"
numbering:
  headings: false
---

```{include} ../_generated/provenance/riemannian-acceleration-prox.md
```

:::{note}
This entry formalizes results of the paper *Accelerated Riemannian Optimization: Handling
Constraints with a Prox to Bound Geometric Penalties* by David Martínez-Rubio and Sebastian
Pokutta [@martinezrubio2023accelerated]. It covers Riemacon (Algorithm 1), its Lyapunov inequality
(Proposition 3), and its rates for convex and strongly convex objectives (Theorem 4). It also
covers the outer ball-optimization loop of Algorithm 2: the radius bound (Proposition 11),
the accuracy part of Theorem 6 given accurate ball solves, and the regularization reduction.
From the appendix it covers the projected and unprojected gradient methods and the
alternative subroutine with its warm start (Propositions 14, 15 and 17, Theorem 16, Lemma 18,
Remark 20). The gradient-oracle implementation of the ball solver is not formalized. Numbers refer to
the arXiv version.
:::

:::{admonition} Errata
:class: warning

**Proof of Proposition 3.** In the tangent space at the proximal center, Lemma 8 adds
$\Delta E(c,\log_x p)$ for the old carried vector $c$. Dropping $1-\Delta$ from the new
objective term at the start of the proof leaves $\Delta E(m,\log_x p)$, for the vector $m$
after the mirror step, to absorb it. The proof gives no bound of the old energy by the new
one. Keeping $1-\Delta$ on the objective difference gives the
coefficient $(1-\Delta)(1+\Delta)=1-\Delta^2\le1$ on the old carried energy. This is how
[](#prop-riemannian-acceleration-prox-lyapunov) is proved. The statement and the proximal
tolerance are unchanged.

**Proof of Theorem 4, restarts.** One sentence has $\log(\mu R_0^2\varepsilon)$ where
$\log(\mu R_0^2/\varepsilon)$ is meant, as in the next sentence. The explicit estimate for
every block is [](#thm-riemannian-acceleration-prox-restart).

**The geometric penalty after Theorem 6.** The summary bounds $\zeta_R^2$ by
$(1+R|\kappa_{\min}|)^2$. The upper bound is $(1+R\sqrt{|\kappa_{\min}|})^2$; see the
[core's bounds for $\zeta$](../riemannian-optimization-core/index.md#prop-riemannian-optimization-core-zeta-bounds).
For instance, with $\kappa_{\min}=-1/4$ and $R=8$, even the lower bound
$\zeta_R\ge R\sqrt{|\kappa_{\min}|}=4$ exceeds the printed $1+R|\kappa_{\min}|=3$.

**Proposition 15.** The printed rate $1-2\mu(2-\zeta_D)/L$ is false. Multiplying the term
$-\tfrac\mu2\|x_t-x^\ast\|^2$ by $\zeta_D\eta/(1-L\eta/2)=2(2-\zeta_D)/L$ gives
$-\mu(2-\zeta_D)/L$, so the proof shows the factor $1-\mu(2-\zeta_D)/L$. On the real line take
$f(x)=x^2/2$, so $\mu=L=1$ and $\zeta_D=1$, the step $\eta=1$, and the ball of radius $1$ around
$x_0=1$. The first step lands on the minimizer $0$, and the printed bound would give
$0\le-1$ ([](#prop-riemannian-acceleration-prox-projected-gd-printed)). The corrected factor
is [](#prop-riemannian-acceleration-prox-projected-gd). The first display of the proof also
lacks the factor $2$ in front of the inner product of the cosine inequality.

**Theorem 16.** $R$ is the maximum of $d(x_t,x^\ast)$ over $t\in\{1,\dots,T\}$. The proof
bounds $\Delta_t\le R\|\nabla f(x_t)\|$ for $t=0,\dots,T-1$, so the maximum has to include
$t=0$ and need not include $T$. With this change the proof gives
$f(x_T)-f(x^\ast)\le2LR^2/T$ ([](#thm-riemannian-acceleration-prox-gd-sublinear)).

**Proposition 17.** At $\alpha=\mu/(2L)$ the last step of the proof evaluates
$\alpha(1-\alpha L/\mu)$ as $\mu/(2L)$; its value is $\mu/(4L)$. So the printed proof only
gives the factor $1-\mu/(4L)$. The stated factor $1-\mu/(2L)$ is true. Using the first-order
strong convexity inequality in the smoothness model, instead of the zeroth-order steps
②–④, gives $1-\mu/L$ ([](#prop-riemannian-acceleration-prox-model-step)).

**Lemma 18.** The lemma is stated for any Riemannian manifold. Steps ① and ③ of its proof use
that the projection onto $\mathcal X$ does not increase distances to points of $\mathcal X$ and
that $\delta_{D'}=1$. Both hold in nonpositive curvature, the setting of Remark 20, and this is
what the checked lemma assumes ([](#lem-riemannian-acceleration-prox-subroutine-warm-start)).

**Remark 19.** The remark bounds $h(p)$ above by
$h(x')+\langle\nabla h(x'),\log_{x'}p\rangle+\tfrac{L'}2d(x,p)^2$, with the projected point $x$
in place of its projection $x'$. With $d(x,p)$ the warm start fails: on $X=[0,1]\subseteq\mathbb R$
take $x=2$, so $x'=1$, $L'=1$ and the convex quadratic $h(p)=(p-1)+\tfrac32(p-1)^2$. Both
printed bounds hold, the step and its projection give $p_0=0$, and $h(p_0)-h(x')=\tfrac12>0$
([](#prop-riemannian-acceleration-prox-star-warm-start-printed)). The proof uses the upper
bound only at $p_0$, and with $d(x',p_0)$. With $d(x',p)$ the remark holds
([](#lem-riemannian-acceleration-prox-star-warm-start)).
:::

Riemacon accelerates proximal optimization on a geodesically convex set. It combines an
inexact proximal step, which produces a feasible point, with a mirror step in a tangent space.
The mirror vector is clipped before choosing the next proximal center; the center itself need
not be feasible, but it stays close enough to the set to control the comparison constants.

The setting is that of [Riemannian optimization: the core](../riemannian-optimization-core/index.md).
Write $\log_x y$ for the logarithm, $\Gamma_x^y$ for transport, and $d$ for distance. Unless
stated otherwise the space satisfies the upper and lower cosine inequalities and the Hessian
bound with curvature bounds $\kappa_{\min},\kappa_{\max}$, where $\kappa_{\max}\le 0$. Write
$\zeta_r$ for the constant of the lower curvature bound at radius $r$. We use a nonempty
geodesically convex set $X$ of diameter at most $D\ge0$, an objective $f$ that is convex along
geodesics in $X$, and a minimizer $p$ of $f$ on $X$. Neither differentiability nor smoothness
of $f$ is needed for Algorithm 1.

## Riemacon

The proximal parameter is $\gamma\gt0$ ($\lambda$ in the paper). The algorithm chooses
$\xi=4\zeta_{2D}-3$; the proofs apply for every $\xi\ge4\zeta_{2D}-3$. For $k\ge1$ put

$$
a_k=\frac{2\gamma(k+32\xi)}5,\qquad
A_k=\gamma\left(\frac{k(k+1+64\xi)}{5\xi}+200\xi\right),\qquad
\Delta_k=\frac{1}{(k+1)^2}.
$$

Here $A_0=200\gamma\xi$, $A_k=A_{k-1}+a_k/\xi$, and $\Delta_0=1$.

```{prf:definition} The relative proximal test
:label: def-riemannian-acceleration-prox-relative-prox
:nonumber:

For a center $x$, let $F_x(y)=f(y)+d(y,x)^2/(2\gamma)$ and let $q$ minimize $F_x$ on $X$. An
output $y\in X$ satisfies the relative test with tolerance $\Delta$ if

$$
F_x(y)-F_x(q)\le \frac{\Delta\,d(x,q)^2}{78\gamma}.
$$

The exact proximal point $q$ is a witness; it is not supplied to the algorithm.
```

```{prf:definition} One Riemacon step
:label: def-riemannian-acceleration-prox-step
:nonumber:

Let $y_-$ and $w\in T_{y_-}$ be the preceding output and its dual vector. Clip $w$ to the
closed tangent ball of radius $D$ about zero, obtaining $\bar w$. For weights $A,a\gt0$, set
$\alpha=a/(A+a)$ and choose $x$ with $\log_{y_-}x=\alpha\bar w$. Take an output $y$ passing
the relative proximal test at $x$. Put

$$
c=\Gamma_{y_-}^x\bar w+\log_x y_- ,\quad
u=-\gamma^{-1}\log_x y ,\quad m=c-(a/\xi)u ,\quad w^+=\Gamma_x^y m+\log_y x.
$$

The new output and dual vector are $y,w^+$.
```

Clipping is the radial formula $\bar w=w$ for $\|w\|\le D$ and $\bar w=Dw/\|w\|$ otherwise.
If the space has an exponential map, $c=\log_x(\exp_{y_-}\bar w)$, as in the paper: $x$ is at
fraction $\alpha$ of the geodesic from $y_-$ to $\exp_{y_-}\bar w$. The formal run uses the
logarithmic equation and does not need a total exponential map.

```{prf:lemma} Projection onto the tangent ball
:label: lem-riemannian-acceleration-prox-tangent-projection
:nonumber:

If $\|b\|\le D$, the clipped vector satisfies
$\|\bar w-b\|^2+\|w-\bar w\|^2\le\|w-b\|^2$.
```

```{prf:proof} of [](#lem-riemannian-acceleration-prox-tangent-projection)
:nonumber:

There is nothing to show if $w=\bar w$. Otherwise $w-\bar w$ is a positive multiple of $w$,
and $\langle w,b-\bar w\rangle\le\|w\|D-\|w\|D=0$. Expanding the squared distance proves
both the inequality and the projection property.
```

```{prf:definition} A run of Algorithm 1
:label: def-riemannian-acceleration-prox-run
:nonumber:

The run starts with $x_0\in X$, its relative proximal output $y_0$ at $\Delta_0=1$, and
$w_0=0$ at $y_0$. Round $k\ge1$ uses the preceding $y_{k-1},w_{k-1}$, the weights $A_{k-1},a_k$
and tolerance $\Delta_k$ in the step above. All outputs lie in $X$; the exact proximal
points used in the test are included in the run data.
```

## Moving the potential

```{prf:lemma} The two weight inequalities
:label: lem-riemannian-acceleration-prox-weights
:enumerator: 7

With $A=A_{k-1}$ and $a=a_k$, for every $k\ge1$,

$$
\frac{3\gamma}{4}(\xi A+\xi a)\le a^2\le \frac{8\gamma}{9}(\xi A+a).
$$
```

```{prf:proof} of [](#lem-riemannian-acceleration-prox-weights)
:nonumber:

Expand the two differences. Dividing them by $\gamma^2$ gives polynomials in $k,\xi$ with
nonnegative coefficients (with denominators $100$ and $225$, respectively).
```

```{prf:definition} The Lyapunov function
:label: def-riemannian-acceleration-prox-potential
:nonumber:

In one tangent space write $E(z,b)=\tfrac12\|z-b\|^2+\tfrac{\xi-1}{2}\|z\|^2$. The potential is
$\Psi_k=A_k(f(y_k)-f(p))+E(w_k,\log_{y_k}p)$, using the dual vector before clipping.
```

```{prf:lemma} An affine lower model from an inexact proximal point
:label: lem-riemannian-acceleration-prox-affine-model
:enumerator: 8

For an exact proximal point $q$ of $x$ and any $y$, define

$$
e(b)=F_x(y)-F_x(q)-\gamma^{-1}\langle\log_x y-\log_x q,\log_x b\rangle .
$$

For every $b\in X$, with $u=-\gamma^{-1}\log_x y$,
$f(y)+\langle u,\log_x b\rangle+d(y,x)^2/(2\gamma)-e(b)\le f(b)$.
```

```{prf:proof} of [](#lem-riemannian-acceleration-prox-affine-model)
:nonumber:

The proximal optimality condition at $q$ gives the subgradient $\gamma^{-1}\log_q x$.
Add the two lower cosine inequalities along $x,q$ to move this lower bound to $T_x$:
$f(b)\ge f(q)-\gamma^{-1}\langle\log_x q,\log_x b\rangle+d(x,q)^2/\gamma$.
Substitute the definition of $e(b)$ and drop half the squared-distance term.
```

```{prf:lemma} The weighted inexact error
:label: lem-riemannian-acceleration-prox-weighted-error
:nonumber:

For a relative proximal step at $x$ with $0\lt\Delta\le1$, let $c$ satisfy
$A\log_x y_-+ac=0$. Suppose $A,a\ge0$, $\xi\ge1$, and $a^2\le(8\gamma/9)(\xi A+a)$.
Then the errors in the two lower models satisfy

$$
A e(y_-)+(a/\xi)e(p)\le
(A+a/\xi)\frac{d(y,x)^2}{18\gamma}+\Delta E(c,\log_x p).
$$
```

```{prf:proof} of [](#lem-riemannian-acceleration-prox-weighted-error)
:nonumber:

Write $g=F_x(y)-F_x(q)$. The logarithm is nonexpansive and the proximal objective has
quadratic growth, so $\|\log_x y-\log_x q\|^2\le 2\gamma g$. The relative test then also gives
$d(y,q)\le d(x,q)/4$, hence $d(x,q)^2\le2d(y,x)^2$ and
$g\le\Delta d(y,x)^2/(39\gamma)$. By the coupling identity the two linear error terms combine
into the inner product of $\log_x y-\log_x q$ with a multiple of $\log_x p-\xi c$. Use
$\|b-\xi c\|^2\le 2\xi E(c,b)$ and Young's inequality to bound this by
$a^2 g/(\Delta\gamma\xi)+\Delta E(c,\log_x p)$. Adding $(A+a/\xi)g$ and using the upper weight
inequality gives the stated bound.
```

```{prf:lemma} The two changes of base
:label: lem-riemannian-acceleration-prox-transport
:enumerator: 9

Use the notation of a step. Suppose $d(y_-,p),d(y,p)\le D$ and that the lower weight inequality
of Lemma 7 holds and $r=\xi\gamma/a\le 5/6$. For $0\le s\le1$,

$$
E(c,\log_x p)-s E(m,\log_x p)
  \le E(w,\log_{y_-}p)-s E(w^+,\log_y p).
$$
```

```{prf:proof} of [](#lem-riemannian-acceleration-prox-transport)
:nonumber:

Clipping gives $d(x,p)\le2D$ and does not increase the old energy. The exact moving-quadratic
bound at $\zeta_{2D}$ gives a credit of at least
$(\xi-\zeta_{2D})(\|\bar w\|^2-\|c\|^2)/2$ on the first change of base. Because
$\|\bar w\|=(1+a/A)\|c\|$ and $\xi-\zeta_{2D}\ge3(\xi-1)/4$, this is at least
$3(\xi-1)(a/A)\|c\|^2/4$. The inexact moving-quadratic bound on the second change of base costs
at most $(\xi-1)(r/(1-r))\|c\|^2/4$. The lower weight inequality and $r\le5/6$ give
$r/(1-r)\le3a/A$. Multiplication of the cost by $s\le1$ preserves the bound.
```

```{prf:proposition} One round of the Lyapunov inequality
:label: prop-riemannian-acceleration-prox-lyapunov
:enumerator: 3

In a run of Riemacon, for every $k\ge1$, $(1-\Delta_k)\Psi_k\le\Psi_{k-1}$.
```

```{prf:proof} of [](#prop-riemannian-acceleration-prox-lyapunov)
:nonumber:

Use the two lower models with $b=y_-$ and $b=p$, respectively. By the upper weight
inequality, the cost of the mirror step is covered by the negative squared-distance term
left after the weighted error bound. In the tangent space at $x$, this gives

$$
J\le(1+\Delta) E(c,\log_x p)-E(m,\log_x p),\qquad
J=(A+a/\xi)(f(y)-f(p))-A(f(y_-)-f(p)).
$$

Multiply **all of** this inequality by $1-\Delta$. The coefficient of the old carried energy
is now $1-\Delta^2\le1$. Apply Lemma 9 with $s=1-\Delta$, and use $f(y_-)\ge f(p)$ to drop the
factor $1-\Delta$ on the old objective term. This gives the claimed comparison. For the
paper's weights the required bound on $r$ holds: $r\le 5/64$.
```

## Accelerated rates

```{prf:lemma} The initial proximal point
:label: lem-riemannian-acceleration-prox-warm-start
:nonumber:

Let $R_0=d(x_0,p)$ and use the relative test with $\Delta_0=1$. Then
$f(y_0)-f(p)\le 20R_0^2/(39\gamma)$ and $d(y_0,p)^2\le 2R_0^2$.
```

```{prf:proof} of [](#lem-riemannian-acceleration-prox-warm-start)
:nonumber:

Quadratic growth at the exact proximal point $q_0$ gives
$d(x_0,q_0)^2+d(q_0,p)^2\le R_0^2$ and, with the relative accuracy test,
$d(y_0,q_0)^2\le d(x_0,q_0)^2/39$. The squared triangle inequality gives the distance bound.
For the objective bound, evaluate the proximal objective at the comparator $p$ and add
$d(x_0,q_0)^2/(78\gamma)$ for inexactness.
```

```{prf:theorem} The accelerated convex rate
:label: thm-riemannian-acceleration-prox-rate
:enumerator: 4

For a Riemacon run and $k\ge1$, $y_k\in X$ and

$$
f(y_k)-f(p)\le \frac{1040\,\xi^2 d(x_0,p)^2}{\gamma k^2}.
$$
```

```{prf:proof} of [](#thm-riemannian-acceleration-prox-rate)
:nonumber:

The warm start with $w_0=0$ gives $\Psi_0\le104\xi R_0^2$. The product of inverse potential
factors exactly telescopes:
$\prod_{i=1}^{k}(1-\Delta_i)^{-1}=2(k+1)/(k+2)\le2$. Thus the objective gap is at most
$2\Psi_0/A_k$, and $A_k\ge \gamma k^2/(5\xi)$.
```

For the algorithm's choice, $\xi\le 8\zeta_D-3$. Exact proximal steps also satisfy the test.

```{prf:corollary} Existence of an exact run
:label: cor-riemannian-acceleration-prox-exact-run
:nonumber:

If the space has an exponential map, $X$ is compact, and $f$ is continuous on $X$, there is a
Riemacon run from every $x_0\in X$ with all proximal steps exact. The existence statement does
not require the comparison inequalities; the rate for that run uses them as before.
```

```{prf:proof} of [](#cor-riemannian-acceleration-prox-exact-run)
:nonumber:

Every proximal objective is continuous on the nonempty compact set $X$, so it has a
minimizer there. Choose one for every center. Starting with the chosen minimizer for $x_0$
and a zero dual vector, use the exponential map for the next center and the chosen minimizer
for the next output. The mirror vector is defined by the update formula. With exact outputs,
the left side of every relative test is zero.
```

```{prf:definition} Restarting Riemacon
:label: def-riemannian-acceleration-prox-restart
:nonumber:

A restart run consists of fresh runs of Algorithm 1, each using its own relative proximal
warm start and zero dual vector. Block $j+1$ starts at the last output of block $j$, after
$m$ rounds. Write $x_{j,0}$ for block $j$'s initial center and $y_{j,m}$ for that last output.
```

```{prf:theorem} Strongly convex rate by restarting
:label: thm-riemannian-acceleration-prox-restart
:nonumber:

If $f$ is $\mu$-strongly convex along geodesics on $X$, $\mu\gt0$, use $m\ge1$ with
$\gamma\mu m^2\ge8320\xi^2$. After starting from $x_{0,0}$,

$$
d(x_{j,0},p)^2\le 4^{-j}d(x_{0,0},p)^2,\qquad
f(y_{j,m})-f(p)\le (\mu/8)4^{-j}d(x_{0,0},p)^2.
$$
```

```{prf:proof} of [](#thm-riemannian-acceleration-prox-restart)
:nonumber:

The convex rate gives a gap of at most $(\mu/8)d(x_{j,0},p)^2$ within each block. Quadratic
growth at $p$ says that the squared distance is at most $2/\mu$ times that gap. Hence the
squared distance contracts by a factor $1/4$ per restart, without assuming that $f$ is smooth.
```

```{prf:corollary} Riemacon in hyperbolic space
:label: cor-riemannian-acceleration-prox-hyperbolic
:nonumber:

On the hyperbolic space of curvature $-1/s^2$, $s\gt0$, over any real inner product space,
Theorem 4 holds for convex objectives with $\xi=4\zeta_{2D}-3$. The geometry of the space is not
an additional hypothesis.
```

The comparison hypotheses are discharged by
[Spaces of constant curvature](../constant-curvature-spaces/index.md).

## The outer ball-optimization loop

```{prf:definition} A run of ball optimization
:label: def-riemannian-acceleration-prox-ball-run
:nonumber:

For $k\lt N$, $q_k$ minimizes $f$ in the closed ball of radius $D/2$ about $x_k$. The next
center $x_{k+1}$ belongs to that ball and satisfies $f(x_{k+1})\le f(q_k)+\varepsilon'$.
```

```{prf:lemma} Exact ball minimization and distance
:label: lem-riemannian-acceleration-prox-ball-minimizer
:nonumber:

Let $q$ minimize $f$ on a closed ball centered at $c$, and let $p$ be a point with $f(p)\le f(q)$.
Suppose $f$ is strongly convex with positive modulus on a set containing the ball and $p$.
Then $d(q,p)^2+d(q,c)^2\le d(c,p)^2$.
```

```{prf:proof} of [](#lem-riemannian-acceleration-prox-ball-minimizer)
:nonumber:

A positive inner product of $\log_q c$ and $\log_q p$ would, by the upper cosine inequality,
put a short initial segment from $q$ toward $p$ inside the ball. Strong convexity and
$f(p)\le f(q)$ would make $f$ strictly smaller there, contradicting minimality. The lower
cosine inequality at $q$ now gives the squared-distance inequality.
```

```{prf:theorem} Radius and accuracy of the outer loop
:label: thm-riemannian-acceleration-prox-boosted
:nonumber:

Let $R,\mu\gt0$, $0\lt D\le2R$, $d(x_0,p)\le R$, and let $p$ minimize $f$ on the closed ball of
radius $3R$ about $p$, where $f$ is $\mu$-strongly convex. Suppose the ball solves form a run of
length $N\ge1$, with $0\le\varepsilon'\le\mu R^2/(2N^2)$. For every $n\le N$,

$$
d(x_n,p)\le R+nR/N,\qquad
f(x_n)-f(p)\le (1-D/(4R))^n(f(x_0)-f(p))+(4R/D)\varepsilon'.
$$

If $L,\varepsilon\gt0$, $f(x_0)-f(p)\le LR^2/2$, and the run also satisfies

$$
\varepsilon'\le D\varepsilon/(8R),\qquad (D/(4R))N\ge \ln(LR^2/\varepsilon),
$$

then $f(x_N)-f(p)\le\varepsilon$.
```

```{prf:proof} of [](#thm-riemannian-acceleration-prox-boosted)
:nonumber:

Up to the horizon, induction bounds each center by $2R$, so its ball lies in the $3R$ ball
of strong convexity. Exact ball minimization cannot increase the distance to $p$, and
quadratic growth limits the displacement from an exact minimizer to the approximate output
to $R/N$. This gives the radius induction. The point at fraction $D/(4R)$ of the geodesic
from the current center to $p$ belongs to the current ball. Its value bounds the next gap by
$(1-D/(4R))$ times the old gap plus $\varepsilon'$. Sum the geometric recursion and use
$1-u\le e^{-u}$ for the accuracy assertion.
```

```{prf:definition} A conservative explicit ball diameter
:label: def-riemannian-acceleration-prox-ball-diameter
:nonumber:

For the outer loop take $D=R/(1+100R^2(-\kappa_{\min}))$.
```

```{prf:lemma} The diameter meets the small-ball condition
:label: lem-riemannian-acceleration-prox-ball-diameter
:nonumber:

For $R\gt0$ and $\kappa_{\min}\le0$, this diameter satisfies $0\lt D\le2R$,
$46R(-\kappa_{\min})D\zeta_D\le1$, and $R/D\le101\zeta_R^2$.
```

Indeed $100R(-\kappa_{\min})D\le1$ and $D\le R$, so $D\sqrt{-\kappa_{\min}}\le1$ and
$\zeta_D\le2$. Also $\zeta_R\ge\max\{1,R\sqrt{-\kappa_{\min}}\}$. This conservative choice gives
a number of **ball solves** of order $1+\zeta_R^2\max\{0,\ln(LR^2/\varepsilon)\}$. The cost of the
ball solver in gradient queries is separate.

```{prf:lemma} Regularizing convex objectives
:label: lem-riemannian-acceleration-prox-regularized-convexity
:nonumber:

When $f$ is geodesically convex on a set, $F(v)=f(v)+(\nu/2)d(c,v)^2$ is strongly geodesically
convex on the same set with modulus $\nu\ge0$ under the lower cosine inequality for
$\kappa_{\max}\le0$.
```

```{prf:lemma} The regularization bias
:label: lem-riemannian-acceleration-prox-regularized-accuracy
:nonumber:

Let $\nu\gt0$. If $p$ minimizes $f$ on a set, $q$ minimizes $F$ there and $d(c,p)\le R$, then
$d(c,q)\le R$. Any $y$ with $F(y)\le F(q)+\varepsilon'$ satisfies
$f(y)-f(p)\le \varepsilon'+\nu R^2/2$.
```

These inequalities follow from strong convexity of the squared distance and comparison of
the two objectives at their respective minimizers. In particular, with $R\gt0$, choosing
$\nu=\varepsilon/R^2$ and solving the regularized problem to accuracy $\varepsilon/2$ yields
accuracy $\varepsilon$ for $f$. An application of the outer-loop theorem to $F$ uses the
working ball around its own minimizer.

## Gradient methods for the subproblems

The appendix of the paper analyzes gradient methods for smooth problems on a geodesically
convex set $X$. They need a *metric projection* onto $X$ (a closest point of $X$) and, for the
last method, a minimizer over $X$ of the smoothness model
$y\mapsto\langle\nabla f(x),\log_xy\rangle+\tfrac L2d(x,y)^2$. Both are taken as points with
their defining properties; their existence and computation are not formalized. Here $f$ is
*$L$-smooth* and *$\mu$-strongly convex* on a set if
$f(x)+\langle\nabla f(x),\log_xy\rangle+\tfrac\mu2d(x,y)^2\le f(y)\le
f(x)+\langle\nabla f(x),\log_xy\rangle+\tfrac L2d(x,y)^2$ for its points $x,y$, as in the
[core](../riemannian-optimization-core/index.md).

```{prf:proposition} The projection onto a ball
:label: prop-riemannian-acceleration-prox-ball-projection
:nonumber:

Let $0\le r\lt d(x,y)$. The point at distance $r$ from $x$ on the geodesic from $x$ to $y$ is
a metric projection of $y$ onto the closed ball of radius $r$ around $x$.
```

This is Proposition 14. In a geodesic space of the core it needs no assumption on the
curvature, since the point has distance $d(x,y)-r$ from $y$ and every point of the ball has
at least this distance.

Metric-projected gradient descent takes the step $\tilde x_{t+1}=\exp_{x_t}(-\eta\nabla f(x_t))$
and projects it onto $X$.

```{prf:proposition} Metric-projected gradient descent
:label: prop-riemannian-acceleration-prox-projected-gd
:nonumber:

Let the space satisfy the upper cosine inequality for $\kappa_{\min}$ and the lower one for
$\kappa_{\max}\le0$, let $X$ be geodesically convex, $\zeta_D\lt2$, $L\gt0$ and
$\eta=(2-\zeta_D)/L$. Let $x^\ast\in X$ with $d(x_t,x^\ast)\le D$, let
$\log_{x_t}\tilde x_{t+1}=-\eta\nabla f(x_t)$ with $f(x^\ast)\le f(\tilde x_{t+1})$, let the
smoothness inequality hold from $x_t$ to $\tilde x_{t+1}$ and the strong convexity inequality
from $x_t$ to $x^\ast$, and let $x_{t+1}$ be a metric projection of $\tilde x_{t+1}$ onto $X$.
Then
$d(x_{t+1},x^\ast)^2\le\bigl(1-\mu(2-\zeta_D)/L\bigr)\,d(x_t,x^\ast)^2$.
```

```{prf:proposition} The printed rate of Proposition 15 fails
:label: prop-riemannian-acceleration-prox-projected-gd-printed
:nonumber:

On the real line, $f(x)=x^2/2$ with gradient $x$ is $1$-smooth and $1$-strongly convex,
$\zeta_2=1$ in curvature $0$, and the ball of radius $1$ around $1$ contains the minimizer $0$.
The step with $\eta=(2-\zeta_2)/1$ goes from $1$ to $0$, its own projection, and
$d(0,0)^2\le(1-2\cdot1\cdot(2-\zeta_2)/1)\,d(1,0)^2$ is false.
```

The corrected proposition is Proposition 15 with the factor its proof gives. Its hypotheses
are the two inequalities that the proof uses, at the points where it uses them. In the paper
they follow from smoothness and strong convexity on the ball of radius $2D$ around $x^\ast$.

```{prf:theorem} Gradient descent with step $1/L$
:label: thm-riemannian-acceleration-prox-gd-sublinear
:nonumber:

Let $L\gt0$, $R\ge0$ and $N\ge1$. If $\log_{x_t}x_{t+1}=-\tfrac1L\nabla f(x_t)$ and the smoothness
inequality holds from $x_t$ to $x_{t+1}$, $f$ is convex from $x_t$ towards $x^\ast$ and
$d(x_t,x^\ast)\le R$ for $t\lt N$, and $f(x^\ast)\le f(x_t)$ for $t\le N$, then
$f(x_N)-f(x^\ast)\le 2LR^2/N$.
```

This is Theorem 16 with the explicit constant $2$, and it holds in every geodesic space of
the core. The method of Proposition 17 minimizes the smoothness model over $X$.

```{prf:proposition} Minimizing the smoothness model
:label: prop-riemannian-acceleration-prox-model-step
:nonumber:

Let $X$ be geodesically convex and $f$ be $L$-smooth and $\mu$-strongly convex on $X$, where
$0\le\mu\le L$ and $L\gt0$. If $x\in X$ and $x'\in X$ minimizes
$\langle\nabla f(x),\log_xy\rangle+\tfrac L2d(x,y)^2$ over $y\in X$, then
$f(x')-f(x^\ast)\le(1-\mu/L)\bigl(f(x)-f(x^\ast)\bigr)$ for every $x^\ast\in X$.
```

The model at $x'$ is at most the model at the point $\gamma(\mu/L)$ of the geodesic from $x$ to
$x^\ast$, where it equals $\tfrac\mu L\langle\nabla f(x),\log_xx^\ast\rangle+
\tfrac{\mu^2}{2L}d(x,x^\ast)^2$. Strong convexity bounds this by
$\tfrac\mu L\bigl(f(x^\ast)-f(x)\bigr)$, and smoothness from $x$ to $x'$ finishes the proof.

```{prf:lemma} The warm start
:label: lem-riemannian-acceleration-prox-subroutine-warm-start
:nonumber:

Let the space satisfy the upper cosine inequality for $\kappa_{\min}$ and the lower one for
$\kappa_{\max}\le0$, let $X$ be geodesically convex and let $h$ be convex and $L'$-smooth on
$X$. Let $x'$ be a metric projection of $x$ onto $X$, $\log_{x'}x^+=-\nabla h(x')/L'$ and $p_0$ a
metric projection of $x^+$ onto $X$. For every $p\in X$, with $D'=d(x',x^+)$,
$h(p_0)-h(p)\le\tfrac{\zeta_{D'}L'}2\,d(x',p)^2$ and $d(x',p)\le d(x,p)$.
```

The proof uses convexity and smoothness of $h$ only at the projection $x'$. This is Remark 19,
with the distance to $x'$ in the upper bound.

```{prf:lemma} Remark 19: star convexity and star smoothness suffice
:label: lem-riemannian-acceleration-prox-star-warm-start
:nonumber:

The warm start holds if convexity and smoothness of $h$ on $X$ are replaced by the two bounds at
$x'$: for every $p\in X$,
$$
 h(x')+\langle\nabla h(x'),\log_{x'}p\rangle\le h(p)\le
 h(x')+\langle\nabla h(x'),\log_{x'}p\rangle+\tfrac{L'}2\,d(x',p)^2 .
$$
```

So the warm start applies, for instance, to the linear and quadratic models of $h$ at $x'$,
which satisfy both bounds. The printed remark has $d(x,p)$ in the upper bound, which is too
weak.

```{prf:proposition} The printed upper bound does not suffice
:label: prop-riemannian-acceleration-prox-star-warm-start-printed
:nonumber:

On $X=[0,1]\subseteq\mathbb R$ let $x=2$, so $x'=1$, let $h(p)=(p-1)+\tfrac32(p-1)^2$ with
$\nabla h(p)=1+3(p-1)$, and $L'=1$. For every $p\in X$,
$h(x')+\nabla h(x')\,(p-x')\le h(p)\le h(x')+\nabla h(x')\,(p-x')+\tfrac12d(x,p)^2$. The step
goes to $x^+=0$, which is its own projection $p_0$, and $h(p_0)-h(x')=\tfrac12$, whereas the
conclusion of the warm start at $p=x'$ would be $h(p_0)-h(x')\le C\,d(x',x')^2=0$ for some $C$.
```

```{prf:proposition} Warm start and model steps
:label: prop-riemannian-acceleration-prox-subroutine
:nonumber:

Under the hypotheses of the warm start, let $h$ also be $\mu'$-strongly convex on $X$ with
$0\le\mu'\le L'$, start at $p_0$ and let each $p_{k+1}\in X$ minimize the smoothness model of
$h$ at $p_k$ over $X$. For every $y^\ast\in X$ and $n\ge0$,
$h(p_n)-h(y^\ast)\le(1-\mu'/L')^n\,\tfrac{\zeta_{D'}L'}2\,d(x,y^\ast)^2$.
```

For the proximal subproblems of Riemacon this is Remark 20 and Algorithm 3, with
$\lambda=\zeta_{2D}/L$. Then $h(y)=f(y)+d(y,x_k)^2/(2\lambda)$ is $2L$-smooth and
$(L/\zeta_{2D})$-strongly convex on $X$, by the comparison inequalities for the squared distance.
After the warm start the number of steps can be computed.

```{prf:theorem} The proximal subproblem
:label: thm-riemannian-acceleration-prox-prox-subroutine
:nonumber:

Let the space satisfy the upper cosine inequality for $\kappa_{\min}$ and the lower one for
$\kappa_{\max}\le0$, let $X$ be geodesically convex and contained in the closed ball of
radius $2D$ around $x_k$, and let $f$ be convex and $L$-smooth on $X$, $L\gt0$. Run the warm
start and the model steps for $h(y)=f(y)+\tfrac{L}{\zeta_{2D}}\cdot\tfrac12d(y,x_k)^2$ with
$L'=2L$. For every $c\gt0$ and $y^\ast\in X$, if $n\ge2\zeta_{2D}\log(\zeta_{D'}L/c)$, then
$h(p_n)-h(y^\ast)\le c\,d(x_k,y^\ast)^2$.
```

With $c=\Delta_kL/(78\zeta_{2D})$, the accuracy $\Delta_kd(x_k,y_k^\ast)^2/(78\lambda)$ of
Remark 20 takes $O(\zeta_{2D}\log(\zeta_{2D}\zeta_{D'}/\Delta_k))$ steps, each with one gradient
of $f$, one logarithm and one minimization of the model over $X$.

:::{admonition} Stronger than the paper
:class: tip

- **Proposition 3 and Theorem 4.** The Lyapunov inequality and both rates hold for every
  $\xi\ge4\zeta_{2D}-3$, where Algorithm 1 fixes equality. Given a run and a minimizer, the
  bounds do not require compactness. The convex rate gives the explicit bound
  $1040\xi^2R_0^2/(\gamma k^2)$, and the restarted rate gives a budget and a gap estimate for every
  block, in place of the $O$-notation of Theorem 4
  ([](#prop-riemannian-acceleration-prox-lyapunov), [](#thm-riemannian-acceleration-prox-rate),
  [](#thm-riemannian-acceleration-prox-restart)).
- **Lemma 8.** The first affine lower bound holds for any candidate $y$ in the ambient
  space, whereas the paper states it for $y\in X$. The weighted error bound permits any
  nonnegative weights satisfying the coupling identity and the upper weight inequality. Actual
  Riemacon outputs still have to belong to $X$
  ([](#lem-riemannian-acceleration-prox-affine-model),
  [](#lem-riemannian-acceleration-prox-weighted-error)).
- **Proposition 11 and the outer loop.** Exact ball minimization gives the squared-distance
  inequality for any comparator $p$ in the region of strong convexity with $f(p)\le f(q)$,
  not just an unconstrained minimizer
  ([](#lem-riemannian-acceleration-prox-ball-minimizer)). Given accurate ball solves, the
  outer-loop theorem needs only a minimizer on the working ball and keeps the bound
  $R+nR/N$ for each center, rather than rounding it to $2R$
  ([](#thm-riemannian-acceleration-prox-boosted)).
- **Proposition 17.** The factor is $1-\mu/L$ instead of $1-\mu/(2L)$, for every comparison
  point in $X$, with smoothness and strong convexity on $X$ only
  ([](#prop-riemannian-acceleration-prox-model-step)).
- **Remark 20.** The number of steps of Algorithm 3 for the relative accuracy
  $c\,d(x_k,y^\ast)^2$ is explicit, $2\zeta_{2D}\log(\zeta_{D'}L/c)$, and computable after the warm
  start ([](#thm-riemannian-acceleration-prox-prox-subroutine)).
:::

:::{note}
**Differences from the paper.**

- *The setting.* The paper works on finite-dimensional Hadamard manifolds. Here a geodesic
  space satisfies the core's two cosine inequalities and Hessian bound with
  $\kappa_{\max}\le0$. The convex rate is also stated on hyperbolic space, where these
  hypotheses are proved ([](#cor-riemannian-acceleration-prox-hyperbolic)).
- *The run.* The proximal parameter is $\gamma$ instead of $\lambda$. The coupling is a
  logarithm equation rather than an application of the exponential map. The exact proximal
  points in the relative test are witnesses, not evaluations made by the algorithm.
  An exponential map, compactness and continuity suffice for a separate existence result
  for exact runs ([](#cor-riemannian-acceleration-prox-exact-run)).
- *Boosted Riemacon.* The theorem takes accurate ball solves as hypotheses and counts
  outer rounds, not gradient calls. It gives a conservative explicit diameter satisfying
  the paper's small-ball condition ([](#lem-riemannian-acceleration-prox-ball-diameter)).
  The regularization reduction checks the bias separately; applying the outer-loop theorem
  to the regularized objective uses the working-ball assumptions around its own minimizer.
- *The subproblem methods.* Metric projections and minimizers of the smoothness model are
  hypotheses on the given points, not computed. Proposition 15 and the warm start assume
  $\kappa_{\max}\le0$, which the projection steps need. Proposition 15 assumes the smoothness
  and strong convexity inequalities only at the points where they are used.
:::

## Coverage

Covered: Algorithm 1 as a run relation, Lemmas 7–9, Proposition 3, and Theorem 4 for both
convex and strongly convex objectives, including existence of exact runs and the convex
rate on hyperbolic space. For Algorithm 2: Proposition 11, the radius and accuracy of
Theorem 6 under the ball-solve hypotheses, and the regularization reduction. The exact and
inexact moving-quadratic estimates used for Lemma 9 are in the
[core](../riemannian-optimization-core/index.md).

From the appendix on gradient methods: Propositions 14 and 17, Proposition 15 with the
corrected rate, Theorem 16, Lemma 18, Remark 19 on star convexity in corrected form, and
Remark 20 with Algorithm 3 for the proximal subproblems.

Not covered: the tangent pullback theorem and the gradient-oracle cost of implementing the
ball solves with it, and Remark 21 on implementing the minimization of the smoothness model.

## The formal statements at a glance

```{literalinclude} ../../lean/Lemmata/RiemannianAcceleration/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/riemannian-acceleration-prox.md
```

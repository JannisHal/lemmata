---
title: "Implicit Riemannian optimism with applications to min-max problems [formalization]"
numbering:
  headings: false
---

```{include} ../_generated/provenance/riemannian-implicit-optimism.md
```

:::{note}
This entry formalizes results of the paper *Implicit Riemannian Optimism with Applications to
Min-Max Problems* by Christophe Roux, David Martínez-Rubio and Sebastian Pokutta
[@roux2025implicit]. For the online method RIOD it covers Theorem 1 (its regret against a
fixed comparator) and Theorem 7 (its dynamic regret, for strongly convex losses), both with the
precision of Algorithm 1 for the inexact updates. For the min-max method RIODA it covers
Lemma 8 (the reduction to online learning), Theorem 3 (the rates on constrained problems, for
convex-concave and for strongly convex-concave functions, with the precision of Algorithm 2
in a corrected form), and Proposition 9 and Theorem 5 (problems without constraints, with
the proximal problems taken over the sets where the hypotheses hold). Given runs of the
composite method (Corollaries 2, 4 and 6) or projected gradient (Corollaries 2 and 4), it
proves stopping rules that need neither a global gradient bound nor the distance to the
saddle point. For the plain gradient alternative in Corollary 6 it constructs
the entire run from partial gradients, bounds its query count and gives a stopping test for
the full gap in the strongly convex-concave case. The distinction between local and global
proximal problems matters even when all minima exist. For exact updates the entry also proves
bounds with better constants. It builds on
[Riemannian optimization: the core](../riemannian-optimization-core/index.md). The Hadamard
manifolds of the paper are replaced by geodesic spaces that satisfy the comparison
inequalities for an upper curvature bound that is nonpositive; for hyperbolic spaces these
inequalities are proved in [Spaces of constant curvature](../constant-curvature-spaces/index.md),
and Theorems 3 and 5 are also stated for them without a hypothesis on the geometry. The
composite method is taken from
[Convergence and trade-offs in Riemannian gradient descent and Riemannian proximal point](../riemannian-gd-proximal-point/index.md).
Numbers refer to the arXiv version.
:::

:::{admonition} Errata
:class: warning

**Proof of Theorem 3, convex-concave functions.** Let
$A_t = d(x_t, x^\ast)^2 + d(y_t, y^\ast)^2$, so that $A_1 \le R^2$ in the numbering of the
paper. The proof sums its display (25) and bounds $\sum_t \Delta_t A_{t+1}$ by its display
(26), $A_{t+1} \le 2 A_1 + \epsilon\eta/2$, and by $\sum_t \Delta_t \le 1$. With the first term
$\tfrac{R^2}{2\eta T}$ this gives $\tfrac{R^2 + 2 A_1}{2 \eta T}$, which is
$\tfrac{3 R^2}{2\eta T}$ when one of the two initial distances is zero, and not the
$\tfrac{R^2}{\eta T}$ of the paper. The stated bound holds: by the product formula of
Proposition 10, $A_{t+1}$ is at most $\tfrac{2(t+1)}{t+2} A_1$ plus a term in $\epsilon$, and
$\sum_t \Delta_t \tfrac{2(t+1)}{t+2} = \sum_t \tfrac{2}{(t+1)(t+2)} \le 1$. This is how the
theorem is formalized ([](#thm-riemannian-implicit-optimism-rioda-convex)).

**Proof of Theorem 3, strongly convex-concave functions.** The proof shows
$A_{t+1} \le e^{-t\mu/(17L)} R^2 + \tfrac{\epsilon}{4L}$ and concludes
$A_T \le \tfrac{\epsilon}{2L}$ for
$T = \lceil \tfrac{17 L}{\mu} \log \tfrac{4 L R^2}{\epsilon} \rceil$. For $A_T$ the exponent
is $T - 1$, so this conclusion needs one more round. The last step then drops the term
$(E_x + E_y) \Delta_T/2 = \epsilon \Delta_T/4$ of display (25), which is positive. The number
of rounds of the theorem is nevertheless right: the error of round $t$ in the recursion is at
most $\tfrac{\epsilon\eta}{2} \Delta_t$, so the errors sum to at most $\tfrac{\epsilon}{8L}$
instead of $\tfrac{\epsilon}{4L}$, and this leaves room for both corrections. This is how the
theorem is formalized ([](#thm-riemannian-implicit-optimism-rioda-strongly-convex)).

**Theorem 5.** The theorem assumes that $f$ is g-convex, g-concave and $L$-smooth in
$Z = \bar B(x^\ast, 8R) \times \bar B(y^\ast, 8R)$, and the exact solutions of Algorithm 2 for
unconstrained problems are minimizers and maximizers over the whole manifolds. These
hypotheses do not restrict $f(\cdot, y)$ outside the ball for $y \ne y^\ast$, so such
minimizers need not exist and need not lie in $Z$. For example, on $M = N = \mathbb{R}$ with an
initial point $(x_1, y_1)$, $y_1 \ne 0$, and $R = |x_1| + |y_1|$, let
$\psi(x) = (|x| - 8R)^4$ for $|x| \gt 8R$ and $\psi(x) = 0$ otherwise. The function
$f(x, y) = x y - \psi(x)\, y^2$ equals $x y$ on $Z$, so it satisfies the hypotheses with $L = 1$
and the saddle point $(0, 0)$, and $f(\cdot, y_1) + \tfrac{1}{2\eta} (\cdot - x_1)^2$ is
unbounded below ([](#prop-riemannian-implicit-optimism-exterior-failure) for $(0,1)$).
The proof adds the balls as constraints. An interior solution of the restricted problem
need not solve the whole-space problem.

**Theorem 5, even with attainment.** A second example is the unit strongly convex-concave
quadratic on the prescribed square, with a perturbation supported in $9\le x\le11$.
From $(0,1)$ there is an infinite exact run over the whole lines, yet **every** admissible
first play has $\tilde x_0>9$ and saddle-comparison gap greater than $32$. This contradicts
both confinement and the stated accuracy at one-round targets, not just an intermediate
estimate ([](#thm-riemannian-implicit-optimism-trap-run),
[](#thm-riemannian-implicit-optimism-trap-failure)). The repairs are to require the
properties on the whole spaces, to take proximal points over the regularity sets, or to
use the [local gradient algorithm](#rioda-plain) which never queries outside them. On the
same example its first gap is at most $16/17$ ([](#cor-riemannian-implicit-optimism-trap-repair)).

**Theorem 5, strongly convex-concave functions.** The proof shows
$A_{t+1} \le e^{-t\mu/(17L)} R^2$ and concludes $A_T \le \tfrac{\epsilon}{2L}$ for
$T = \tfrac{17 L}{\mu} \log \tfrac{2 L R^2}{\epsilon}$. For $A_T$ the exponent is $T - 1$, so
this gives $A_T \le e^{\mu/(17L)} \tfrac{\epsilon}{2L}$: the argument is one round short.
On the repaired domain a sharper estimate on the **played** pair closes the gap for every
$\epsilon>0$. After $N\ge1$ completed rounds the gap is at most
$L A_0(1+\mu/(16L))^{-N}$, so even the factor $2$ inside the logarithm is unnecessary
([](#thm-riemannian-implicit-optimism-strong-horizon)). A nonpositive logarithm is not an
instruction to return a played pair before playing a round.

**Proof of Theorem 5.** Step ② of display (35) bounds $109\, d(x_t, \tilde x_t^\ast)^2$ by
$2385\, R^2$. With display (33), which gives $d(x_t, \tilde x_t^\ast)^2 \le 22 A_t$, this needs
$A_t \le R^2$, up to rounding. The induction hypothesis
$d(x_t, x^\ast) + d(y_t, y^\ast) \le 2R$ gives $A_t \le 4 R^2$, and for convex-concave functions
display (37) gives $A_t \le 2 R^2$, so for these the constant of the display is too small by a
factor of $2$. In the same display $4 + \tfrac{289}{16}$ is rounded down to $22$. With the
corrected constants the conclusion $\max\{C_t^x, C_t^y\} + 5 \bar\epsilon_t \le \tfrac18$ still
holds for the precision of Algorithm 2 as printed; this is a computation and is not
formalized. Here the distance is bounded by
$d(x_t, \tilde x_t^\ast)^2 \le d(x_t, x^\ast)^2 + \tfrac1{16} d(y_t, y^\ast)^2 \le 2 R^2$
([](#prop-riemannian-implicit-optimism-rioda-distances)), and the constants are at most
$\tfrac14$, which is enough
([](#lem-riemannian-implicit-optimism-rioda-unconstrained-precision)). For convex-concave functions the
last chain of the proof has the middle term $\tfrac{A_1}{\eta T}$ where
$\tfrac{3 A_1}{2 \eta T}$ is meant; the final $\tfrac{6 L R^2}{T}$ agrees with the latter. For
strongly convex-concave functions the contraction of one round is printed with the factor
$e^{-t\mu/(17L)}$; it is $e^{-\mu/(17L)}$.

**Corollary 6.** The corollary says that the points of the composite method stay in
$\bar B(x^\ast, 8R) \times \bar B(y^\ast, 8R)$. Its proof bounds the points of the runs for
the losses by $d(x_t^\tau, x^\ast) \le (\tfrac{57}{16} + \tfrac{41}{8}) R$, which is
$\tfrac{139}{16} R$ and more than $8R$. The claim holds: all points of the composite method are
within $5R$ of the saddle point
([](#cor-riemannian-implicit-optimism-rioda-composite-iterates)).

**Proof of Corollary 6, the precision without $R$.** The precision that adapts to the
distance is given as

$$
\varepsilon_t = L \min\Bigl\{ \frac18 ,\; \bigl( \Delta_t^{-1} ( 32
  + 327\, d(x_t, \tilde x_t^\tau)^2\, |\kappa_{\min}| ) \bigr)^{-1} \Bigr\} ,
$$

and it is said to ensure $C_t^x + 5 \bar\epsilon_t \le \tfrac18$. This does not hold in
general: for $\kappa_{\min} = 0$ and $\Delta_t = \tfrac14$ it gives
$\bar\epsilon_t = \tfrac{1}{256}$, and for an exact played point
$C_t^x = \tfrac{1}{252} (\tfrac{19}{2} + 4 \cdot 20) = 179/504$
([](#prop-riemannian-implicit-optimism-precision-tests)). Compared with the precision of Algorithm 2 a factor of
$16$ is missing in the denominator. The stopping rule $2^{-\tau} \le \varepsilon_t$ lacks the
factor $L$ on its left side, and for $\mu \gt 0$ it is printed with $4L/\mu$ where
$\mu/(16L)$ is meant. The bound $2^{-\tau} L\, d(x_t, \tilde x_t^\ast)^2$ for the gap, which
the proof takes from display (39), does not follow from that display, because
$e^{-1/2} \gt \tfrac12$; it follows from Corollaries 23 and 24
([](#prop-riemannian-implicit-optimism-composite-prox-rate)). Formalized here: the stopping
rule with the precision of Algorithm 2 and the distance to the played point in the place of
$R$ ([](#thm-riemannian-implicit-optimism-rioda-unconstrained-composite)).

**Proof of Corollary 6, the criterion with the gradient.** Step ③ of display (49) reads
$d(x_t, \tilde x_t)^2 \le 2 (1 + \eta\varepsilon_t)\, d(x_t, \tilde x_t^\ast)^2$. The factor
is $2 (1 + 2\eta\varepsilon_t)$, and with it the last display of the proof is an equality, so
the criterion holds as stated
([](#lem-riemannian-implicit-optimism-prox-gradient-criterion)).

**Proof of Theorem 7.** The theorem is stated for every $\eta \gt 0$ and every $\mu \ge 0$. The proof
bounds the term $-\tfrac{\mu}{2} d(x_{t+1}^\ast, u_t)^2$ by
$-\tfrac{\mu}{4} d(x_{t+1}, u_t)^2 + \tfrac{\mu}{2} \bar\epsilon_t\, d(x_t, x_{t+1}^\ast)^2$ and
then counts the last term as $\tfrac{1}{2\eta} \bar\epsilon_t\, d(x_t, x_{t+1}^\ast)^2$, in the
coefficient $\bar\epsilon_t (2 + \Delta_t^{-1})$ of its display (13). This needs
$\mu \eta \le 1$, which is not among the hypotheses. It holds for $\mu = 0$, so Theorem 1 is
not affected. This is a proof gap, not a counterexample to the theorem. Retaining the
modulus $\mu+1/\eta$ rather than $1/\eta$ in the loss-proximal error estimate proves the
bound for **every** $\eta>0$, with $5\mu/12$ instead of $\mu/4$
([](#thm-riemannian-implicit-optimism-dynamic-sharp)).

**Proof of Theorem 7, display (16).** The coefficient of $d(x_{t+1}, u_t)^2$ is printed as
$\Delta_t^{-1} - 1 - \mu\eta/2$. It is $\Delta_t - 1 - \mu\eta/2$, as in display (13) and in
Lemma 8.

**Proof of Theorem 7, the last step.** With
$v = \nabla \ell_t(\tilde x_t) - \nabla \tilde\ell_t(\tilde x_t)$, the term
$\langle v, -\operatorname{Log}_{\tilde x_t}(x_{t+1}) \rangle$ is bounded by

$$
\eta \|v\|^2 + \frac{1}{4\eta}\, d(\tilde x_t, x_{t+1})^2 , \qquad
d(\tilde x_t, x_{t+1})^2 \le 2\, d(\tilde x_t, \tilde x_t^\ast)^2
  + 2\, d(\tilde x_t^\ast, x_{t+1})^2 .
$$

This adds $1$ to the coefficient $C_t - \tfrac34$ of
$\tfrac{1}{2\eta} d(\tilde x_t^\ast, x_{t+1})^2$, which gives $C_t + \tfrac14$ and not the
$C_t - \tfrac14$ of the paper, so the term cannot be dropped. The conclusion holds under the
same condition $C_t + \bar\epsilon_t \le \tfrac14$ with a finer splitting,

$$
d(\tilde x_t, x_{t+1})^2 \le (1 + 2\bar\epsilon_t)\, d(\tilde x_t^\ast, x_{t+1})^2
  + \bigl( \bar\epsilon_t + \tfrac12 \bigr)\, d(x_t, \tilde x_t^\ast)^2 ,
$$

which follows from
$d(\tilde x_t, \tilde x_t^\ast)^2 \le \bar\epsilon_t\, d(x_t, \tilde x_t^\ast)^2$. In the same
display of the paper $\bar\epsilon_t\, d(\tilde x_t, \tilde x_t^\ast)^2$ stands for
$\bar\epsilon_t\, d(x_t, \tilde x_t^\ast)^2$. This is how the step is formalized
([](#lem-riemannian-implicit-optimism-step)).

**Algorithm 2.** For constrained problems the precision is printed as

$$
\varepsilon_t = L \min\Bigl\{ \frac18 ,\; \Bigl( (t + 1)^2 \Bigl( 40 + \frac{G^2}{L}
  \Bigl( \frac{\epsilon}{6} + \frac{12\, |\kappa_{\min}|}{L} \Bigr) \Bigr) \Bigr)^{-1} \Bigr\}
$$

for $\mu = 0$, and with $\max\{(t + 1)^2, 16 L/\mu\}$ and $\epsilon/4$ for $\mu \gt 0$. The
proof of Theorem 3 sets $E_x = E_y = \epsilon/6$, respectively $\epsilon/4$, and the constants
$C_t^x$, $C_t^y$ of Lemma 8 contain $E_x^{-1}$ and $E_y^{-1}$. So $6/\epsilon$ and $4/\epsilon$
have to stand in the place of $\epsilon/6$ and $\epsilon/4$. With the printed values the claim
$\max\{C_t^x, C_t^y\} + 5 \bar\epsilon_t \le \tfrac14$ of the proof does not hold in general:
for $L = G = 1$, $\kappa_{\min} = 0$, $\epsilon = \tfrac{1}{100}$ and a gradient of norm $1$,
the printed precision of the first round gives $C_t^x \approx 3.88$
([](#prop-riemannian-implicit-optimism-precision-tests)). The repair uses $E^{-1}$
([](#def-riemannian-implicit-optimism-rioda-precision)), for which both constants are at most
$\tfrac14$ ([](#lem-riemannian-implicit-optimism-rioda-precision)). In the same algorithm, the
last of the exact solutions is $y_{t+1}^\ast = \arg\max_{y \in Y} H_t(\tilde x_t, y)$; it is
printed as $x_{t+1}^\ast = \arg\min_{x \in X} H_t(\tilde x_t, y)$. In the proof of Theorem 3
the display of $C_t^x$ and $C_t^y$ has a second division by $\Delta_t$; the constants are
those of Lemma 8.

**Proof of Proposition 9.** The second chain of the proof bounds
$d(\tilde x_t, x^\ast) + d(\tilde y_t, y^\ast)$, the distances of the played points, by
$\tfrac94 (d(x_t, x^\ast) + d(y_t, y^\ast))$. This is the first bound of the proposition, which
is about the exact proximal points $\tilde x_t^\ast$ and $\tilde y_t^\ast$. For the played
points the proof of Theorem 5 has the constant $\tfrac72$ (display (29)), which gives
$\tfrac{23}{8}$ and not $\tfrac{41}{16}$ in the second bound of the proposition. The second
bound holds, with the constant $\tfrac{33}{16}$, when the relative precision of the played
points is at most $\tfrac1{16}$, as it is in Theorem 5
([](#prop-riemannian-implicit-optimism-rioda-distances)).

**Proof of Proposition 22.** The value of $\alpha$ that minimizes the expression is
$\min\{1, \mu/(2L)\}$; it is printed as $\max\{1, \mu/2L\}$. The number of iterations that the
contraction factor gives is $T \ge \max\{\tfrac{4L}{\mu}, 2\} \log(\cdot)$; it is printed as
$\max\{\tfrac{L}{4\mu}, 2\} \log(\cdot)$.

**Corollary 24.** The corollary assumes the properties of $f$ and $g$ in the ball
$X = \bar B(x^\ast, (1 + c)\, d(x, x^\ast))$ and takes the step $x^+$ as the minimizer over the
whole manifold. As in Theorem 5, the hypotheses do not restrict $g$ outside the ball. On
$M = \mathbb{R}$ let $f = 0$, $L = \mu = 1$, $x = 1$, $c = \tfrac{1}{10}$, and let
$g(y) = \tfrac12 y^2$ for $|y| \le \tfrac{11}{10}$, $g(y) = \tfrac{1}{100}$ for
$|y| \ge \tfrac65$, and $g$ linear in between. Then $x^\ast = 0$, the hypotheses hold, and
$x^+ = \tfrac65$, so $d(x^+, x^\ast)^2 = \tfrac{36}{25}$ exceeds
$\tfrac{L}{\mu} d(x, x^\ast)^2 = 1$. The whole-line step is unique, while the restricted
model has a minimizer at $1/2$ ([](#prop-riemannian-implicit-optimism-composite-escape)).
The corrected statement takes the step over $X$
([](#cor-riemannian-implicit-optimism-composite-nonexpansive)), which is how the proof of the
corollary argues and how it is used.
:::

In online learning a learner plays a point $\tilde x_t$ in every round $t$ and then sees a loss
function $\ell_t$; its *regret* against a comparator $u$ is
$\sum_t (\ell_t(\tilde x_t) - \ell_t(u))$. An *optimistic* method has, before it plays, a hint
function $\tilde\ell_t$ that is meant to predict $\ell_t$, and its regret is small when the
hints are good: it is bounded in terms of
$\|\nabla \ell_t(\tilde x_t) - \nabla \tilde\ell_t(\tilde x_t)\|^2$. On a manifold a
linearization of a geodesically convex function is not geodesically convex, so the method of
the paper is *implicit*: it does not linearize, and every update is a proximal step for a whole
function. Its regret bound has no constant that depends on the curvature. The second half of
the paper applies the method to both players of a min-max problem; the hint of each player is
the function with the secondary point of the other player, in the place of the point that the
other player is about to play.

Throughout, $M$ is a geodesic space in the sense of the core, with the logarithm $\log_x y$,
the distance $d$ and the transport $\Gamma_x^y$. It satisfies the upper cosine inequality for a
lower curvature bound $\kappa_{\min} \le 0$ and the lower cosine inequality for an upper
curvature bound $\kappa_{\max} \le 0$; the results on inexact updates also use the Hessian
bound. The set $X \subseteq M$ is geodesically convex, and $\eta \gt 0$. A loss $\ell$ comes
with a field $g$ of tangent vectors, its gradient, and a hint $\tilde\ell$ with a field
$\tilde g$; convexity and smoothness are the first-order inequalities of the core. A
*proximal point* of $x$ over $X$ for a function $f$ is a minimizer over $X$ of
$y \mapsto f(y) + \tfrac{1}{2\eta} d(y, x)^2$.

## The method

RIOD keeps a secondary point $x_t$, which the hints do not influence. In round $t$ it plays an
approximate proximal point $\tilde x_t$ of $x_t$ for the hint $\tilde\ell_t$. After it has seen
the loss $\ell_t$, it moves the secondary point to an approximate proximal point $x_{t+1}$ of
$x_t$ for $\ell_t$.

```{prf:definition} A step of RIOD
:label: def-riemannian-implicit-optimism-step
:nonumber:

Let $\ell$ be a loss, $\tilde\ell$ a hint, $\eta \gt 0$ and $\varepsilon \ge 0$. A *step of
RIOD* from $x$ consists of proximal points $\tilde x^\ast$ and $x^{+\ast}$ of $x$ over $X$ for
$\tilde\ell$ and for $\ell$, and of points $\tilde x, x^+ \in X$ with

$$
\begin{aligned}
\tilde\ell(\tilde x) + \tfrac{1}{2\eta} d(\tilde x, x)^2
  & \le \tilde\ell(\tilde x^\ast) + \tfrac{1}{2\eta} d(\tilde x^\ast, x)^2
    + \varepsilon\, d(x, \tilde x^\ast)^2 , \\
\ell(x^+) + \tfrac{1}{2\eta} d(x^+, x)^2
  & \le \ell(x^{+\ast}) + \tfrac{1}{2\eta} d(x^{+\ast}, x)^2
    + \varepsilon\, d(x, x^{+\ast})^2 .
\end{aligned}
$$

The point $\tilde x$ is played, and $x^+$ is the next secondary point.
```

```{prf:definition} A run of RIOD
:label: def-riemannian-implicit-optimism-run
:nonumber:

A *run of RIOD* for losses $\ell_t$, hints $\tilde\ell_t$ and precisions $\varepsilon_t$,
$t = 0, 1, \dots$, consists of points $x_t$, $\tilde x_t^\ast$, $x_{t+1}^\ast$, $\tilde x_t$
with $x_0 \in X$ such that for every $t$ the points $\tilde x_t^\ast$, $x_{t+1}^\ast$,
$\tilde x_t$, $x_{t+1}$ are a step of RIOD from $x_t$ for $\ell_t$, $\tilde\ell_t$ and
$\varepsilon_t$.
```

```{prf:definition} A run of RIOD with exact updates
:label: def-riemannian-implicit-optimism-exact-run
:nonumber:

A *run of RIOD with exact updates* consists of points $x_t$, $\tilde x_t$ with $x_0 \in X$ such
that for every $t$ the point $\tilde x_t$ is a proximal point of $x_t$ over $X$ for
$\tilde\ell_t$ and $x_{t+1}$ is a proximal point of $x_t$ over $X$ for $\ell_t$.
```

A run is a relation between sequences. For a general run existence of proximal points is
assumed; the [plain gradient construction](#rioda-plain) below proves it in its own setting.
The exact proximal points are part of a run,
because the precision of a step is measured against them, as in Algorithm 1 of the paper,
which does not compute them. Rounds are counted from zero here and from one in the paper.

## Proximal points

```{prf:lemma} The optimality condition with the gradient
:label: lem-riemannian-implicit-optimism-prox-optimality
:nonumber:

Let $M$ satisfy the upper cosine inequality. Let $h$ be smooth on $X$ with the gradient
$\tilde g$, and let $q$ be a proximal point of $x$ over $X$ for $h$. Then for all $y \in X$

$$
\frac1\eta \langle \log_q x, \log_q y \rangle \le \langle \tilde g(q), \log_q y \rangle .
$$
```

```{prf:lemma} Accuracy in value gives accuracy in distance
:label: lem-riemannian-implicit-optimism-prox-accuracy
:nonumber:

Let $f$ be geodesically convex on $X$, let $p$ be a proximal point of $z$ over $X$ for $f$, and
let $a \in X$ with

$$
f(a) + \frac{1}{2\eta}\, d(a, z)^2 \le f(p) + \frac{1}{2\eta}\, d(p, z)^2
  + \varepsilon\, d(z, p)^2 .
$$

Then $d(a, p)^2 \le 2 \eta \varepsilon\, d(z, p)^2$.
```

The first lemma is the first-order optimality condition of the constrained proximal problem,
in the form with the gradient of $h$. It is proved along the geodesic from $q$ to $y$: the
value of the proximal problem at the point with parameter $s$ is at least its value at $q$, and
by the smoothness of $h$ and the upper cosine inequality it is at most the value at $q$ plus
$s$ times the difference of the two sides plus a multiple of $s^2$. For the second lemma, the
proximal function grows around its minimizer $p$ by at least $\tfrac{1}{2\eta} d(p, \cdot)^2$,
because the squared distance is strongly convex for $\kappa_{\max} \le 0$
([core](../riemannian-optimization-core/index.md)). With $\bar\epsilon = 2 \eta \varepsilon$
the lemma says that the points of a step satisfy
$d(\tilde x, \tilde x^\ast)^2 \le \bar\epsilon\, d(x, \tilde x^\ast)^2$ and
$d(x^+, x^{+\ast})^2 \le \bar\epsilon\, d(x, x^{+\ast})^2$.

## Exact updates

```{prf:lemma} One step with exact updates
:label: lem-riemannian-implicit-optimism-step-exact
:nonumber:

Let $\ell$ be strongly g-convex on $X$ with modulus $\mu \ge 0$ and the gradient $g$, and let
$\tilde\ell$ be smooth on $X$ with the gradient $\tilde g$. Let $\tilde x$ and $x^+$ be
proximal points of $x$ over $X$ for $\tilde\ell$ and for $\ell$. Then for every $u \in X$

$$
\begin{aligned}
\ell(\tilde x) - \ell(u) & \le
  \langle g(\tilde x) - \tilde g(\tilde x), -\log_{\tilde x} x^+ \rangle \\
& \quad + \frac{1}{2\eta} \bigl( d(x, u)^2 - (1 + \mu\eta)\, d(x^+, u)^2
  - d(\tilde x, x^+)^2 - d(\tilde x, x)^2 \bigr) ,
\end{aligned}
$$

and

$$
\ell(\tilde x) - \ell(u) \le \frac{\eta}{2}\, \|g(\tilde x) - \tilde g(\tilde x)\|^2
  + \frac{1}{2\eta} \bigl( d(x, u)^2 - (1 + \mu\eta)\, d(x^+, u)^2 - d(\tilde x, x)^2 \bigr) .
$$
```

Three inequalities are added. The optimality of $x^+$ for the loss, with strong convexity and
the lower cosine inequality at $x^+$, and the optimality of $\tilde x$ for the hint, in the form
of the lemma above with $y = x^+$, with the lower cosine inequality at $\tilde x$, give

$$
\begin{aligned}
\ell(x^+) - \ell(u) & \le \frac{1}{2\eta} \bigl( d(x, u)^2 - (1 + \mu\eta)\, d(x^+, u)^2
  - d(x^+, x)^2 \bigr) , \\
\langle \tilde g(\tilde x), -\log_{\tilde x} x^+ \rangle & \le \frac{1}{2\eta}
  \bigl( d(x, x^+)^2 - d(\tilde x, x^+)^2 - d(\tilde x, x)^2 \bigr) .
\end{aligned}
$$

The convexity of the loss gives
$\ell(\tilde x) - \ell(x^+) \le \langle g(\tilde x), -\log_{\tilde x} x^+ \rangle$. The second
inequality of the lemma follows from
$\|v\|\, d \le \tfrac{\eta}{2} \|v\|^2 + \tfrac{1}{2\eta} d^2$.

```{prf:theorem} The regret with exact updates
:label: thm-riemannian-implicit-optimism-exact-regret
:nonumber:

Let the losses $\ell_t$ be strongly g-convex on $X$ with modulus $\mu \ge 0$ and the gradients
$g_t$, and let the hints $\tilde\ell_t$ be smooth on $X$ with the gradients $\tilde g_t$. For a
run of RIOD with exact updates, every $u \in X$ and every $N$,

$$
\sum_{t \lt N} \bigl( \ell_t(\tilde x_t) - \ell_t(u) \bigr)
  + \frac{\mu}{2} \sum_{t \lt N} d(x_{t+1}, u)^2
\le \frac{d(x_0, u)^2}{2\eta}
  + \frac{\eta}{2} \sum_{t \lt N} \|g_t(\tilde x_t) - \tilde g_t(\tilde x_t)\|^2 .
$$
```

```{prf:theorem} The dynamic regret with exact updates
:label: thm-riemannian-implicit-optimism-exact-dynamic
:nonumber:

In the same situation, let any two points of $X$ have distance at most $D$, and let
$u_0, u_1, \dots$ be points of $X$. Then for every $N$

$$
\begin{aligned}
& \sum_{t \lt N} \bigl( \ell_t(\tilde x_t) - \ell_t(u_t) \bigr)
  + \frac{\mu}{2} \sum_{t \lt N} d(x_{t+1}, u_t)^2 \\
& \qquad \le \frac{d(x_0, u_0)^2 + 2 D \sum_{t \lt N - 1} d(u_t, u_{t+1})}{2\eta}
  + \frac{\eta}{2} \sum_{t \lt N} \|g_t(\tilde x_t) - \tilde g_t(\tilde x_t)\|^2 .
\end{aligned}
$$
```

The inequalities of the steps are added. For a fixed comparator the squared distances
telescope. For moving comparators,
$d(x_{t+1}, u_{t+1})^2 - d(x_{t+1}, u_t)^2 \le 2 D\, d(u_t, u_{t+1})$, so the change of the
comparator costs the path length $\sum_t d(u_t, u_{t+1})$.

## Inexact updates

With inexact updates the inequality of a step has error terms. They are multiples of the two
squared distances $d(\tilde x^\ast, x^+)^2$ and $d(\tilde x^\ast, x)^2$, which the exact
analysis leaves over with negative sign, and of a free quantity $E \Delta$.

```{prf:definition} The constant of the error terms
:label: def-riemannian-implicit-optimism-constant
:nonumber:

For $\eta \gt 0$, $L$, $\kappa \le 0$, a relative precision $\bar\epsilon \lt \tfrac14$,
parameters $\Delta \gt 0$, $E \gt 0$ and a number $G \ge 0$,

$$
C = \frac{\bar\epsilon}{1 - 4\bar\epsilon} \Bigl( 9 + 8 \eta^2 L^2
  + \Delta^{-1} \bigl( 4 + 2 \eta\, G^2 (E^{-1} + 48 |\kappa| \eta) \bigr) \Bigr) .
$$
```

```{prf:lemma} One step with inexact updates
:label: lem-riemannian-implicit-optimism-step
:nonumber:

Let $M$ also satisfy the Hessian bound for $\kappa_{\min}$ and $\kappa_{\max}$. Let $\ell$ be
strongly g-convex on $X$ with modulus $\mu \ge 0$ and the gradient $g$, with $\mu \eta \le 1$,
and let $\tilde\ell$ be g-convex on $X$ with a gradient $\tilde g$ that is $L$-Lipschitz on
$X$. Consider a step of RIOD from $x$ with the precision $\varepsilon \ge 0$,
$\bar\epsilon = 2\eta\varepsilon \lt \tfrac14$, and let $0 \lt \Delta \le 1$, $E \gt 0$ and
$u \in X$. With the constant $C$ for $\bar\epsilon$, $\Delta$, $E$ and
$G = \|\tilde g(\tilde x)\|$,

$$
\begin{aligned}
\ell(\tilde x) - \ell(u) & \le
  \langle g(\tilde x) - \tilde g(\tilde x), -\log_{\tilde x} x^+ \rangle
  + \frac{1}{2\eta} \Bigl( d(x, u)^2 + \bigl( \Delta - 1 - \tfrac{\mu\eta}{2} \bigr)\,
    d(x^+, u)^2 \Bigr) \\
& \quad + \frac{1}{2\eta} \Bigl( \bigl( C - \tfrac34 \bigr)\, d(\tilde x^\ast, x^+)^2
  + (C - 1)\, d(\tilde x^\ast, x)^2 \Bigr) + \frac{E \Delta}{2} .
\end{aligned}
$$

If $C + \bar\epsilon \le \tfrac14$, then

$$
\ell(\tilde x) - \ell(u) \le \eta\, \|g(\tilde x) - \tilde g(\tilde x)\|^2
  + \frac{1}{2\eta} \Bigl( d(x, u)^2 + \bigl( \Delta - 1 - \tfrac{\mu\eta}{2} \bigr)\,
    d(x^+, u)^2 \Bigr) + \frac{E \Delta}{2} .
$$
```

The first inequality is display (16) of the paper, and the min-max method starts from it. Its
proof follows the paper. The three inequalities of the exact case are used at the exact
proximal points $\tilde x^\ast$ and $x^{+\ast}$, and then the points are exchanged for
$\tilde x$ and $x^+$:

- The gradient of the hint is moved from $\tilde x^\ast$ to $\tilde x$. This costs
  $L\, d(\tilde x^\ast, \tilde x)\, d(\tilde x^\ast, x^+)$, by the Lipschitz condition, and
  $\zeta_{\bar D}\, \|\tilde g(\tilde x)\|\, d(\tilde x, \tilde x^\ast)$, because the transported
  logarithm of $x^+$ is $\zeta_{\bar D}$-Lipschitz
  ([core](../riemannian-optimization-core/index.md)), with
  $\bar D = \max\{d(\tilde x, x^+), d(\tilde x^\ast, x^+)\}$. The constant is removed by
  $\zeta_{\bar D} \le 1 + \bar D \sqrt{|\kappa_{\min}|}$ and Young's inequality with the weight
  $E \Delta$; this is where $|\kappa_{\min}|$ and $E$ enter $C$.
- The exact loss-proximal distance $d(x^{+\ast},u)$ is replaced by $d(x^+,u)$ in a single
  estimate, keeping the factor $1+\mu\eta$. This also proves the version below without
  the restriction $\mu\eta\le1$.
- The distance $d(x, x^{+\ast})$ is bounded through the two distances from $\tilde x^\ast$,
  which gives the factor $1/(1 - 4\bar\epsilon)$.

The second inequality bounds the inner product by
$\eta \|v\|^2 + \tfrac{1}{4\eta} d(\tilde x, x^+)^2$ and uses the splitting of
$d(\tilde x, x^+)^2$ that is described in the errata.

### Keeping the strong convexity of the loss

```{prf:lemma} Error at the loss minimizer
:label: lem-riemannian-implicit-optimism-loss-error
:nonumber:

Let $p$ minimize the loss-proximal objective over $X$ and let $b\in X$ pass its relative
accuracy test. Under the two cosine comparisons, for a loss of modulus $\mu$,

$$
(1+\mu\eta)d(b,p)^2\le 2\eta\varepsilon\,d(x,p)^2.
$$

Use $b$ itself as comparator in the loss inequality. The two distances to $x$ on opposite
sides cancel.
```

```{prf:lemma} A single comparison for both distance terms
:label: lem-riemannian-implicit-optimism-loss-exchange
:nonumber:

In any metric space, if $m\ge0$, $\Delta>0$, $\beta\le(1+\Delta)/(1+2\Delta)$ and
$(1+m)d(b,p)^2\le e$, then

$$
-(1+m)d(p,u)^2\le (\Delta-1-m\beta)d(b,u)^2+(\Delta^{-1}+1)e.
$$

Indeed, put $s=(1+\Delta)/(1+2\Delta)$. The triangle inequality and the square of
$\Delta d(p,u)-(1+\Delta)d(b,p)$ give
$s\,d(b,u)^2\le d(p,u)^2+(1+\Delta^{-1})d(b,p)^2$. Now $s\ge1-\Delta$ and $s\ge\beta$.
```

```{prf:lemma} One inexact step for arbitrary positive step size
:label: lem-riemannian-implicit-optimism-weighted-step
:nonumber:

In the [first step inequality](#lem-riemannian-implicit-optimism-step), drop $\mu\eta\le1$
and replace $\mu\eta/2$ by $\mu\eta\beta$ for any $\beta\le(1+\Delta)/(1+2\Delta)$.
The same $C$ and the same two distance errors suffice: take $m=\mu\eta$ and
$e=2\eta\varepsilon d(x,p)^2$ in the preceding lemma.
```

```{prf:lemma} The norm bound for arbitrary positive step size
:label: lem-riemannian-implicit-optimism-weighted-norm
:nonumber:

If also $C+2\eta\varepsilon\le1/4$, the second step inequality holds with the same change:

$$
\ell(\tilde x)-\ell(u)\le \eta\|g(\tilde x)-\tilde g(\tilde x)\|^2+
\frac{d(x,u)^2+(\Delta-1-\mu\eta\beta)d(x^+,u)^2}{2\eta}+\frac{E\Delta}{2}.
$$
```

```{prf:definition} The precision of RIOD
:label: def-riemannian-implicit-optimism-precision
:nonumber:

For a bound $D \gt 0$ on the diameter of $X$ and a bound $G$ on the norms of the gradients of
the hints, the precision of round $t = 0, 1, \dots$ is

$$
\varepsilon_t = \frac{1}{8\eta\, \max\bigl\{ 4,\; (t + 2)^2 \bigl( 15 + 8 \eta^2 L^2
  + 2 \eta^2 G^2 (D^{-2} + 48 |\kappa_{\min}|) \bigr) \bigr\}} .
$$
```

```{prf:lemma} The precision covers the errors
:label: lem-riemannian-implicit-optimism-precision
:nonumber:

For all $t$, $0 \le \varepsilon_t$ and $2 \eta \varepsilon_t \lt \tfrac14$. For
$\Delta = (t + 2)^{-2}$, $E = D^2/\eta$ and every $\gamma \in [0, G]$, the constant $C$ for
$\bar\epsilon = 2\eta\varepsilon_t$, $\Delta$, $E$ and $\gamma$ satisfies
$C + 2\eta\varepsilon_t \le \tfrac14$.
```

```{prf:theorem} The dynamic regret of RIOD, earlier specialization
:label: thm-riemannian-implicit-optimism-dynamic-regret
:nonumber:

Let $M$ satisfy the three comparison inequalities for $\kappa_{\min} \le 0$ and
$\kappa_{\max} \le 0$. Let any two points of $X$ have distance at most $D$, $D \gt 0$. Let the
losses $\ell_t$ be strongly g-convex on $X$ with modulus $\mu \ge 0$ and the gradients $g_t$,
with $\mu\eta \le 1$. Let the hints $\tilde\ell_t$ be g-convex on $X$ with gradients
$\tilde g_t$ that are $L$-Lipschitz on $X$, and let $\|\tilde g_t(\tilde x_t)\| \le G$ for all
$t$. For a run of RIOD with the precisions $\varepsilon_t$, all points $u_0, u_1, \dots$ of $X$
and every $N$,

$$
\begin{aligned}
& \sum_{t \lt N} \bigl( \ell_t(\tilde x_t) - \ell_t(u_t) \bigr)
  + \frac{\mu}{4} \sum_{t \lt N} d(x_{t+1}, u_t)^2 \\
& \qquad \le \frac{2 D \sum_{t \lt N - 1} d(u_t, u_{t+1}) + 3 D^2}{2\eta}
  + \eta \sum_{t \lt N} \|g_t(\tilde x_t) - \tilde g_t(\tilde x_t)\|^2 .
\end{aligned}
$$
```

```{prf:theorem} Dynamic regret for every positive step size
:label: thm-riemannian-implicit-optimism-dynamic-sharp
:enumerator: 7

Keep the preceding setting, but take **any** $\eta>0$ and $\mu\ge0$. The precision may use
$G_t\ge\|\tilde g_t(\tilde x_t)\|$ separately in each round. Then

$$
\begin{aligned}
&\sum_{t<N}\bigl(\ell_t(\tilde x_t)-\ell_t(u_t)\bigr)
 +\frac{5\mu}{12}\sum_{t<N}d(x_{t+1},u_t)^2\\
&\qquad\le\frac{2D\sum_{t<N-1}d(u_t,u_{t+1})+3D^2}{2\eta}
 +\eta\sum_{t<N}\|g_t(\tilde x_t)-\tilde g_t(\tilde x_t)\|^2.
\end{aligned}
$$

In particular the original $\mu/4$ bound holds without a step-size restriction. Since
$\Delta_t=(t+2)^{-2}\le1/4$, the norm inequality permits $\beta=5/6$ in every round.
```

```{prf:theorem} The regret of RIOD
:label: thm-riemannian-implicit-optimism-regret
:enumerator: 1

In the same situation with g-convex losses, for every $u \in X$ and every $N$,

$$
\sum_{t \lt N} \bigl( \ell_t(\tilde x_t) - \ell_t(u) \bigr)
  \le \frac{3 D^2}{2\eta} + \eta \sum_{t \lt N} \|g_t(\tilde x_t) - \tilde g_t(\tilde x_t)\|^2 .
$$
```

The step inequality is used with $\Delta_t = (t + 2)^{-2}$ and $E = D^2/\eta$. The terms
$\tfrac{1}{2\eta} \Delta_t\, d(x_{t+1}, u_t)^2 + \tfrac12 E \Delta_t$ are at most
$\Delta_t D^2/\eta$, and $\sum_t \Delta_t \le 1$. With $d(x_0, u_0)^2 \le D^2$ this gives the
$3 D^2/(2\eta)$. The bound has no constant that depends on the curvature: the curvature
enters only the precision that the updates need. Theorem 1 is the case $\mu = 0$ with a fixed
comparator.

## Min-max problems

Now let $N$ be a second geodesic space with the same three comparison inequalities, let
$Y \subseteq N$ be geodesically convex, and let $f : M \times N \to \mathbb{R}$. The problem is

$$
\min_{x \in X} \max_{y \in Y} f(x, y) .
$$

The function $f$ comes with two fields of partial gradients, $\nabla_x f(x, y)$ in the tangent
space of $M$ at $x$ and $\nabla_y f(x, y)$ in the tangent space of $N$ at $y$. A *saddle point*
is a pair $(x^\ast, y^\ast) \in X \times Y$ with
$f(x^\ast, y) \le f(x^\ast, y^\ast) \le f(x, y^\ast)$ for all $(x, y) \in X \times Y$.

```{prf:definition} Strongly convex-concave functions
:label: def-riemannian-implicit-optimism-convex-concave
:nonumber:

The function $f$ is *strongly convex-concave* on $X \times Y$ with modulus $\mu \ge 0$ if for
every $y \in Y$ the function $f(\cdot, y)$ is strongly g-convex on $X$ with modulus $\mu$ and
the gradient $\nabla_x f(\cdot, y)$, and for every $x \in X$ the function $-f(x, \cdot)$ is
strongly g-convex on $Y$ with modulus $\mu$ and the gradient $-\nabla_y f(x, \cdot)$. For
$\mu = 0$ the function is *convex-concave*.
```

```{prf:definition} Lipschitz gradients in two variables
:label: def-riemannian-implicit-optimism-saddle-lipschitz
:nonumber:

The partial gradients of $f$ are *$L$-Lipschitz* on $X \times Y$ if for all $x, x' \in X$ and
$y, y' \in Y$

$$
\begin{aligned}
\|\nabla_x f(x, y) - \Gamma_{x'}^{x} \nabla_x f(x', y)\| & \le L\, d(x, x') , \\
\|\nabla_y f(x, y) - \Gamma_{y'}^{y} \nabla_y f(x, y')\| & \le L\, d(y, y') , \\
\|\nabla_x f(x, y) - \nabla_x f(x, y')\| & \le L\, d(y, y') , \\
\|\nabla_y f(x, y) - \nabla_y f(x', y)\| & \le L\, d(x, x') .
\end{aligned}
$$
```

The method RIODA of the paper runs RIOD for both players at once. The player of $x$ has the
secondary point $x_t$, and the player of $y$ the secondary point $y_t$. The hint of each player
is the function with the secondary point of the other player, and the loss is the function
with the point that the other player plays.

```{prf:definition} A step of RIODA
:label: def-riemannian-implicit-optimism-rioda-step
:nonumber:

A *step of RIODA* from $(x, y)$ with the precision $\varepsilon$ consists of a step of RIOD from
$x$ over $X$ with the loss $f(\cdot, \tilde y)$ and the hint $f(\cdot, y)$, and of a step of
RIOD from $y$ over $Y$ with the loss $-f(\tilde x, \cdot)$ and the hint $-f(x, \cdot)$. Here
$\tilde x$ and $\tilde y$ are the played points of the two steps. Their exact proximal points
are written $\tilde x^\ast$, $x^{+\ast}$ and $\tilde y^\ast$, $y^{+\ast}$, and the next
secondary points $x^+$, $y^+$.
```

```{prf:definition} A run of RIODA
:label: def-riemannian-implicit-optimism-rioda-run
:nonumber:

A *run of RIODA* with precisions $\varepsilon_t$ consists of points $x_t$, $\tilde x_t^\ast$,
$x_{t+1}^\ast$, $\tilde x_t$ of $M$ and $y_t$, $\tilde y_t^\ast$, $y_{t+1}^\ast$, $\tilde y_t$
of $N$ with $(x_0, y_0) \in X \times Y$ such that for every $t$ they are a step of RIODA from
$(x_t, y_t)$ to $(x_{t+1}, y_{t+1})$ with the precision $\varepsilon_t$.
```

```{prf:definition} A run of RIODA with exact updates
:label: def-riemannian-implicit-optimism-rioda-exact-run
:nonumber:

A *run of RIODA with exact updates* consists of points $x_t, \tilde x_t$ and $y_t, \tilde y_t$
with $(x_0, y_0) \in X \times Y$ such that for every $t$ the points $\tilde x_t$ and $x_{t+1}$
are proximal points of $x_t$ over $X$ for $f(\cdot, y_t)$ and for $f(\cdot, \tilde y_t)$, and
$\tilde y_t$ and $y_{t+1}$ are proximal points of $y_t$ over $Y$ for $-f(x_t, \cdot)$ and for
$-f(\tilde x_t, \cdot)$.
```

In a step, every player solves two minimization problems, each for a strongly g-convex
function of its own variable. No min-max problem is solved.

## From online learning to min-max problems

```{prf:lemma} The online-to-min-max reduction
:label: lem-riemannian-implicit-optimism-reduction
:enumerator: 8

Let $f$ be strongly convex-concave on $X \times Y$ with modulus $\mu \ge 0$, $\mu\eta \le 1$,
with $L$-Lipschitz partial gradients. Consider a step of RIODA from $(x, y) \in X \times Y$ with
the precision $\varepsilon \ge 0$, $\bar\epsilon = 2\eta\varepsilon \lt \tfrac14$. Let
$0 \lt \Delta \le 1$ and $E_x, E_y \gt 0$, and let $C^x$ and $C^y$ be the constants of the error
terms for $\bar\epsilon$, $\Delta$ and, respectively, $E_x$ with
$G = \|\nabla_x f(\tilde x, y)\|$ and $E_y$ with $G = \|\nabla_y f(x, \tilde y)\|$. Then for all
$(u, v) \in X \times Y$

$$
\begin{aligned}
& f(\tilde x, v) - f(u, \tilde y) \\
& \quad \le \frac{1}{2\eta} \Bigl( d(x, u)^2 + d(y, v)^2
  + \bigl( \Delta - 1 - \tfrac{\mu\eta}{2} \bigr) \bigl( d(x^+, u)^2 + d(y^+, v)^2 \bigr)
  \Bigr) \\
& \qquad + \Bigl( L + \frac{C^x - 3/4}{2\eta} \Bigr)\, d(\tilde x^\ast, x^+)^2
  + \Bigl( L + \frac{C^y - 3/4}{2\eta} \Bigr)\, d(\tilde y^\ast, y^+)^2 \\
& \qquad + \Bigl( L (1 + 2\bar\epsilon) + \frac{C^x - 1}{2\eta} \Bigr)\, d(\tilde x^\ast, x)^2
  + \Bigl( L (1 + 2\bar\epsilon) + \frac{C^y - 1}{2\eta} \Bigr)\, d(\tilde y^\ast, y)^2 \\
& \qquad + \frac{(E_x + E_y)\, \Delta}{2} .
\end{aligned}
$$
```

```{prf:lemma} One step of RIODA
:label: lem-riemannian-implicit-optimism-rioda-step
:nonumber:

In the same situation let $4 \eta L \le 1$ and $C^x \le \tfrac14$, $C^y \le \tfrac14$. Then for
all $(u, v) \in X \times Y$

$$
\begin{aligned}
& f(\tilde x, v) - f(u, \tilde y) \\
& \quad \le \frac{1}{2\eta} \Bigl( d(x, u)^2 + d(y, v)^2
  + \bigl( \Delta - 1 - \tfrac{\mu\eta}{2} \bigr) \bigl( d(x^+, u)^2 + d(y^+, v)^2 \bigr)
  \Bigr) \\
& \qquad + \frac{(E_x + E_y)\, \Delta}{2} .
\end{aligned}
$$
```

The inequality of one round of RIOD ([](#lem-riemannian-implicit-optimism-step)) is used for
the player of $x$ with the comparator $u$ and for the player of $y$ with the comparator $v$.
The left sides add up to $f(\tilde x, v) - f(u, \tilde y)$, because the value
$f(\tilde x, \tilde y)$ cancels. The optimism term of the player of $x$ is

$$
\langle \nabla_x f(\tilde x, \tilde y) - \nabla_x f(\tilde x, y),
  -\log_{\tilde x} x^+ \rangle \le L\, d(\tilde y, y)\, d(\tilde x, x^+) ,
$$

by the Lipschitz condition in the other variable, and likewise for the player of $y$. So in a
min-max problem the hints are good because the other player moves little. By Young's
inequality and the accuracy of the played points,

$$
d(\tilde x, x^+)^2 + d(\tilde x, x)^2 \le (2 + 4\bar\epsilon)\, d(\tilde x^\ast, x)^2
  + 2\, d(\tilde x^\ast, x^+)^2 ,
$$

the two optimism terms are bounded by multiples of the four squared distances that the steps
leave over with negative sign. For $4\eta L \le 1$ the four coefficients of the lemma are at
most $\tfrac{1}{2\eta} (C - \tfrac14)$ and $\tfrac{1}{2\eta} (C + \bar\epsilon - \tfrac12)$,
which are nonpositive for $C \le \tfrac14$.

```{prf:definition} The precision of RIODA
:label: def-riemannian-implicit-optimism-rioda-precision
:nonumber:

For $L \gt 0$, a bound $G$ on the norms of the partial gradients, and parameters $E \gt 0$ and
$0 \lt \Delta \le 1$,

$$
\varepsilon(E, \Delta) = L\, \min\Bigl\{ \frac18 ,\; \Bigl( \Delta^{-1} \Bigl( 40
  + \frac{G^2}{L} \Bigl( E^{-1} + \frac{12\, |\kappa_{\min}|}{L} \Bigr) \Bigr) \Bigr)^{-1}
  \Bigr\} .
$$

For a target accuracy $\epsilon \gt 0$, the precision of round $t = 0, 1, \dots$ is
$\varepsilon_t = \varepsilon(\epsilon/6, \Delta_t)$ with $\Delta_t = (t + 2)^{-2}$ for
convex-concave functions, and $\varepsilon_t = \varepsilon(\epsilon/4, \Delta_t)$ with
$\Delta_t = \min\{ (t + 2)^{-2}, \mu/(16 L) \}$ for strongly convex-concave functions with
modulus $\mu \gt 0$.
```

```{prf:lemma} The precision of RIODA covers the errors
:label: lem-riemannian-implicit-optimism-rioda-precision
:nonumber:

Let $L \gt 0$, $\eta = 1/(4L)$, $E \gt 0$ and $0 \lt \Delta \le 1$. Then
$0 \le \varepsilon(E, \Delta)$ and $2\eta\, \varepsilon(E, \Delta) \lt \tfrac14$, and for every
$\gamma \in [0, G]$ the constant $C$ of the error terms for
$\bar\epsilon = 2\eta\, \varepsilon(E, \Delta)$, $\Delta$, $E$ and $\gamma$ is at most
$\tfrac14$.
```

With $\eta = 1/(4L)$ the constant is

$$
C = \frac{\bar\epsilon}{1 - 4\bar\epsilon} \Bigl( \frac{19}{2} + \Delta^{-1} \Bigl( 4
  + \frac{\gamma^2}{2L} \Bigl( E^{-1} + \frac{12\, |\kappa_{\min}|}{L} \Bigr) \Bigr) \Bigr) ,
$$

and $\bar\epsilon = 1/(2m)$, where $m$ is the number whose inverse stands in the precision. So
$C \le \tfrac14$ follows from $m \ge 40$ and $\Delta \le 1$.

```{prf:proposition} Two failed precision tests and their corrections
:label: prop-riemannian-implicit-optimism-precision-tests
:nonumber:

Take $L=1$, $\kappa_{\min}=0$, $\eta=\Delta=1/4$. For $E=1/600$ and gradient norm $1$,
Algorithm 2's printed constrained tolerance gives $C>3$, whereas $\varepsilon(E,\Delta)$
gives $C\le1/4$. For $E=1/2$ and norm $4$, the distance-adaptive formula in the proof of
Corollary 6 gives $\bar\epsilon=1/256$ and $C=179/504>1/4$. The unconstrained precision
below with $R=1$, $c=8$ gives $C\le1/8$ on the same inputs. These are failures of numerical
inequalities in the proofs, not examples of divergence of the two methods.
```

## Rates for the min-max method

In this section $\eta = 1/(4L)$, the precisions are those of the definition above, and $G$ is
a bound on the partial gradients of the hints at the played points:
$\|\nabla_x f(\tilde x_t, y_t)\| \le G$ and $\|\nabla_y f(x_t, \tilde y_t)\| \le G$ for all $t$.
The uniform geodesic averages of the played points are $(\bar x_t, \bar y_t)$: they start
with $(\tilde x_0, \tilde y_0)$, and $\bar x_{t+1}$ is the point at the parameter $1/(t + 2)$ of
the geodesic from $\bar x_t$ to $\tilde x_{t+1}$, and likewise $\bar y_{t+1}$.

```{prf:theorem} RIODA for convex-concave functions
:label: thm-riemannian-implicit-optimism-rioda-convex
:enumerator: 3

Let $M$ and $N$ satisfy the three comparison inequalities for $\kappa_{\min} \le 0$ and
$\kappa_{\max} \le 0$. Let $f$ be convex-concave on $X \times Y$ with $L$-Lipschitz partial
gradients, let $(x^\ast, y^\ast)$ be a saddle point, and let
$A_t = d(x_t, x^\ast)^2 + d(y_t, y^\ast)^2$. For a run of RIODA with the precisions for the
target accuracy $\epsilon \gt 0$ and all $t$,

$$
A_t \le 2 A_0 + \frac{\epsilon}{12 L} , \qquad
(t + 1) \bigl( f(\bar x_t, y^\ast) - f(x^\ast, \bar y_t) \bigr)
  \le 4 L A_0 + \frac{\epsilon}{4} .
$$

In particular $f(\bar x_t, y^\ast) - f(x^\ast, \bar y_t) \le \epsilon$ as soon as
$t + 1 \ge 8 L A_0/\epsilon$.
```

```{prf:theorem} An approximate saddle point on bounded sets
:label: thm-riemannian-implicit-optimism-rioda-duality-gap
:nonumber:

In the same situation, without a saddle point, let any two points of $X$ have distance at
most $D_X$ and any two points of $Y$ distance at most $D_Y$. Then for all $t$ and all
$(u, v) \in X \times Y$

$$
f(\bar x_t, v) - f(u, \bar y_t) \le \frac{4 L\, (D_X^2 + D_Y^2) + \epsilon/6}{t + 1} .
$$
```

```{prf:theorem} RIODA for strongly convex-concave functions
:label: thm-riemannian-implicit-optimism-rioda-strongly-convex
:enumerator: 3

Let $M$ and $N$ be as before. Let $f$ be strongly convex-concave on $X \times Y$ with modulus
$\mu$, $0 \lt \mu \le L$, with $L$-Lipschitz partial gradients, and let $(x^\ast, y^\ast)$ be a
saddle point. For a run of RIODA with the precisions for the target accuracy $\epsilon \gt 0$
and all $t$,

$$
\begin{aligned}
A_t & \le \Bigl( 1 + \frac{\mu}{16 L} \Bigr)^{-t} A_0 + \frac{\epsilon}{8 L} , \\
f(\tilde x_t, y^\ast) - f(x^\ast, \tilde y_t)
  & \le 2 L \Bigl( 1 + \frac{\mu}{16 L} \Bigr)^{-t} A_0 + \frac{5\, \epsilon}{16} .
\end{aligned}
$$

In particular $f(\tilde x_t, y^\ast) - f(x^\ast, \tilde y_t) \le \epsilon$ as soon as
$t + 1 \ge \tfrac{17 L}{\mu} \ln \tfrac{4 L A_0}{\epsilon}$.
```

By the lemmas of the last section, every round satisfies, for all $(u, v) \in X \times Y$ and
with $A_t(u, v) = d(x_t, u)^2 + d(y_t, v)^2$,

$$
f(\tilde x_t, v) - f(u, \tilde y_t) \le 2 L \Bigl( A_t(u, v)
  + \bigl( \Delta_t - 1 - \tfrac{\mu}{8 L} \bigr) A_{t+1}(u, v) \Bigr) + E \Delta_t ,
$$

with $E = \epsilon/6$ or $E = \epsilon/4$. Against a saddle point the left side is
nonnegative, so this is a recursion for $A_t$.

For $\mu = 0$ and $\Delta_t = (t + 2)^{-2}$ the recursion reads
$(t + 1)(t + 3) A_{t+1} \le (t + 2)^2 A_t + \tfrac{E}{2L}$, and by induction
$(t + 2) A_t \le 2 (t + 1) A_0 + t\, \tfrac{E}{2L}$. Hence
$\Delta_t A_{t+1} \le (2 A_0 + \tfrac{E}{2L}) / ((t + 2)(t + 3))$, and these terms sum to at
most $A_0 + \tfrac{E}{4L}$. The sum of the gaps of the played points is therefore at most
$4 L A_0 + \tfrac32 E$, and Jensen's inequality for geodesic averages
([core](../riemannian-optimization-core/index.md)) passes this to the averages. On bounded
sets the same sum is bounded for every comparator by $A_t(u, v) \le D_X^2 + D_Y^2$, which
gives the second theorem.

For $\mu \gt 0$ and $\Delta_t \le \tfrac{\mu}{16 L}$ the recursion gives
$A_{t+1} \le (1 + \tfrac{\mu}{16 L})^{-1} A_t + \tfrac{E}{2L} \Delta_t$, and the errors sum to
at most $\tfrac{E}{2L}$ because $\sum_t (t + 2)^{-2} \le 1$. The gap of the played points of
round $t$ is at most $2 L A_t + E \Delta_t$ with $\Delta_t \le \tfrac14$. The number of rounds
follows from $(1 + r)^{-1} \le e^{-16 r/17}$ for $r = \tfrac{\mu}{16 L} \le \tfrac1{16}$.

## Problems without constraints

On a problem without constraints the partial gradients are not bounded in advance, so the
precision of the last section cannot be used. Taking the proximal points over the sets of
regularity keeps the iterates near a saddle point. As the [examples](#rioda-domains) show,
this need not hold for whole-space minimizers under only local hypotheses. Within the
region of regularity, the gradient of the hint of a player at the played
point is bounded by a multiple of the distance $d(x_t, \tilde x_t^\ast)$, and the parameter
$E$ of the analysis is chosen as a multiple of the square of this distance. Two facts on
proximal points are behind this.

```{prf:lemma} A proximal point and a minimizer of a nearby function
:label: lem-riemannian-implicit-optimism-prox-near-minimizer
:nonumber:

Let $M$ satisfy the two cosine inequalities, with $\kappa_{\max} \le 0$. Let $h$ be smooth on
$X$ with the gradient $\tilde g$, and let $q$ be a proximal point of $x$ over $X$ for $h$. Let
$h^\ast$ be g-convex on $X$ with the gradient $g^\ast$, and let $x^\ast \in X$ minimize
$h^\ast$ over $X$. If $\|\tilde g(q) - g^\ast(q)\| \le \delta$, then

$$
d(q, x)^2 + d(q, x^\ast)^2 \le d(x, x^\ast)^2 + 2 \eta \delta\, d(q, x^\ast) ,
$$

and therefore $d(q, x^\ast) \le d(x, x^\ast) + 2 \eta \delta$ and
$d(q, x)^2 \le d(x, x^\ast)^2 + (\eta \delta)^2$.
```

```{prf:lemma} The gradient at an interior proximal point
:label: lem-riemannian-implicit-optimism-prox-gradient-interior
:nonumber:

Let $M$ satisfy the upper cosine inequality and have an exponential map. Let $h$ be smooth on
$X$ with the gradient $\tilde g$, and let $q$ be a proximal point of $x$ over $X$ for $h$. If a
closed ball of positive radius around $q$ lies in $X$, then
$\tilde g(q) = \tfrac{1}{\eta} \log_q x$.
```

For the first lemma, the optimality condition of $q$
([](#lem-riemannian-implicit-optimism-prox-optimality)) with $y = x^\ast$ reads
$\tfrac1\eta \langle \log_q x, \log_q x^\ast \rangle \le \langle \tilde g(q), \log_q x^\ast
\rangle$. The convexity of $h^\ast$ and the minimality of $x^\ast$ give
$\langle g^\ast(q), \log_q x^\ast \rangle \le h^\ast(x^\ast) - h^\ast(q) \le 0$, so the right
side is at most $\delta\, d(q, x^\ast)$, and the lower cosine inequality at $q$ turns the left
side into the three squared distances. For $\delta = 0$ this is the fact that a proximal step
does not increase the distance to a minimizer. For the second lemma, the optimality condition
is used with the point $\exp_q(s w)$ for $w = \tfrac1\eta \log_q x - \tilde g(q)$ and a small
$s \gt 0$; it gives $s \|w\|^2 \le 0$. An *exponential map* in the sense of the core gives, for
every tangent vector at a point, a point with this logarithm.

```{prf:proposition} The points of a step and a saddle point
:label: prop-riemannian-implicit-optimism-rioda-distances
:enumerator: 9

Let $M$ and $N$ satisfy the two cosine inequalities, with $\kappa_{\max} \le 0$. Let $f$ be
strongly convex-concave on $X \times Y$ with modulus $\mu \ge 0$, with $L$-Lipschitz partial
gradients and a saddle point $(x^\ast, y^\ast)$, and let $4 \eta L \le 1$. Consider a step of
RIODA from $(x, y) \in X \times Y$ with the precision $\varepsilon$,
$2 \eta \varepsilon \le \tfrac1{16}$, and let $d_x = d(x, x^\ast)$ and $d_y = d(y, y^\ast)$.
Then

$$
\begin{aligned}
d(\tilde x^\ast, x^\ast) & \le d_x + \tfrac12 d_y , &
d(\tilde x^\ast, x)^2 & \le d_x^2 + \tfrac1{16} d_y^2 , &
d(\tilde x, \tilde x^\ast) & \le \tfrac14 d(\tilde x^\ast, x) , \\
d(\tilde x, x^\ast) & \le \tfrac32 d_x + \tfrac58 d_y , &
d(x^{+\ast}, x^\ast) & \le \tfrac{21}{16} d_x + \tfrac34 d_y , &
d(x^+, x^\ast) & \le \tfrac{121}{64} d_x + \tfrac{15}{16} d_y ,
\end{aligned}
$$

and the same six inequalities hold for the player of $y$, with the roles of $x$ and $y$
exchanged.
```

The hint of the player of $x$ is $f(\cdot, y)$, and $x^\ast$ minimizes $f(\cdot, y^\ast)$ over
$X$. The gradients of the two functions differ by at most $L d_y$, by the Lipschitz condition
in the other variable, so the first lemma with $\delta = L d_y$ and $\eta L \le \tfrac14$ gives
the two bounds for $\tilde x^\ast$. The played point is within $\tfrac14 d(\tilde x^\ast, x)$
of $\tilde x^\ast$, because the relative precision is at most $\tfrac1{16}$
([](#lem-riemannian-implicit-optimism-prox-accuracy)). The loss of the player of $x$ is
$f(\cdot, \tilde y)$, and the same argument with $\delta = L\, d(\tilde y, y^\ast)$ gives the
bounds for $x^{+\ast}$ and $x^+$. Adding the inequalities of the two players gives

$$
d(\tilde x^\ast, x^\ast) + d(\tilde y^\ast, y^\ast) \le \tfrac32 (d_x + d_y) , \qquad
d(x^{+\ast}, x^\ast) + d(y^{+\ast}, y^\ast) \le \tfrac{33}{16} (d_x + d_y) .
$$

Proposition 9 of the paper states these two bounds with the constants $\tfrac94$ and
$\tfrac{41}{16}$. Its proof uses that a proximal step does not increase the distance to a
minimizer and that the best response of a strongly convex-concave function is Lipschitz
[@martinezrubio2025accelerated, Lemma 40]; here the first lemma takes the place of both.

```{prf:definition} The precision of RIODA for problems without constraints
:label: def-riemannian-implicit-optimism-rioda-precision-unconstrained
:nonumber:

For $L \gt 0$, $R \gt 0$ and $c \ge 1$,

$$
\varepsilon^{\mathrm u}(c) = \frac{L}{8}\, \min\Bigl\{ 1 ,\;
  \bigl( c\, ( 37 + 2385\, R^2 |\kappa_{\min}| ) \bigr)^{-1} \Bigr\} .
$$

The precision of round $t = 0, 1, \dots$ is $\varepsilon_t = \varepsilon^{\mathrm u}(2 (t + 2)^2)$
for convex-concave functions, and $\varepsilon_t = \varepsilon^{\mathrm u}(8 L/\mu)$ for
strongly convex-concave functions with modulus $\mu \gt 0$.
```

```{prf:lemma} The precision for problems without constraints covers the errors
:label: lem-riemannian-implicit-optimism-rioda-unconstrained-precision
:nonumber:

Let $L \gt 0$, $\eta = 1/(4L)$ and $c \ge 1$. Then $0 \le \varepsilon^{\mathrm u}(c)$ and
$2 \eta\, \varepsilon^{\mathrm u}(c) \le \tfrac1{16}$. Let $\Delta^{-1} \le 2c$, $e \gt 0$,
$d^2 \le 2 R^2$ and $0 \le G \le \tfrac{17}{4} L d$. Then the constant $C$ of the error terms
for $\bar\epsilon = 2\eta\, \varepsilon^{\mathrm u}(c)$, $\Delta$, $E = \tfrac{L}{2} d^2 + e$
and $G$ is at most $\tfrac14$.
```

```{prf:lemma} One step on a problem without constraints
:label: lem-riemannian-implicit-optimism-rioda-unconstrained-step
:nonumber:

Let $M$ and $N$ satisfy the three comparison inequalities for $\kappa_{\min} \le 0$ and
$\kappa_{\max} \le 0$ and have exponential maps. Let $f$ be strongly convex-concave on
$X \times Y$ with modulus $\mu$, $0 \le \mu \le 4L$, with $L$-Lipschitz partial gradients and a
saddle point $(x^\ast, y^\ast)$. Let $R \gt 0$, and let $X$ and $Y$ contain the closed balls of
radius $3R$ around $x^\ast$ and $y^\ast$. Consider a step of RIODA from $(x, y) \in X \times Y$
with $d(x, x^\ast)^2 + d(y, y^\ast)^2 \le 2 R^2$, with $\eta = 1/(4L)$ and the precision
$\varepsilon^{\mathrm u}(c)$, $c \ge 1$, and let $0 \lt \Delta \le 1$ with $\Delta^{-1} \le 2c$.
Then $d(\tilde x, x^\ast) \le 3R$ and $d(\tilde y, y^\ast) \le 3R$, and for all
$(u, v) \in X \times Y$

$$
\begin{aligned}
& f(\tilde x, v) - f(u, \tilde y) \\
& \quad \le 2 L \Bigl( d(x, u)^2 + d(y, v)^2
  + \bigl( \Delta - 1 - \tfrac{\mu}{8L} \bigr) \bigl( d(x^+, u)^2 + d(y^+, v)^2 \bigr) \Bigr) .
\end{aligned}
$$
```

By the proposition, $d(\tilde x^\ast, x^\ast) \le d_x + \tfrac12 d_y \le 2R$, so the closed
ball of radius $R$ around $\tilde x^\ast$ lies in $X$, and by the second lemma the gradient of
the hint at $\tilde x^\ast$ is $4L \log_{\tilde x^\ast} x$. With the Lipschitz condition,

$$
\|\nabla_x f(\tilde x, y)\| \le L\, d(\tilde x, \tilde x^\ast) + 4 L\, d(\tilde x^\ast, x)
  \le \tfrac{17}{4} L\, d(\tilde x^\ast, x) .
$$

Lemma 8 is used with $E_x = \tfrac{L}{2} d(\tilde x^\ast, x)^2 + e$. Then the term
$2 \eta \|\nabla_x f(\tilde x, y)\|^2 E_x^{-1}$ of the constant $C^x$ is at most
$\tfrac{289}{16}$, whatever the distance is, and $d(\tilde x^\ast, x)^2 \le 2R^2$ bounds the
term with the curvature. So $C^x \le \tfrac14$ by the lemma on the precision. The quantity
$\tfrac12 E_x \Delta$ of Lemma 8 has the part $\tfrac{L}{4} \Delta\, d(\tilde x^\ast, x)^2$,
which the negative multiple of $d(\tilde x^\ast, x)^2$ absorbs, and the part $\tfrac12 e \Delta$,
which disappears as $e \to 0$. No error term is left: the errors are relative to the distances
$d(\tilde x^\ast, x)$ and $d(\tilde y^\ast, y)$, which vanish at a saddle point.

```{prf:theorem} RIODA without constraints, convex-concave functions
:label: thm-riemannian-implicit-optimism-rioda-unconstrained-convex
:enumerator: 5

Let $M$ and $N$ satisfy the three comparison inequalities for $\kappa_{\min} \le 0$ and
$\kappa_{\max} \le 0$ and have exponential maps. Let $f$ be convex-concave on $X \times Y$ with
$L$-Lipschitz partial gradients and a saddle point $(x^\ast, y^\ast)$. Let $R \gt 0$ with
$A_0 = d(x_0, x^\ast)^2 + d(y_0, y^\ast)^2 \le R^2$, and let $X$ and $Y$ contain the closed
balls of radius $3R$ around $x^\ast$ and $y^\ast$. For a run of RIODA with $\eta = 1/(4L)$ and
the precisions $\varepsilon_t = \varepsilon^{\mathrm u}(2 (t + 2)^2)$, and all $t$,

$$
\begin{aligned}
& A_t \le 2 A_0 , \qquad d(\tilde x_t, x^\ast) \le 3R , \quad d(\tilde y_t, y^\ast) \le 3R , \\
& (t + 1) \bigl( f(\bar x_t, y^\ast) - f(x^\ast, \bar y_t) \bigr) \le 4 L A_0 .
\end{aligned}
$$

In particular $f(\bar x_t, y^\ast) - f(x^\ast, \bar y_t) \le \epsilon$ as soon as
$t + 1 \ge 4 L A_0/\epsilon$.
```

```{prf:theorem} RIODA without constraints, strongly convex-concave functions
:label: thm-riemannian-implicit-optimism-rioda-unconstrained-strongly-convex
:enumerator: 5

In the same situation let $f$ be strongly convex-concave on $X \times Y$ with modulus $\mu$,
$0 \lt \mu \le L$. For a run of RIODA with $\eta = 1/(4L)$ and the precision
$\varepsilon^{\mathrm u}(8L/\mu)$ in every round, and all $t$,

$$
\begin{aligned}
A_t & \le \Bigl( 1 + \frac{\mu}{16 L} \Bigr)^{-t} A_0 , \qquad
d(\tilde x_t, x^\ast) \le 3R , \quad d(\tilde y_t, y^\ast) \le 3R , \\
f(\tilde x_t, y^\ast) - f(x^\ast, \tilde y_t)
  & \le 2 L \Bigl( 1 + \frac{\mu}{16 L} \Bigr)^{-t} A_0 .
\end{aligned}
$$

In particular, for $\epsilon \gt 0$, $f(\tilde x_t, y^\ast) - f(x^\ast, \tilde y_t) \le \epsilon$
as soon as $t \ge \tfrac{17 L}{\mu} \ln \tfrac{2 L A_0}{\epsilon}$. If
$\ln \tfrac{2 L R^2}{\epsilon} \ge \tfrac{2\mu}{L}$, this holds as soon as
$t + 1 \ge \tfrac{17 L}{\mu} \ln \tfrac{2 L R^2}{\epsilon}$.
```

The proof of these two estimates is an induction over the rounds. If $A_t \le 2 R^2$, the lemma on one step applies to
round $t$, with $\Delta_t = (t + 2)^{-2}$ for $\mu = 0$ and $\Delta_t = \tfrac{\mu}{16 L}$ for
$\mu \gt 0$. Against the saddle point its left side is nonnegative. For $\mu = 0$ this gives
$(t + 1)(t + 3) A_{t+1} \le (t + 2)^2 A_t$, hence $(t + 2) A_t \le 2 (t + 1) A_0$ for all $t$;
for $\mu \gt 0$ it gives $(1 + \tfrac{\mu}{16 L}) A_{t+1} \le A_t$. In both cases
$A_{t+1} \le 2 A_0 \le 2 R^2$, which closes the induction. The rates follow as for constrained
problems, now without the terms in $\epsilon$. The round with index $t$ is the round $t + 1$
of the paper. The extra condition in the last sentence of the second theorem can be removed.

```{prf:lemma} Distance and gap of the played pair
:label: lem-riemannian-implicit-optimism-played-gap
:nonumber:

Write $(p,q)$ for the saddle and $(a,b)$ for the played pair. For any admissible round with
$\eta=1/(4L)$ and $2\eta\varepsilon\le1/16$, if the saddle has positive-radius neighborhoods
in $X,Y$, then, writing $A=d(x,p)^2+d(y,q)^2$,

$$
d(a,p)^2+d(b,q)^2\le\tfrac{15}{8}A,\qquad f(a,q)-f(p,b)\le\tfrac{15}{16}L A.
$$

For the exact primal hint $z$, the nearby-minimizer estimate gives
$d(z,x)^2+\tfrac34 d(z,p)^2\le d(x,p)^2+\tfrac14 d(y,q)^2$. Use
$d(a,p)\le d(z,p)+d(z,x)/4$, square and add the symmetric inequality. The partial gradients
at the saddle vanish by interior optimality, so smoothness gives the second bound.
```

```{prf:theorem} Theorem 5 with the completed-round exponent
:label: thm-riemannian-implicit-optimism-strong-horizon
:nonumber:

For the strongly convex-concave run above let $N=i+1\ge1$. The precision may even use
a radius $\rho_t$ in place of $R$ if, whenever $A_t\le2R^2$, each exact hint's squared
displacement from its center is at most $2\rho_t^2$. Then

$$
f(a_i,q)-f(p,b_i)\le (1+\mu/(16L))^{-N}L A_0.
$$

For every $\epsilon>0$ it suffices that $N\mu\ge17L\log(L A_0/\epsilon)$; when $A_0=0$ the
gap is already zero. Indeed $15/16\le(1+\mu/(16L))^{-1}$ absorbs the missing round.
This argument needs no completeness hypothesis or particular inner algorithm.
```

The theorems are about runs over the sets $X$ and $Y$. For $X = M$ and $Y = N$ this is the
method without constraints, for a function that is convex-concave with Lipschitz gradients on
the whole spaces. For closed balls around the saddle point of radius at least $3R$ it is the
method with these balls as constraints; by the proposition the exact proximal points of a
round then have distance at most $2R$ and $\tfrac{21}{8} R$ from the saddle point, so they are
interior points of the balls.

## The min-max method with exact updates

```{prf:lemma} One step of RIODA with exact updates
:label: lem-riemannian-implicit-optimism-rioda-exact-step
:nonumber:

Let $M$ and $N$ satisfy the two cosine inequalities. Let $f$ be strongly convex-concave on
$X \times Y$ with modulus $\mu \ge 0$, with $L$-Lipschitz partial gradients, and let
$\eta L \le 1$. Let $(x, y) \in X \times Y$, let $\tilde x$ and $x^+$ be proximal points of $x$
over $X$ for $f(\cdot, y)$ and for $f(\cdot, \tilde y)$, and let $\tilde y$ and $y^+$ be
proximal points of $y$ over $Y$ for $-f(x, \cdot)$ and for $-f(\tilde x, \cdot)$. Then for all
$(u, v) \in X \times Y$

$$
f(\tilde x, v) - f(u, \tilde y) \le \frac{1}{2\eta} \Bigl( d(x, u)^2 + d(y, v)^2
  - (1 + \mu\eta) \bigl( d(x^+, u)^2 + d(y^+, v)^2 \bigr) \Bigr) .
$$
```

```{prf:theorem} Exact updates, convex-concave functions
:label: thm-riemannian-implicit-optimism-rioda-exact-convex
:nonumber:

Let $f$ be convex-concave on $X \times Y$ with $L$-Lipschitz partial gradients, and let
$\eta L \le 1$. For a run of RIODA with exact updates, all $(u, v) \in X \times Y$ and all $t$,

$$
(t + 1) \bigl( f(\bar x_t, v) - f(u, \bar y_t) \bigr)
  \le \frac{d(x_0, u)^2 + d(y_0, v)^2}{2\eta} .
$$
```

```{prf:theorem} Exact updates, against a saddle point
:label: thm-riemannian-implicit-optimism-rioda-exact-saddle
:nonumber:

Let $f$ be strongly convex-concave on $X \times Y$ with modulus $\mu \ge 0$, with
$L$-Lipschitz partial gradients, let $\eta L \le 1$, and let $(x^\ast, y^\ast)$ be a saddle
point. For a run of RIODA with exact updates and all $t$,

$$
A_t \le (1 + \mu\eta)^{-t} A_0 , \qquad
f(\tilde x_t, y^\ast) - f(x^\ast, \tilde y_t) \le \frac{(1 + \mu\eta)^{-t} A_0}{2\eta} .
$$
```

With exact updates the inequality of a step ([](#lem-riemannian-implicit-optimism-step-exact))
leaves over $-\tfrac{1}{2\eta} ( d(\tilde x, x^+)^2 + d(\tilde x, x)^2 )$ for the player of $x$
and the same for the player of $y$. The two optimism terms are at most
$\tfrac{L}{2}$ times the sum of these four squared distances, so they are absorbed as soon as
$\eta \le 1/L$. There are no error terms, the squared distance to a saddle point contracts by
the factor $(1 + \mu\eta)^{-1}$ in every round, and the sum of the gaps telescopes for every
comparator.

## Implementing the updates

An update of RIOD or of RIODA asks for a point of $X$ at which the value of a proximal problem
is within $\varepsilon\, d(x, q)^2$ of its minimum, where $q$ is the exact proximal point. The
paper computes such points with the composite method of @martinezrubio2024convergence, which
is formalized in
[Convergence and trade-offs in Riemannian gradient descent and Riemannian proximal point](../riemannian-gd-proximal-point/index.md).
For a function $h$ that is $L$-smooth with the gradient $\tilde g$, and a function $\psi$, a
*step of the composite method* for $h + \psi$ from $z \in X$ is a minimizer over $X$ of

$$
w \mapsto \langle \tilde g(z), \log_z w \rangle + \tfrac{L}{2}\, d(z, w)^2 + \psi(w) .
$$

A step uses one gradient of $h$. It is itself a minimization problem, for a function in which
$h$ no longer occurs; that such a minimizer exists is not proved here.

```{prf:corollary} The warm start of the composite method
:label: cor-riemannian-implicit-optimism-composite-warm-start
:enumerator: 23

Let $h$ be g-convex and $L$-smooth on $X$, and let $z'$ be a step of the composite method for
$F = h + \psi$ from $z \in X$. Then for every $w \in X$

$$
F(z') - F(w) \le \tfrac{L}{2}\, d(z, w)^2 .
$$
```

```{prf:corollary} Distance to the minimizer after a composite step
:label: cor-riemannian-implicit-optimism-composite-nonexpansive
:enumerator: 24

In the same situation let $X$ be geodesically convex, let $F$ be strongly geodesically convex
on $X$ with modulus $\mu$, and let $x^\ast$ minimize $F$ over $X$. Then

$$
\mu\, d(z', x^\ast)^2 \le L\, d(z, x^\ast)^2 .
$$

In particular, for $0 \lt L \le \mu$ a step does not increase the distance to $x^\ast$.
```

```{prf:proof} of [](#cor-riemannian-implicit-optimism-composite-warm-start) and [](#cor-riemannian-implicit-optimism-composite-nonexpansive)
:nonumber:

By smoothness, $F(z')$ is bounded above by the value of the composite model at $z'$ plus
$h(z)$. By minimality we can replace the model value by its value at $w$, and convexity bounds
$h(z) + \langle \tilde g(z), \log_z w \rangle$ by $h(w)$. For the second assertion take $w = x^\ast$
and use quadratic growth $F(z') - F(x^\ast) \ge (\mu/2) d(z', x^\ast)^2$.
```

```{prf:definition} A regularizer with a lower shelf outside the ball
:label: def-riemannian-implicit-optimism-shelf
:nonumber:

Let $s(y)$ be $y^2/2$ for $|y|\le11/10$, then linear in $|y|$ down to $1/100$ at
$|y|=6/5$, and constant at $1/100$ thereafter.
```

```{prf:proposition} Corollary 24 fails for the unrestricted model
:label: prop-riemannian-implicit-optimism-composite-escape
:nonumber:

Take $h=0$, $\psi=s$, $L=\mu=1$, $z=1$, $X=[-11/10,11/10]$. The regularizer is continuous,
nonnegative, uniquely minimized at zero and strongly convex with modulus one on $X$.
Yet $s(y)+(1-y)^2/2$ has its unique whole-line minimum at $6/5$, of value $3/100$.
The distance to zero increases. Over $X$ the step is $1/2$, as allowed by the corrected
corollary. Its being interior does not identify it with the whole-line step.
```

```{prf:definition} The composite method for a proximal problem
:label: def-riemannian-implicit-optimism-composite-prox-run
:nonumber:

A *run of the composite method for the proximal problem* of $x$ for $h$ is a sequence
$z_0, z_1, \dots$ with $z_0 = x$ in which $z_{s+1}$ is a step of the composite method from
$z_s$ for $h$ and $\psi = \tfrac{1}{2\eta} d(\cdot, x)^2$.
```

```{prf:proposition} The composite method for a proximal problem
:label: prop-riemannian-implicit-optimism-composite-prox-rate
:nonumber:

Let $M$ satisfy the lower cosine inequality for $\kappa_{\max} \le 0$. Let $h$ be g-convex and
$L$-smooth on $X$, $L \gt 0$, let $x \in X$, and let $q$ be the proximal point of $x$ for $h$.
For a run $z_0, z_1, \dots$ of the composite method for this proximal problem and all $s$,
the point $z_s$ lies in $X$,

$$
d(z_s, q)^2 \le (L\eta)^s\, d(x, q)^2 ,
$$

and with $H = h + \tfrac{1}{2\eta} d(\cdot, x)^2$ and
$\theta = \min\{ \tfrac{1}{4 L \eta}, \tfrac12 \}$

$$
H(z_{s+1}) - H(q) \le \frac{L}{2}\, \min\bigl\{ (1 - \theta)^s ,\; (L\eta)^s \bigr\}\, d(x, q)^2 .
$$
```

```{prf:proof} of [](#prop-riemannian-implicit-optimism-composite-prox-rate)
:nonumber:

For $\kappa_{\max} \le 0$ the function $H$ is strongly geodesically convex with modulus $1/\eta$,
whatever the lower curvature bound is. Iterating the distance bound of Corollary 24 with
$\mu = 1/\eta$ gives the first inequality. The first step from $x$ gives
$H(z_1) - H(q) \le \tfrac{L}{2} d(x, q)^2$ by Corollary 23. From there the gap contracts by
$1 - \theta$ per step, by Proposition 5 of @martinezrubio2024convergence in the
[corrected form](../riemannian-gd-proximal-point/index.md#prop-riemannian-gd-proximal-point-composite-rate).
The other bound follows by applying Corollary 23 at $z_s$ and using the distance estimate.
```

In contrast, gradient descent on all of $H$ would incur the geometric factor $\zeta$ in the
smoothness constant.

```{prf:lemma} A criterion with the gradient
:label: lem-riemannian-implicit-optimism-prox-gradient-criterion
:nonumber:

Let $M$ satisfy the two cosine inequalities, with $\kappa_{\max} \le 0$. Let $h$ be g-convex on
$X$ with the gradient $\tilde g$, let $q$ be the proximal point of $x$, and let
$\varepsilon \ge 0$. If $a \in X$ and

$$
\bigl\| \tilde g(a) - \tfrac1\eta \log_a x \bigr\|^2
  \le \frac{\varepsilon\, d(x, a)^2}{\eta + 2 \eta^2 \varepsilon} ,
$$

then $H(a) \le H(q) + \varepsilon\, d(x, q)^2$.
```

```{prf:proof} of [](#lem-riemannian-implicit-optimism-prox-gradient-criterion)
:nonumber:

Write $w = \tilde g(a) - \eta^{-1} \log_a x$ and $\gamma = H(a) - H(q)$. The strong convexity
inequality at $a$ and Young's inequality give $\gamma \le (\eta/2) \|w\|^2$. Quadratic growth
at $q$ gives $d(a,q)^2 \le 2\eta\gamma$. The hypothesis thus gives

$$
2(1 + 2\eta\varepsilon)\gamma \le \varepsilon\,d(x,a)^2
 \le 2\varepsilon\,d(x,q)^2 + 4\eta\varepsilon\gamma .
$$

Subtracting the common term gives the claim.
```

This test is sufficient even with constraints; it evaluates the gradient of $H$ at the
candidate and does not ask for its minimizer. The step-count tests below are different:
they certify accuracy for the composite method without requiring the proximal gradient to
vanish at a constrained minimizer.

```{prf:corollary} Implementing RIOD
:label: cor-riemannian-implicit-optimism-riod-implement
:enumerator: 2

Let $M$ satisfy the lower cosine inequality for $\kappa_{\max} \le 0$. Let the loss $\ell$ and
the hint $\tilde\ell$ be g-convex and $L$-smooth on $X$, $L \gt 0$, let $x \in X$, and let
$z_0, z_1, \dots$ and $z'_0, z'_1, \dots$ be runs of the composite method for the proximal
problems of $x$ for $\tilde\ell$ and for $\ell$. Let $\varepsilon \gt 0$ and
$\theta = \min\{ \tfrac{1}{4L\eta}, \tfrac12 \}$. If

$$
\theta\, \tau \ge \ln \frac{L}{2\varepsilon} \qquad\text{and}\qquad
\theta\, \tau' \ge \ln \frac{L}{2\varepsilon} ,
$$

then the points $z_{\tau + 1}$ and $z'_{\tau' + 1}$, with the two exact proximal points, are a
step of RIOD from $x$ with the precision $\varepsilon$.
```

Indeed, $(1-\theta)^\tau \le e^{-\theta\tau}$ in the proximal rate bound. Thus an update takes
$\tau + 1$ steps with $\tau = \max\{0, \lceil \max\{4 L \eta, 2\} \ln \tfrac{L}{2\varepsilon}
\rceil\}$, and every step uses one gradient. The lower curvature bound enters only through
the precision $\varepsilon_t$, inside the logarithm.

```{prf:definition} A round of RIODA with the composite method
:label: def-riemannian-implicit-optimism-composite-round
:nonumber:

Let $\eta = 1/(4L)$. A *round of RIODA with the composite method* from $(x, y)$, with
$\tau + 1$ steps, consists of runs $z^a$ and $z^b$ of the composite method for the proximal
problems of $x$ for $f(\cdot, y)$ and of $y$ for $-f(x, \cdot)$, with the points
$\tilde x = z^a_{\tau + 1}$ and $\tilde y = z^b_{\tau + 1}$; of runs $z^x$ and $z^y$ for the
proximal problems of $x$ for $f(\cdot, \tilde y)$ and of $y$ for $-f(\tilde x, \cdot)$; and of
the exact proximal points of these four problems.
```

```{prf:corollary} Implementing RIODA
:label: cor-riemannian-implicit-optimism-rioda-implement
:enumerator: 4

Let $M$ and $N$ satisfy the lower cosine inequality for $\kappa_{\max} \le 0$. Let $f$ be
strongly convex-concave on $X \times Y$ with modulus $\mu \ge 0$, with $L$-Lipschitz partial
gradients, $L \gt 0$. For a round of RIODA with the composite method from
$(x, y) \in X \times Y$ with $\tau + 1$ steps, the points $\tilde x$, $\tilde y$,
$x^+ = z^x_{\tau+1}$ and $y^+ = z^y_{\tau+1}$ are a step of RIODA with $\eta = 1/(4L)$ and the
precision $\varepsilon$, as soon as

$$
\frac{L}{2}\, 4^{-\tau} \le \varepsilon .
$$
```

```{prf:lemma} The numbers of steps for the precisions of RIODA
:label: lem-riemannian-implicit-optimism-rioda-precision-steps
:nonumber:

Let $L \gt 0$ and $\kappa_{\min} \le 0$. For $E \gt 0$ and $0 \lt \Delta \le 1$, the condition
$\tfrac{L}{2} 4^{-\tau} \le \varepsilon(E, \Delta)$ holds as soon as

$$
4^{\tau} \ge \frac{1}{2\Delta} \Bigl( 40 + \frac{G^2}{L} \Bigl( E^{-1}
  + \frac{12\, |\kappa_{\min}|}{L} \Bigr) \Bigr) ,
$$

and for $c \ge 1$ the condition $\tfrac{L}{2} 4^{-\tau} \le \varepsilon^{\mathrm u}(c)$ holds as
soon as $4^{\tau} \ge 4 c\, ( 37 + 2385\, R^2 |\kappa_{\min}| )$. Call the right sides of
these tests $B_{\mathrm c}(G)$ and $B_{\mathrm u}(R)$, respectively, holding the other parameters fixed.
```

With $\eta = 1/(4L)$ the proximal problems have $L\eta = \tfrac14$, so the gap is bounded by
$\tfrac L2\,4^{-\tau} d(x,q)^2$ after $\tau+1$ steps. The number of steps is logarithmic in
the right side of the test. This is a geometric upper bound on the gap, not a claim that the
ratio of consecutive gaps is always at most $1/4$.

```{prf:corollary} The points of the composite method stay near the saddle point
:label: cor-riemannian-implicit-optimism-rioda-composite-iterates
:enumerator: 6

Let $M$ and $N$ satisfy the two cosine inequalities, with $\kappa_{\max} \le 0$. Let $f$ be
strongly convex-concave on $X \times Y$ with modulus $\mu \ge 0$, with $L$-Lipschitz partial
gradients, $L \gt 0$, and a saddle point $(x^\ast, y^\ast)$. Consider a round of RIODA with the
composite method from $(x, y) \in X \times Y$ with $R \ge 0$ and
$d(x, x^\ast)^2 + d(y, y^\ast)^2 \le 2 R^2$. Then for all $s$

$$
d(z^a_s, x^\ast) \le 4R , \quad d(z^b_s, y^\ast) \le 4R , \qquad
d(z^x_s, x^\ast) \le 5R , \quad d(z^y_s, y^\ast) \le 5R .
$$
```

The points of a run are at most as far from the exact proximal point as the starting point,
by the proposition on the rate, and the exact proximal point is near the saddle point by the
first lemma of the last section. This is the part of Corollary 6 of the paper that says that
the points of the subroutine stay in a ball.

The next results put the pieces together: the methods with all updates computed by the
composite method. The numbers of steps are given by stopping rules that the method can check.
They use the gradients of the hints at the played points, or the distances from the secondary
points to the played points, in the place of the bounds $G$ and $R$, which the method does not
need to know.

```{prf:theorem} RIOD with the composite method
:label: thm-riemannian-implicit-optimism-riod-composite
:nonumber:

In the situation of Theorem 1 let the losses $\ell_t$ also be $L$-smooth on $X$, $L \gt 0$. In
round $t$ let $z^t$ and $z'^t$ be runs of the composite method for the proximal problems of
$x_t$ for $\tilde\ell_t$ and for $\ell_t$, let $\tilde x_t = z^t_{\tau_t + 1}$ be played and
$x_{t+1} = z'^t_{\tau_t + 1}$, where

$$
\theta\, \tau_t \ge \ln\Bigl( 4 L \eta\, \max\bigl\{ 4 ,\; (t + 2)^2 \bigl( 15 + 8\eta^2 L^2
  + 2 \eta^2\, \|\tilde g_t(\tilde x_t)\|^2\, ( D^{-2} + 48\, |\kappa_{\min}| ) \bigr) \bigr\}
  \Bigr)
$$

with $\theta = \min\{ \tfrac{1}{4L\eta}, \tfrac12 \}$. Then for every $u \in X$ and every $n$

$$
\sum_{t \lt n} \bigl( \ell_t(\tilde x_t) - \ell_t(u) \bigr)
  \le \frac{3 D^2}{2\eta} + \eta \sum_{t \lt n} \|g_t(\tilde x_t) - \tilde g_t(\tilde x_t)\|^2 .
$$
```

```{prf:theorem} RIODA with the composite method
:label: thm-riemannian-implicit-optimism-rioda-composite
:nonumber:

In the situation of Theorem 3 for convex-concave functions, let every round be a round of
RIODA with the composite method from $(x_t, y_t)$ with $\tau_t + 1$ steps, with
$x_{t+1} = z^{x,t}_{\tau_t + 1}$ and $y_{t+1} = z^{y,t}_{\tau_t + 1}$, where

$$
4^{\tau_t} \ge \frac{(t + 2)^2}{2} \Bigl( 40 + \frac{G_t^2}{L} \Bigl( \frac{6}{\epsilon}
  + \frac{12\, |\kappa_{\min}|}{L} \Bigr) \Bigr) , \qquad
G_t = \max\bigl\{ \|\nabla_x f(\tilde x_t, y_t)\| ,\; \|\nabla_y f(x_t, \tilde y_t)\| \bigr\} .
$$

Then for all $t$

$$
(t + 1) \bigl( f(\bar x_t, y^\ast) - f(x^\ast, \bar y_t) \bigr) \le 4 L A_0 + \frac{\epsilon}{4} .
$$
```

```{prf:theorem} RIODA without constraints, with the composite method
:label: thm-riemannian-implicit-optimism-rioda-unconstrained-composite
:nonumber:

In the situation of Theorem 5 for convex-concave functions, let every round be a round of
RIODA with the composite method from $(x_t, y_t)$ with $\tau_t + 1$ steps, with
$x_{t+1} = z^{x,t}_{\tau_t + 1}$ and $y_{t+1} = z^{y,t}_{\tau_t + 1}$, where

$$
4^{\tau_t} \ge 8\, (t + 2)^2 \bigl( 37 + 2385\, \rho_t^2\, |\kappa_{\min}| \bigr) , \qquad
\rho_t = \max\bigl\{ d(x_t, \tilde x_t) ,\; d(y_t, \tilde y_t) \bigr\} .
$$

Then all points of the runs for the hints are within $4R$ of the saddle point, all points of
the runs for the losses within $5R$, and for all $t$

$$
(t + 1) \bigl( f(\bar x_t, y^\ast) - f(x^\ast, \bar y_t) \bigr) \le 4 L A_0 .
$$
```

```{prf:theorem} Strongly convex-concave RIODA with the composite method
:label: thm-riemannian-implicit-optimism-rioda-strongly-convex-composite
:nonumber:

In the situation of [](#thm-riemannian-implicit-optimism-rioda-strongly-convex), let the updates
be composite rounds as above, and let $G_t$ be the maximum of the two hint gradient norms at
the played points. Use $4^{\tau_t} \ge B_{\mathrm c}(G_t)$ with $E=\epsilon/4$ and
$\Delta=\min\{(t+2)^{-2},\mu/(16L)\}$. Then, with $r=(1+\mu/(16L))^{-1}$ and $A_t$ the squared
distance of the secondary points to the saddle point,

$$
A_t \le r^t A_0 + \frac{\epsilon}{8L}, \qquad
f(\tilde x_t,y^\ast)-f(x^\ast,\tilde y_t) \le 2Lr^t A_0 + \frac{5\epsilon}{16} .
$$

The played gap is at most $\epsilon$ if $(t+1)\mu \ge 17L\ln(4LA_0/\epsilon)$.
```

```{prf:theorem} Strongly convex-concave RIODA without constraints, with the composite method
:label: thm-riemannian-implicit-optimism-rioda-unconstrained-strongly-convex-composite
:nonumber:

In the situation of [](#thm-riemannian-implicit-optimism-rioda-unconstrained-strongly-convex), let
the updates be composite rounds and use $4^{\tau_t} \ge B_{\mathrm u}(\rho_t)$ with $c=8L/\mu$,
where $\rho_t$ is the maximum distance from a secondary point to its played point. The inner
iterates for the hints stay within $4R$, and for the losses within $5R$, of the corresponding
saddle point coordinates. For $r=(1+\mu/(16L))^{-1}$,

$$
A_t \le r^t A_0, \qquad f(\tilde x_t,y^\ast)-f(x^\ast,\tilde y_t) \le 2Lr^t A_0 .
$$

For $\epsilon\gt0$, the played gap is at most $\epsilon$ if $t\mu\ge17L\ln(2LA_0/\epsilon)$,
or if $(t+1)\mu\ge17L\ln(2LR^2/\epsilon)$ and $\ln(2LR^2/\epsilon)\ge2\mu/L$.
```

For RIOD and constrained RIODA the bound $G$ in the precision is replaced by the corresponding
hint gradient norm bound at the played points; the regret and rate proofs allow it to depend
on the round. For unconstrained RIODA the played point is within $\tfrac14 d(x_t,\tilde x_t^\ast)$
of the exact proximal point. Thus $d(x_t,\tilde x_t^\ast)^2 \le 2\rho_t^2$, which is enough to
use $\rho_t$ in the precision in place of $R$. The next two results show that these tests are
met after finitely many steps whenever the subroutine steps and exact proximal points exist.

```{prf:lemma} A finite stopping budget for RIOD
:label: lem-riemannian-implicit-optimism-riod-composite-stopping
:nonumber:

Let $z$ be a composite proximal run for a hint with $L$-Lipschitz gradient $\tilde g$, starting
at $x \in X$, with $L, \eta \gt 0$. Let $D$ bound $d(a,x)$ for all $a \in X$. In the step-count
test of [](#thm-riemannian-implicit-optimism-riod-composite), replace
$\|\tilde g(z_{\tau+1})\|$ by $\|\tilde g(x)\| + LD$. The resulting right side is a constant
in $\tau$, so the new test holds for some finite $\tau$. Whenever it holds, the original test holds.
```

All iterates of the composite run lie in $X$, and the Lipschitz bound on the transported
gradient gives $\|\tilde g(z_s)\| \le \|\tilde g(x)\| + Ld(z_s,x)$. The right side of the
test is nondecreasing in the gradient norm.

```{prf:lemma} Finite stopping budgets for RIODA
:label: lem-riemannian-implicit-optimism-rioda-composite-stopping
:nonumber:

Let $M$ and $N$ satisfy the lower cosine inequality for $\kappa_{\max}\le 0$, and let $f$ be
convex-concave with $L$-Lipschitz partial gradients, $L \gt 0$. Start the two hint runs $z^a,z^b$
from $(x,y)\in X\times Y$, with exact proximal points and $\eta=1/(4L)$. At a candidate step
$\tau+1$, use the gradient bound $G_\tau$ and displacement $\rho_\tau$ defined as in the
composite theorems, evaluated at $z^a_{\tau+1},z^b_{\tau+1}$. Write
$G_0^{\mathrm{start}}=\max\{\|\nabla_x f(x,y)\|,\|\nabla_y f(x,y)\|\}$.
For $E,\Delta\gt0$ and $c\ge1$, the test $B_{\mathrm c}(G_\tau)\le4^\tau$ holds whenever
$B_{\mathrm c}(3G_0^{\mathrm{start}}/2)\le4^\tau$, and the test $B_{\mathrm u}(\rho_\tau)\le4^\tau$
holds whenever $B_{\mathrm u}(G_0^{\mathrm{start}}/(2L))\le4^\tau$. Both sufficient budgets
are finite and depend only on quantities at the start of the round.
```

```{prf:proof} of [](#lem-riemannian-implicit-optimism-rioda-composite-stopping)
:nonumber:

Consider one of the hints, with gradient $\tilde g$, starting point $x$ and proximal point $q$.
Quadratic growth of its proximal objective at $q$ gives $d(x,q)^2/\eta \le h(x)-h(q)$.
By convexity this is at most $\|\tilde g(x)\|d(x,q)$, hence $d(x,q) \le \eta\|\tilde g(x)\|$,
also when $x=q$. The proximal rate gives $d(z_s,q)\le d(x,q)$, so
$d(x,z_s)\le2\eta\|\tilde g(x)\|$. Lipschitzness of the gradient gives
$\|\tilde g(z_s)\|\le(1+2L\eta)\|\tilde g(x)\|$. With $\eta=1/(4L)$, the two constants are
$1/(2L)$ and $3/2$. Apply the bounds to each player and use monotonicity of the tests in the
nonnegative variables $G$ and $\rho$. The powers $4^\tau$ are unbounded.
```

Thus the adaptive rules can be checked as the hint runs progress, or given an explicit
sufficient budget from the first hint gradients. Once the hint points are chosen, the loss
runs use the same budget. Neither a global gradient bound nor a distance to the saddle
point is used by these tests.

```{prf:proposition} The gap and the gradient
:label: prop-riemannian-implicit-optimism-gradient-gap
:enumerator: 11

Let $\phi$ be $L$-smooth with a gradient $g$ that is $L$-Lipschitz on the closed ball of radius
$2 d(\bar x, x^\ast)$ around a point $x^\ast$ with $g(x^\ast) = 0$ that minimizes $\phi$ over
the ball, $L \gt 0$. Let $x^+$ be the gradient step from $\bar x$ with the step size $1/L$,
$\log_{\bar x} x^+ = -\tfrac1L g(\bar x)$. Then $x^+$ lies in the ball, and

$$
\frac{1}{2L}\, \|g(\bar x)\|^2 \le \phi(\bar x) - \phi(x^+) \le \phi(\bar x) - \phi(x^\ast) .
$$
```

### Projected gradient on the proximal objectives

The projected alternative in Corollaries 2 and 4 uses the warm-start bound and contraction
from [Accelerated methods for Riemannian min-max optimization](../riemannian-min-max-acceleration/index.md).
Write $F_x(v)=h(v)+d(v,x)^2/(2\eta)$ and let $q$ minimize $F_x$ on $X$. Assume $X$ is
geodesically convex, $d(v,x)\le D$ on $X$, and the hint or loss $h$ is convex with an
$L$-transport-Lipschitz gradient $g$. The inner results use the two cosine inequalities
and a nonpositive upper curvature bound, not the Hessian bound.

```{prf:definition} A projected run for a scalar proximal solve
:label: def-riemannian-implicit-optimism-projected-prox
:nonumber:

Use the projected method for $F_x$ with field $g(v)-\eta^{-1}\log_v x$ and inner step
$s=(L+\zeta_D/\eta)^{-1}$. The first iterate is the center $x$. Denote the projected
iterates by $u_i$ and the trials before projection by $z_i$.
```

```{prf:definition} Observed coefficient for relative accuracy
:label: def-riemannian-implicit-optimism-projected-coefficient
:nonumber:

Set $R_i=d(u_i,z_i)$ and $\theta(R)=1-\min\{1,s/(\eta\zeta_R)\}$. The coefficient after
$n+1$ steps is $C_n=\tfrac{\zeta_{R_0}}{2s}\prod_{i=1}^{n}\theta(R_i)$.
```

```{prf:definition} A certified projected solve
:label: def-riemannian-implicit-optimism-projected-certification
:nonumber:

A projected run from the center with $n+1$ rounds passes the test at precision $\varepsilon$
if $C_n\le\varepsilon$. Neither the proximal minimizer nor its distance to the center
is used in this test.
```

```{prf:lemma} Relative proximal gap and a uniform bound on the coefficient
:label: lem-riemannian-implicit-optimism-projected-relative
:nonumber:

Let $R=s(\|g(x)\|+LD+D/\eta)$. At every candidate $u_{n+1}$ in the run,
$$
0\le C_n\le\theta(R)^n\frac{\zeta_R}{2s},\qquad
F_x(u_{n+1})-F_x(q)\le C_n d(x,q)^2 .
$$
```

The proximal first-order bounds give the moduli $1/\eta$ and $1/s$. The triangle inequality
and transported Lipschitz bound give $d(u_i,z_i)\le R$. Use the actual radius in the
warm-start estimate and each contraction, and monotonicity of $\zeta_R$ for the uniform bound.

```{prf:lemma} Soundness of the observed test
:label: lem-riemannian-implicit-optimism-projected-criterion
:nonumber:

A certified projected solve returns a feasible point with proximal gap at most
$\varepsilon d(x,q)^2$. This also works when $x=q$.
```

```{prf:definition} A logarithmic inner budget
:label: def-riemannian-implicit-optimism-projected-budget
:nonumber:

For $G\ge\|g(x)\|$ put $R_G=s(G+LD+D/\eta)$. The logarithmic test on the number $n$ of
rounds after the warm start is
$$
\log\frac{\zeta_{R_G}}{2s\varepsilon}\le \frac{s}{\eta\zeta_{R_G}}n .
$$
```

```{prf:proposition} A uniform budget implies certification
:label: prop-riemannian-implicit-optimism-projected-log-accuracy
:nonumber:

At positive precision $\varepsilon$, the logarithmic budget implies the observed
coefficient test. The bound $G$ is only on the gradient at the starting point.
```

```{prf:lemma} The logarithmic budget is finite
:label: lem-riemannian-implicit-optimism-projected-budget-exists
:nonumber:

For $D,L,G\ge0$, $\eta\gt0$ and positive precision, a finite natural number $n$ satisfies
the budget, since the slope $s/(\eta\zeta_{R_G})$ is strictly positive.
```

```{prf:lemma} Stopping with the observed precision of RIOD
:label: lem-riemannian-implicit-optimism-riod-projected-stopping
:nonumber:

Evaluate the precision of round $t$ at the hint-gradient norm at the current candidate.
For the finite budget, take $G=\|g(x)\|$ and evaluate the same precision at $G+LD$.
The budget certifies the observed test because the precision decreases with the norm
bound. After accepting the hint, the loss solve uses the accepted precision as a fixed tolerance.
```

```{prf:corollary} A RIOD step from projected solves
:label: cor-riemannian-implicit-optimism-riod-projected-step
:nonumber:

Two certified projected solves from the same center, one for the hint and one for the
loss at the accepted precision, form a step of RIOD. They may take different numbers of rounds.
```

```{prf:definition} A certified projected round of RIODA
:label: def-riemannian-implicit-optimism-rioda-projected-round
:nonumber:

Use one hint solve in each coordinate to produce the played pair, then one loss solve in
each coordinate against that pair. The four projected runs must pass the same precision
test and can have independent inner lengths.
```

```{prf:lemma} Stopping with the observed precision of constrained RIODA
:label: lem-riemannian-implicit-optimism-rioda-projected-stopping
:nonumber:

At $\eta=1/(4L)$ use a shared budget with $G$ the maximum of the two partial gradient
norms at the secondary pair. The corrected constrained precision at $G+LD$ is a positive
lower bound for the precision observed at the hint candidates. Thus a finite common
budget certifies the hint pair. The two loss budgets can then use the accepted precision
and their own starting partial gradients.
```

```{prf:corollary} A RIODA step from projected solves
:label: cor-riemannian-implicit-optimism-rioda-projected-step
:nonumber:

For convex–concave or strongly convex–concave slices with Lipschitz partial gradients,
a certified projected round with the four exact proximal minimizers as witnesses
is a step of RIODA. This supplies the inexact-update hypotheses of the outer theorems when
each round is certified.
```

(rioda-plain)=
## Plain gradient descent without constraints

What if we have partial gradients but no subproblem solver? The following implementation of
Corollary 6 takes ordinary exponential steps. It needs no projections, objective values,
proximal points, saddle or initial distance bound. The proof constructs its exact proximal
witnesses **over the region of regularity**. They need not minimize over the whole space.

### Why a local model suffices

```{prf:definition} Plain gradient descent
:label: def-riemannian-implicit-optimism-gd
:nonumber:

For a tangent field $g$, a number $K\ge1$ and a starting point $x$, set $u_0=x$ and
$u_{j+1}=\exp_{u_j}(-g(u_j)/K)$. No membership test is made.
```

```{prf:theorem} Descent and confinement from the initial gradient
:label: thm-riemannian-implicit-optimism-gd-rate
:nonumber:

Suppose $F$ has the first-order lower model with modulus one on $X$ and the upper model
with constant $K$ only on $\bar B(x,B)\subseteq X$, with the same field $g$ and
$B\ge 2\|g(x)\|$. In a space with an exponential map, for every $j$,

$$
\begin{aligned}
u_j&\in\bar B(x,B),\qquad F(u_j)\le F(x),\\
F(u_j)-F(z)&\le(1-1/K)^j\|g(x)\|^2/2\quad(z\in X),\\
\|g(u_j)\|^2&\le K(1-1/K)^j\|g(x)\|^2.
\end{aligned}
$$
```

```{prf:proof} of [](#thm-riemannian-implicit-optimism-gd-rate)
:nonumber:

At a boundary point the lower model at $x$ gives $F\ge F(x)-B\|g(x)\|+B^2/2\ge F(x)$.
Suppose an iterate $u$ inside the ball with $F(u)\le F(x)$ were to reach or cross its
boundary. A fraction $0<t\le1$ of the step would land on the boundary. The upper model
**at this intermediate point**, not at a possibly exterior endpoint, gives a decrease of at
least $(t/K)(1-t/2)\|g(u)\|^2>0$. This is impossible. Zero gradient gives a constant step,
including at radius zero. Now use full-step descent and
$F(u)-F(z)\le\|g(u)\|^2/2$ to obtain the rate. Taking the next iterate for $z$ in the gap
estimate bounds the gradient.
```

```{prf:theorem} An exact witness without a compact domain
:label: thm-riemannian-implicit-optimism-gd-limit
:nonumber:

In a complete ambient metric space, the same sequence converges to a minimizer $z$ of $F$
over $X$, with $d(z,x)\le\|g(x)\|$. Indeed,
$d(u_i,u_j)\le\|g(u_i)\|+\|g(u_j)\|$ gives a Cauchy sequence. Its limit belongs to the
closed ball; the lower model there and the gap estimate identify the minimum. The set $X$
need not itself be closed or bounded.
```

```{prf:definition} Inner budget
:label: def-riemannian-implicit-optimism-inner-steps
:nonumber:

For $t>0$ use $n(K,t)=\lceil K\log(8K/t)\rceil_+$, where the ceiling is in the nonnegative
integers. This ensures $K(1-1/K)^n\le t/8$.
```

```{prf:theorem} Solving a proximal problem with plain gradients
:label: thm-riemannian-implicit-optimism-plain-solve
:nonumber:

Let $X$ be geodesically convex and $h$ convex with $L$-Lipschitz gradient $g$ there.
Assume completeness, an exponential map and the two cosine comparisons with lower curvature
bound $\kappa$ and nonpositive upper bound. Let $\gamma>0$, $\gamma L\le1/4$,
$0<\gamma\varepsilon\le1/2$, $B\ge2\gamma\|g(x)\|$, $\bar B(x,B)\subseteq X$ and
$K\ge\max\{1,\gamma L+\zeta_\kappa(B)\}$. Apply plain descent from $x$ to

$$
F(u)=\gamma h(u)+\tfrac12 d(u,x)^2,\qquad g_F(u)=\gamma g(u)-\log_u x.
$$

Every iterate stays within $2\gamma\|g(x)\|$ of $x$. After at least
$n(K,\gamma\varepsilon)$ updates the point $u$ satisfies

$$
\|g(u)-\gamma^{-1}\log_u x\|^2\le
\frac{\varepsilon d(x,u)^2}{\gamma+2\gamma^2\varepsilon}.
$$

There is an exact proximal point $z$ over $X$ with $d(z,x)\le\gamma\|g(x)\|$ and the
**unscaled** proximal gap is at most $\varepsilon d(x,z)^2$.
```

To see why the budget uses only the requested precision and $K$, write
$t=\gamma\varepsilon$, $s=\gamma\|g(x)\|$, $a=\|g_F(u)\|$, $d=d(x,u)$. The rate gives
$a^2\le ts^2/8$, and Lipschitzness gives $s\le a+5d/4$. Thus $a\le s/4$, $s\le2d$ and
$(1+2t)a^2\le t d^2$. No division by a displacement is needed.

### Four solves with two pilot queries

Both oracles return partial gradients of $f$. A call to either costs one. We charge every
inner update once, in addition to two pilot queries, without assuming reuse of the pilots
as first inner gradients. Arithmetic, comparisons, norms, exponential and logarithm maps,
and geodesic averages are not charged. This is a mathematical query count, not the running
time of a numerical implementation of real arithmetic.

```{prf:definition} The observed radius
:label: def-riemannian-implicit-optimism-radius
:nonumber:

At the current secondary pair $(x,y)$ take $\gamma=1/(4L)$ and query
$r=\gamma\max\{\|\nabla_x f(x,y)\|,\|\nabla_y f(x,y)\|\}$. Both pilots are charged even
if $r=0$.
```

```{prf:definition} A common budget for the four solves
:label: def-riemannian-implicit-optimism-budget
:nonumber:

With $\kappa=\kappa_{\min}\le0$ and $c\ge1$, put
$K=1/4+\zeta_\kappa(3r)$ and $m=c(37+2385r^2|\kappa|)$. Use the unconstrained precision
with $r$ in place of $R$, namely $\varepsilon=L/(8m)$. The number of updates **per solve** is
$n=n(K,\gamma\varepsilon)=\lceil K\log(256Km)\rceil_+$.
```

```{prf:definition} RIODA after the pilots
:label: def-riemannian-implicit-optimism-advance
:nonumber:

Let $P(w)$ be the result of $n$ plain updates from $x$ for $f(\cdot,w)$ with proximal
center $x$. Define $Q(z)$ similarly from $y$ for $-f(z,\cdot)$, negating the second oracle.
Compute the played points $a=P(y)$, $b=Q(x)$, then the new secondary points
$x^+=P(b)$, $y^+=Q(a)$. The loss solves restart from the original centers, not the hints.
The charge including the pilots is $2+4n$.
```

```{prf:definition} Locality of the four paths
:label: def-riemannian-implicit-optimism-paths
:nonumber:

For every inner index, each hint iterate is within $2r$ of its own center and each loss
iterate within $3r$. This property refers even to continuations beyond the paid prefix.
```

In the rest of this section $M,N$ are complete, have exponential maps and satisfy the
three comparisons for $\kappa\le0$ and upper curvature bound zero. The *local assumptions*
are geodesic convexity of $X,Y$, $L>0$, modulus $\mu\ge0$ for the two minimizing slices
of $f$ and $-f$, and the four partial-gradient Lipschitz bounds with constant $L$ on
$X\times Y$. These are the assumptions called `Regular` in the statements.

```{prf:theorem} Corollary 6, one computed round
:label: thm-riemannian-implicit-optimism-play
:nonumber:

If $\bar B(x,3r)\subseteq X$ and $\bar B(y,3r)\subseteq Y$, the four paths are local and
the computed round, charged $2+4n$, is a step of RIODA over $X,Y$ for the indicated
precision. All four exact proximal witnesses exist and each exact hint moves at most $r$.
Indeed, after the hints move at most $2r$, each starting loss gradient has norm at most
$r/\gamma+2Lr$, so twice its scaled norm is at most $3r$.
```

For a whole run, `Region` adds $\mu\le L$, a saddle $(p,q)$ over $X,Y$ and $R>0$ such that
$\bar B(p,3R)\subseteq X$ and $\bar B(q,3R)\subseteq Y$. Put
$A_i(u,v)=d(x_i,u)^2+d(y_i,v)^2$, $A_i=A_i(p,q)$ and assume $A_0\le R^2$.
Neither the sets nor the saddle nor $R$ enter the recursion.

```{prf:lemma} The pilot is controlled by the secondary pair
:label: lem-riemannian-implicit-optimism-pilot
:nonumber:

At every feasible pair $8r^2\le d(x,p)^2+d(y,q)^2$. The saddle is interior, so its partial
gradients vanish. The two Lipschitz estimates for each partial gradient give
$4r\le d(x,p)+d(y,q)$. Thus if $A_i\le2R^2$, then $r_i\le R/2$ and the radius-$3r_i$ balls
about the two centers lie in the radius-$3R$ balls about the saddle coordinates.
```

```{prf:definition} The charged run
:label: def-riemannian-implicit-optimism-plain-run
:nonumber:

Start at $(x_0,y_0)$ with count zero. At round $i$, use the two pilots and the common
budget with $c_i$, store the played pair $(a_i,b_i)$ and secondary pair $(x_{i+1},y_{i+1})$,
and add the round charge. The initial played fields are placeholders only.
```

```{prf:proposition} Exact count for a prefix
:label: prop-riemannian-implicit-optimism-exact-cost
:nonumber:

After $N$ completed rounds the count is $Q_N=\sum_{i<N}(2+4n_i)$, with $n_i$ evaluated at
the pilots of the actual run. This identity needs no regularity or accuracy argument.
```

(rioda-prices)=
### How the total cost depends on curvature

Write $Z=\zeta_\kappa(R)$ and $H(C)=\log(400000\,C Z^3)$.

```{prf:lemma} Two bounds for the price of a round
:label: lem-riemannian-implicit-optimism-budget-bound
:nonumber:

If $0\le r\le R/2$ and $1\le c\le C$, then

$$
2+4n\le 6+8ZH(C),\qquad 2+4n\le6+(5+12r\sqrt{-\kappa})H(C).
$$

Indeed $K\le2Z$, $K\le5/4+3r\sqrt{-\kappa}$ and $m\le634CZ^2$. The first bound is
uniform. The second keeps the dependence on the observed radius.
```

For the analysis use a schedule of $c_i\ge1$, $0<\Delta_i\le1$, $\Delta_i^{-1}\le2c_i$
and weights $w_i\ge1$, $w_0\le2$, with
$w_{i+1}=w_i(1+\mu/(8L)-\Delta_i)$. This is `Schedule` in the statements. Only $c_i$ is
needed to compute the rounds.

```{prf:theorem} Locality for the whole run and a uniform price
:label: thm-riemannian-implicit-optimism-run-spec
:nonumber:

For every $i$, $w_i A_i\le w_0 A_0$. All four paths are local, with
$3r_i+d(x_i,p)\le3R$ and $3r_i+d(y_i,q)\le3R$. If $c_i\le C$ for $i<N$, then
$Q_N\le N(6+8ZH(C))$. These conclusions are simultaneous: no feasible trajectory or
accuracy certificate is supplied as input.
```

```{prf:lemma} A decrease that pays for the pilots
:label: lem-riemannian-implicit-optimism-credit
:nonumber:

In the [unconstrained step inequality](#lem-riemannian-implicit-optimism-rioda-unconstrained-step)
we may add $L r^2/16$ to the left side. This applies to any certified step, with a precision
radius $\rho$ satisfying $d(\tilde x^\ast,x)^2,d(\tilde y^\ast,y)^2\le2\rho^2$; the pilot
$r$ need not equal $\rho$.
```

```{prf:proof} of [](#lem-riemannian-implicit-optimism-credit)
:nonumber:

When absorbing the error in the reduction, the coefficient of each squared exact hint
displacement is at most $L(2\bar\epsilon+2C-1+\Delta/4)\le-L/8$. Denote these displacements
by $d_x,d_y$. Interior optimality gives exact hint gradient norms $4Ld_x,4Ld_y$.
Lipschitzness therefore gives $r\le(5/4)\max\{d_x,d_y\}$, hence $r^2\le2(d_x^2+d_y^2)$.
```

```{prf:theorem} Comparison with terminal distance and pilot terms
:label: thm-riemannian-implicit-optimism-comparison-credit
:nonumber:

For every feasible $(u,v)$,

$$
\sum_{i<N} w_i\bigl(f(a_i,v)-f(u,b_i)+Lr_i^2/16\bigr)
\le 2L\bigl(w_0 A_0(u,v)-w_N A_N(u,v)\bigr).
$$

Multiply the step bound by $w_i$ and telescope. Taking $(u,v)=(p,q)$ at each step
makes the left side nonnegative and proves the energy invariant used for the next round.
```

```{prf:corollary} Weighted comparison of the outputs
:label: cor-riemannian-implicit-optimism-weighted
:nonumber:

For $N\ge1$, let $(\bar a_w,\bar b_w)$ be the recursive geodesic averages of the played
points with weights $w_i$. They are feasible and for every feasible $(u,v)$,

$$
\Big(\sum_{i<N} w_i\Big)\bigl(f(\bar a_w,v)-f(u,\bar b_w)\bigr)
\le2L\bigl(w_0 A_0(u,v)-w_N A_N(u,v)\bigr).
$$

This is Jensen's inequality for the two slices. Individual gaps against arbitrary
comparators need not be nonnegative.
```

```{prf:theorem} Summing the observed radii
:label: thm-riemannian-implicit-optimism-weighted-radii
:nonumber:

The saddle comparison and weighted Cauchy–Schwarz give, for every $N$,

$$
\sum_{i<N} w_i r_i^2\le32w_0A_0,\qquad
\Big(\sum_{i<N} r_i\Big)^2\le32w_0 A_0\sum_{i<N}w_i^{-1}.
$$

The radius-dependent part of the price therefore grows at most as the square root of the
sum of the inverse weights, not proportionally to the number of rounds.
```

### Convex-concave and strongly convex-concave outputs

```{prf:theorem} Two convex-concave outputs from one run
:label: thm-riemannian-implicit-optimism-plain-convex
:nonumber:

For $\mu=0$ take $c_i=2(i+2)^2$, $\Delta_i=(i+2)^{-2}$ and $w_i=(i+2)/(i+1)$.
For $N\ge1$ the uniform average $(\bar a,\bar b)$ and the weighted average are feasible and

$$
N\bigl(f(\bar a,q)-f(p,\bar b)\bigr)\le4L A_0,\qquad
N\bigl(f(\bar a_w,v)-f(u,\bar b_w)\bigr)\le4L A_0(u,v)\quad (u\in X,\ v\in Y).
$$

The first follows since the per-round gaps against the saddle are nonnegative and $w_i\ge1$.
The second is comparator-dependent, not a finite uniform gap on an unbounded domain.
Both averages use the same gradient calls, at most $N(6+8ZH(2(N+1)^2))$.
```

```{prf:theorem} Amortized convex-concave query count
:label: thm-riemannian-implicit-optimism-convex-cost
:nonumber:

For the same schedule $\sum_{i<N}r_i\le8R\sqrt N$, so

$$
Q_N\le6N+\bigl(5N+96\sqrt N\,Z\bigr)H(2(N+1)^2).
$$

In particular take $N=\max\{1,\lceil4LA_0/\epsilon\rceil\}$ for the uniform saddle comparison.
The polynomial part is $N+Z\sqrt N$ rather than $Z^2 N$ in the plain-gradient estimate of
the paper. The displayed count includes the ceiling overhead.
```

```{prf:definition} Amortized strong-case budget
:label: def-riemannian-implicit-optimism-strong-cost
:nonumber:

For $0<\mu\le L$ write

$$
S(N)=6N+\bigl(5N+288\sqrt{L/\mu}\, Z\bigr)H(8L/\mu).
$$
```

```{prf:lemma} The radii have a finite total in the strong case
:label: lem-riemannian-implicit-optimism-radius-sum
:nonumber:

Take $c_i=8L/\mu$, $\Delta_i=\mu/(16L)$, $w_i=(1+\mu/(16L))^i$. Then
$\sum_{i<N}r_i\le24\sqrt{L/\mu}\,R$ for every $N$: the inverse weights sum to at most
$1+16L/\mu\le17L/\mu$. In particular the curvature term in $S(N)$ is additive and
independent of $N$ outside the logarithm.
```

```{prf:theorem} Last play and full gap in the strong case
:label: thm-riemannian-implicit-optimism-plain-strong
:nonumber:

Let $d=(1+\mu/(16L))^{-1}$ and $N=i+1$. The count satisfies $Q_N\le S(N)$, the played
pair is feasible and

$$
f(a_i,q)-f(p,b_i)\le d^N L A_0,\qquad
f(a_i,v)-f(u,b_i)\le d^i\frac{8L^2}{\mu}A_0\quad (u\in X,\ v\in Y).
$$

The second bound is uniform even without a diameter bound. Moving to the played pair
changes each partial gradient norm by at most $4Lr_i$, so the gradient test below at that
pair gives at most $64L^2r_i^2/\mu$. Now use $8r_i^2\le A_i\le d^i A_0$.
```

(rioda-monitor)=
### Stopping without the initial distance

```{prf:lemma} A full-gap test from the pilots
:label: lem-riemannian-implicit-optimism-pilot-gap
:nonumber:

At any feasible secondary pair of a game with $\mu>0$,

$$
f(x,v)-f(u,y)\le 16L^2r^2/\mu\qquad(u\in X,\ v\in Y).
$$

The two strong lower models bound the gap by the sum of the squared partial gradient
norms divided by $2\mu$. This test does not require the saddle.
```

```{prf:definition} The monitored algorithm
:label: def-riemannian-implicit-optimism-monitor
:nonumber:

At a secondary pair query the two pilots. If $16L^2r^2/\mu\le\epsilon$, stop, charge two
and return **this secondary pair**, not the previous play. Otherwise pass the radius to the
four solves with $c=8L/\mu$, whose price already includes the pilots. After success every
further call leaves the state, count and success flag unchanged.
```

```{prf:theorem} A full $\epsilon$-saddle with an observable stopping rule
:label: thm-riemannian-implicit-optimism-monitor
:nonumber:

For $\epsilon>0$ the monitored run stops after $k\le n$ completed rounds if either

$$
n\mu\ge17L\log\!\left(1+\frac{32L A_0}{\epsilon}\right)
\quad\text{or}\quad
n\mu\ge17L\log\!\left(\frac{2L^2 A_0}{\mu\epsilon}\right).
$$

These are analysis bounds, not inputs; if $A_0=0$ the first test succeeds immediately.
The state follows the unmonitored run through $k$, then freezes at the successful test
with exact charge $Q_k+2\le S(n)+2$. The returned pair is feasible and
$f(x_k,v)-f(u,y_k)\le\epsilon$ simultaneously for all $u\in X$, $v\in Y$.
```

```{prf:proof} of [](#thm-riemannian-implicit-optimism-monitor)
:nonumber:

The second condition forces success at index $n$ at the latest by the energy bound.
For the first, if every test through index $n$ failed, then
$\epsilon\sum_{i=0}^n w_i\le(16L^2/\mu)\sum_{i=0}^n w_i r_i^2\le512 L^2 A_0/\mu$.
But $\mu\sum_{i<n}w_i=16L(w_n-1)$, and the first condition gives
$\epsilon(w_n-1)\ge32LA_0$. The additional positive term at $n$ is impossible. Thus the
condition number need not occur inside the stopping logarithm. Take the first successful
index and use the pilot test there.
```

(rioda-domains)=
## When local and global proximal points differ

The next examples are on two real lines. In each, $L=R=1$, the saddle is $(0,0)$ and the
initial secondary pair is $(0,1)$. Write $X=Y=[-8,8]$. The gradient fields in the local
algorithm agree with the partial derivatives on this square; their extensions outside
it do not matter.

```{prf:definition} A bilinear game on the square
:label: def-riemannian-implicit-optimism-exterior
:nonumber:

Set $f(x,y)=xy-(|x|-8)_+^4 y^2$, with $s_+=\max\{0,s\}$. On the square use the partial
gradients $y,x$.
```

```{prf:proposition} No whole-line first proximal point
:label: prop-riemannian-implicit-optimism-exterior-failure
:nonumber:

The saddle is global and the local assumptions hold with $\mu=0$. Nevertheless
$f(x,1)+2x^2$ is unbounded below, so Algorithm 2 cannot use a whole-line first primal
hint minimizer.
```

```{prf:corollary} A local run on the same game
:label: cor-riemannian-implicit-optimism-exterior-repair
:nonumber:

The plain gradient run is defined, and its weighted output stays in the square. For every
$N\ge1$ and $u,v\in[-8,8]$ it satisfies $N(f(\bar a_w,v)-f(u,\bar b_w))\le580$,
since $4(8^2+9^2)=580$.
```

```{prf:definition} A distant perturbation
:label: def-riemannian-implicit-optimism-bump
:nonumber:

Let $B(x)=1000(1-(x-10)^2)_+^4$. It vanishes off $(9,11)$ and $B(10)=1000$.
```

```{prf:definition} A strongly convex-concave game on the square
:label: def-riemannian-implicit-optimism-trap
:nonumber:

Set $f(x,y)=(x^2-y^2)/2-B(x)y^2$. On the square the gradients are $x,-y$.
```

```{prf:theorem} Whole-space runs exist, including exact runs
:label: thm-riemannian-implicit-optimism-trap-run
:nonumber:

The saddle is global, and $f$ has unit strong moduli and Lipschitz constants on the square.
There is an infinite exact whole-space run from $(0,1)$, admissible for every nonnegative
tolerance schedule. In particular both unconstrained schedules have precisions in $[0,1/8]$.
For any primal center $x$, the unperturbed proximal minimizer is $4x/5$. Minimize over the
compact interval containing that point and $[9,11]$: no exterior point can do better.
The dual subproblem is a positive quadratic after changing sign.
```

```{prf:theorem} Every first play violates confinement and the one-round bounds
:label: thm-riemannian-implicit-optimism-trap-failure
:nonumber:

In **every** whole-space run from $(0,1)$ with $\eta=1/4$ and $\varepsilon_0\le1/8$,
$a_0>9$ and $f(a_0,0)-f(0,b_0)>32$. Both Theorem 5 horizons can equal one:
$\lceil6/6\rceil=1$ for the convex target $6$ and
$\lceil17\log(2/(39/20))\rceil=1$ for the strong target $39/20$.
The one-point uniform average and the first play coincide, and both targets fail.
```

```{prf:proof} of [](#thm-riemannian-implicit-optimism-trap-failure)
:nonumber:

The first primal hint objective is $(5x^2-1)/2-B(x)$. It is $-750.5$ at $10$ and at least
$-1/2$ outside $(9,11)$. Every exact minimizer $z$ therefore lies in that interval, and
the permitted slack is at most $z^2/8\le121/8$. It cannot make a point outside the interval
acceptable. The gap at the saddle is $(a_0^2+b_0^2)/2$.
```

```{prf:corollary} One round of the repaired method
:label: cor-riemannian-implicit-optimism-trap-repair
:nonumber:

On the very same game and initialization, one round of the plain gradient method at
$\mu=1$ plays in the square with saddle-comparison gap at most $16/17$. This method
solves the local proximal problems to relative accuracy, not the global ones above.
```

## In hyperbolic space

The results of this entry assume the comparison inequalities. For hyperbolic spaces they are
theorems: the entry [Spaces of constant curvature](../constant-curvature-spaces/index.md)
constructs hyperbolic space over an arbitrary real inner product space, in the hyperboloid
model, with an exponential map, and proves the three inequalities for it. With the distances
multiplied by $s \gt 0$ the space has the curvature $-1/s^2$. Thus the comparison hypotheses
are discharged there. The additional completeness needed to construct the plain solver is
separate. Two conditional results are stated explicitly for these spaces.

```{prf:corollary} RIODA in hyperbolic spaces
:label: cor-riemannian-implicit-optimism-rioda-hyperbolic-space
:nonumber:

Let $H$ and $H'$ be hyperbolic spaces of curvature $-1/s^2$ and $-1/s'^2$, of any dimensions,
and let $\kappa \le \min\{ -1/s^2, -1/s'^2 \}$. Let $X \subseteq H$ and $Y \subseteq H'$ be
geodesically convex, and let $f$ be convex-concave on $X \times Y$ with $L$-Lipschitz partial
gradients and a saddle point $(x^\ast, y^\ast)$. For a run of RIODA with $\eta = 1/(4L)$ and
the precisions for $\kappa_{\min} = \kappa$ and the target accuracy $\epsilon$, and all $t$,

$$
(t + 1) \bigl( f(\bar x_t, y^\ast) - f(x^\ast, \bar y_t) \bigr) \le 4 L A_0
  + \frac{\epsilon}{4} ,
$$

and $f(\bar x_t, y^\ast) - f(x^\ast, \bar y_t) \le \epsilon$ as soon as
$t + 1 \ge 8 L A_0/\epsilon$.
```

```{prf:corollary} RIODA without constraints in hyperbolic spaces
:label: cor-riemannian-implicit-optimism-rioda-unconstrained-hyperbolic-space
:nonumber:

Let $H$, $H'$ and $\kappa$ be as before. Let $X \subseteq H$ and $Y \subseteq H'$ be
geodesically convex, for instance the whole spaces, and let $f$ be convex-concave on
$X \times Y$ with $L$-Lipschitz partial gradients and a saddle point $(x^\ast, y^\ast)$. Let
$R \gt 0$ with $A_0 \le R^2$, and let $X$ and $Y$ contain the closed balls of radius $3R$
around $x^\ast$ and $y^\ast$. For a run of RIODA with $\eta = 1/(4L)$ and the precisions
$\varepsilon^{\mathrm u}(2 (t + 2)^2)$ for $\kappa_{\min} = \kappa$, and all $t$,

$$
d(\tilde x_t, x^\ast) \le 3R , \quad d(\tilde y_t, y^\ast) \le 3R , \qquad
(t + 1) \bigl( f(\bar x_t, y^\ast) - f(x^\ast, \bar y_t) \bigr) \le 4 L A_0 .
$$
```

The two spaces may have different curvatures and dimensions.

:::{admonition} Stronger than the paper
:class: tip

- **Theorem 1 with exact updates.** For exact updates the regret is at most
  $\tfrac{1}{2\eta} d(x_0, u)^2 + \tfrac{\eta}{2} \sum_t \|v_t\|^2$ with
  $v_t = g_t(\tilde x_t) - \tilde g_t(\tilde x_t)$, without a bound on the diameter of $X$ and
  without the Hessian bound
  ([](#thm-riemannian-implicit-optimism-exact-regret)). The paper states
  $\tfrac{3 D^2}{2\eta} + \eta \sum_t \|v_t\|^2$ for the method with inexact updates, which
  includes exact ones.
- **Theorems 1 and 7.** The losses need not be smooth: only their strong convexity with a
  gradient is used ([](#thm-riemannian-implicit-optimism-dynamic-sharp)). The paper assumes
  that losses and hints are $L$-smooth.
- **Theorem 3.** The bounds are stated for every round, with
  $A_0 = d(x_0, x^\ast)^2 + d(y_0, y^\ast)^2$ where the paper has the square $R^2$ of the sum of
  the two distances, and $A_0 \le R^2$
  ([](#thm-riemannian-implicit-optimism-rioda-convex),
  [](#thm-riemannian-implicit-optimism-rioda-strongly-convex)). The paper states the numbers
  of rounds; they follow.
- **Theorem 3, all comparators.** On sets of diameters $D_X$ and $D_Y$ the averages satisfy
  $f(\bar x_t, v) - f(u, \bar y_t) \le (4 L (D_X^2 + D_Y^2) + \epsilon/6)/(t + 1)$ for all
  $(u, v) \in X \times Y$, and no saddle point is assumed
  ([](#thm-riemannian-implicit-optimism-rioda-duality-gap)). The paper bounds the gap against
  a saddle point.
- **Theorem 3 with exact updates.** With exact updates every $\eta \le 1/L$ is allowed, where
  the paper has $\eta = 1/(4L)$. The averages satisfy
  $f(\bar x_t, v) - f(u, \bar y_t) \le \tfrac{d(x_0, u)^2 + d(y_0, v)^2}{2\eta (t + 1)}$ for all
  comparators, and the squared distance to a saddle point contracts by $(1 + \mu\eta)^{-1}$
  per round, where the paper has $(1 + \tfrac{\mu}{16 L})^{-1}$ for the method with inexact
  updates, which includes exact ones. Only the two cosine inequalities are used ([](#thm-riemannian-implicit-optimism-rioda-exact-convex),
  [](#thm-riemannian-implicit-optimism-rioda-exact-saddle)).
- **Theorem 5.** The played points stay in the balls of radius $3R$ around the saddle point,
  and for runs over these balls the function has to be convex-concave with Lipschitz gradients
  only there; the paper has the radius $8R$ in the statement and $7R$ in the proof. For
  convex-concave functions $4 L A_0/\epsilon$ rounds are enough, where the paper has
  $6 L R^2/\epsilon$, and the bounds hold for every round, with $A_0 \le R^2$
  ([](#thm-riemannian-implicit-optimism-rioda-unconstrained-convex),
  [](#thm-riemannian-implicit-optimism-rioda-unconstrained-strongly-convex)). For strong
  games the played gap is at most $LA_0(1+\mu/(16L))^{-N}$ after $N\ge1$ rounds, removing
  the factor two in the logarithm ([](#thm-riemannian-implicit-optimism-strong-horizon)).
- **Corollary 6, plain gradient.** All inner iterates stay within $3R$ instead of
  $R(13\zeta_{8R}+9)$. The charge for $N$ rounds, up to the displayed logarithms, is
  $N+\zeta_R\sqrt N$ in the convex case and $N+\zeta_R\sqrt{L/\mu}$ in the strong case,
  instead of $\zeta_R^2 N$ ([](#thm-riemannian-implicit-optimism-run-spec),
  [](#thm-riemannian-implicit-optimism-convex-cost), [](#thm-riemannian-implicit-optimism-plain-strong)).
  The weighted convex output compares with every feasible pair; in the strong case the
  pilots give a stopping rule for the full gap ([](#thm-riemannian-implicit-optimism-plain-convex),
  [](#thm-riemannian-implicit-optimism-monitor)).
- **Corollaries 2, 4 and 6.** The numbers of steps of the composite method are explicit. For
  RIODA the gap bound uses the geometric factor $1/4$, where display (39)
  of the paper uses $e^{-1/2}$
  ([](#prop-riemannian-implicit-optimism-composite-prox-rate),
  [](#cor-riemannian-implicit-optimism-rioda-implement)).
- **Corollaries 2 and 4, projected gradient.** The observed product uses the stronger
  contraction $1-\min\{1,s/(\eta\zeta_R)\}$, in place of the factor with a denominator
  four times larger in the decrement. The logarithmic budget needs only the initial
  gradient and a radius from the proximal center
  ([](#lem-riemannian-implicit-optimism-projected-relative),
  [](#prop-riemannian-implicit-optimism-projected-log-accuracy)).
- **Corollary 6.** All points of the composite method are within $5R$ of the saddle point,
  where the paper has $8R$ ([](#cor-riemannian-implicit-optimism-rioda-composite-iterates)).
  The criterion with the gradient holds over every geodesically convex set and needs no
  exponential map; the paper derives it for the problem without constraints
  ([](#lem-riemannian-implicit-optimism-prox-gradient-criterion)).
- **Theorem 7 with exact updates.** The dynamic regret with exact updates has
  $d(x_0, u_0)^2$ in place of $3 D^2$, $\tfrac{\eta}{2}$ in place of $\eta$ and
  $\tfrac{\mu}{2}$ in place of $\tfrac{\mu}{4}$, for every $\mu \ge 0$ and $\eta \gt 0$
  ([](#thm-riemannian-implicit-optimism-exact-dynamic)).
- **Theorem 7.** For inexact updates the coefficient improves from $\mu/4$ to $5\mu/12$
  for every $\eta>0$, with round-dependent hint bounds and only convexity required of the
  hints besides Lipschitz gradients ([](#thm-riemannian-implicit-optimism-dynamic-sharp)). The
  path length is $\sum_{t \lt N - 1} d(u_t, u_{t+1})$; the paper includes an extra term for a
  comparator after the last round.
- **Lemma 8.** The inequality holds for every $(u, v) \in X \times Y$, where the paper has the
  saddle point, and the coefficients of $d(\tilde x^\ast, x)^2$ and $d(\tilde y^\ast, y)^2$ are
  smaller by $4 \bar\epsilon/(2\eta)$ than in the statement of the paper
  ([](#lem-riemannian-implicit-optimism-reduction)). The proof of the paper gives this.
- **Proposition 9.** The constants are $\tfrac32$ and $\tfrac{33}{16}$, where the paper has
  $\tfrac94$ and $\tfrac{41}{16}$, with separate bounds for the two players and for the played
  points. The sets $X$ and $Y$ are arbitrary geodesically convex sets that contain the saddle
  point, where the paper has balls around it in which the constraints are not active, and the
  Lipschitz property of best responses is not used
  ([](#prop-riemannian-implicit-optimism-rioda-distances)).
:::

:::{note}
**Differences from the paper.**

- *The setting.* The paper works on a Hadamard manifold with sectional curvature in
  $[\kappa_{\min}, 0]$. Here $M$ is a geodesic space with the upper cosine inequality for
  $\kappa_{\min}$, the lower cosine inequality for some $\kappa_{\max} \le 0$ and, for inexact
  updates, the Hessian bound, through which the transported logarithm is Lipschitz
  (Proposition 18 of the paper).
- *The set.* For online regret a run contains its exact proximal points and $X$ is
  geodesically convex of diameter at most $D$, not necessarily compact. In the new plain
  min-max algorithm the exact proximal points are proved to exist on the regularity sets.
- *Smoothness of the hints.* The paper defines $L$-smoothness by the quadratic upper bound and
  uses, in the proof of Theorem 7, that the gradient of the hint is $L$-Lipschitz. Here the
  hint is g-convex with an $L$-Lipschitz gradient, which implies the quadratic bound
  ([core](../riemannian-optimization-core/index.md)).
- *The constant $G$.* The precision of Algorithm 1 has a Lipschitz constant of the losses and
  hints on $X$. What the proof uses is a bound on the norm of the gradient of the hint at the
  played point, and this is the hypothesis here.
- *Projected subroutine.* The proofs check relative accuracy and the outer step for
  finite projected runs. Points before and after projection are distinct pieces of data.
  The results neither compute the projection nor bound its evaluation cost.
- *Rounds.* Rounds are counted from zero, so $(t + 2)^2$ stands where the paper has
  $(t + 1)^2$. The hint of the first round is arbitrary; the paper sets it to zero.
- *Gradients.* A function comes with a field of tangent vectors that satisfies the first-order
  inequalities. The optimality condition of a proximal point for the loss is used in the form
  with a subgradient of the constrained problem, so no gradient of the loss at the exact
  proximal point is needed.
- *Min-max problems.* The function $f$ comes with two fields of partial gradients. The
  conditions of the paper on $f$ are the first-order inequalities for $f(\cdot, y)$ and
  $-f(x, \cdot)$ and the four Lipschitz conditions of the definition above. Both spaces
  satisfy the comparison inequalities for the same $\kappa_{\min}$ and $\kappa_{\max}$.
- *Lemma 8.* The original reduction retains $\mu\eta\le1$, unlike the strengthened online
  result. In RIODA
  $\eta = 1/(4L)$, and $\mu \le 4L$ is used. Both players have the same precision
  $\varepsilon$; the paper allows two precisions and works with the larger one.
- *The precision of Algorithm 2.* It is one function of the two parameters $E$ and $\Delta$
  of the analysis. The paper has the Lipschitz constant of $f$ in the place of $G$; the
  hypothesis here is the bound $G$ on the two partial gradients of the hints at the played
  points, which is what the proof uses. The paper requires
  $\max\{C_t^x, C_t^y\} + 5\bar\epsilon_t \le \tfrac14$; here $C_t^x, C_t^y \le \tfrac14$ is
  enough.
- *Theorem 3.* A saddle point is assumed to exist, as in the paper. The strongly
  convex-concave case has the hypothesis $\mu \le L$, which the paper uses in its display
  (27). The statements bound the gap for every round; the numbers of rounds of the paper are
  the last sentences of the two theorems, with the natural logarithm.
- *Theorem 5.* The paper runs the method without constraints and adds, in the proof, balls
  around the saddle point as constraints that are never active. Here the theorem is about
  runs over sets $X$ and $Y$ that contain the balls of radius $3R$ around the saddle point;
  the whole spaces and the balls themselves are two cases. The spaces have an exponential
  map, which a Hadamard manifold has; it is used for the gradient at an interior proximal
  point. The number $R$ is any positive number with $A_0 \le R^2$; the paper's
  $R = d(x_1, x^\ast) + d(y_1, y^\ast)$ works away from the saddle. The parameter $E_x$ of the analysis is
  $\tfrac{L}{2} d(x, \tilde x^\ast)^2 + e$ with $e \to 0$, where the paper has $e = 0$, which
  is not possible when $x = \tilde x^\ast$. The paper requires
  $\max\{C_t^x, C_t^y\} + 5\bar\epsilon_t \le \tfrac18$; here $C_t^x, C_t^y \le \tfrac14$ and
  $\bar\epsilon_t \le \tfrac1{16}$ are enough.
- *Proposition 9.* The precision of the played points is a hypothesis, because the exact
  proximal points for the losses depend on the played points.
- *Corollary 6, plain gradients.* This is a new schedule, not the inner stopping formula in
  the paper. The two pilot queries determine both the smoothness bound and the precision.
  The analysis uses completeness, supplied exponential maps, the ambient comparison
  inequalities and local assumptions on the game. Full gaps are over $X\times Y$, not over
  arbitrary extensions of $f$.
- *Corollaries 2, 4 and 6, composite method.* Here the numbers of steps are explicit;
  a step of the composite method is a relation, and that its minimizer exists is not proved.
  The rate theorems for the composite implementations have the stopping rules of the
  proofs of the paper as hypotheses on the numbers of steps $\tau_t$. The stopping
  lemmas give finite sufficient budgets from the hint gradients at the secondary points,
  under the same run assumptions. In a round of RIODA all four runs have the same number of steps.
- *Corollaries 23 and 24, Proposition 11.* The steps are taken over the set $X$, and the
  function $g$ of the composite method is an arbitrary real function for which the sum is
  strongly geodesically convex. In Proposition 11 the gradient is $L$-Lipschitz and the
  function is $L$-smooth on the ball; the paper uses both under the name of smoothness.
:::

## Existence on compact sets

The theorems take saddle points, proximal points, composite steps and projections as given
points with their defining properties. The paper works with compact geodesically convex sets,
and there these points exist. Proximal points, projections and composite steps exist by
[](#prop-riemannian-gd-proximal-point-proximal-exists),
[](#prop-riemannian-gd-proximal-point-projection-exists) and
[](#prop-riemannian-gd-proximal-point-composite-exists). Saddle points exist by the geodesic
Sion theorem ([](#cor-riemannian-min-max-acceleration-sion-convex-concave)).

```{prf:proposition} Saddle points on compact sets
:label: prop-riemannian-implicit-optimism-saddle-exists
:nonumber:

Let $X$ and $Y$ be compact, nonempty and geodesically convex, and let $f$ be convex-concave
on $X \times Y$ with partial gradients $g_x$, $g_y$ and modulus $\mu \ge 0$. Let $f$ be
lower semicontinuous in $x$ on $X$ and upper semicontinuous in $y$ on $Y$. Then $f$ has a
saddle point on $X \times Y$.
```

The first-order inequalities give convexity along geodesics, which is the hypothesis of the
Sion theorem. So on compact sets the saddle point in Theorem 3 is not an additional
assumption.

## Coverage

Covered: Algorithm 1 as a relation, Theorem 1 and Theorem 7 with the precision of the
algorithm, the inequality of one round with exact and with inexact updates, and the regret
bounds for exact updates. For min-max problems: Algorithm 2 as a relation, Lemma 8, Theorem 3
for convex-concave and for strongly convex-concave functions, with the precision of the
algorithm for constrained problems in the corrected form; the bound against all comparators
on bounded sets; Proposition 9 and the repaired Theorem 5 with the printed unconstrained
precision and proximal points over the regularity sets; exact updates; and Theorems 3 and
5 for problems on two hyperbolic spaces. For the implementation: Corollaries 2, 4 and 6 for
the composite method, with Corollaries 23 and 24, the criterion with the gradient from the
proof of Corollary 6, and Theorems 1, 3 and 5 (including the strongly convex-concave rates)
with adaptive composite updates and finite stopping budgets. The projected-gradient
alternatives in Corollaries 2 and 4 have relative accuracy certificates, finite local
stopping budgets, and connections to the outer step relations. The plain gradient alternative in
Corollary 6 has an actual recursion, local proximal existence, inner and outer invariants,
explicit gradient counts, both rates and an observable full-gap test for positive modulus.
The examples distinguish failure of precision calculations, nonattainment, and failure even
with attainment. Of the auxiliary results, Proposition 11 is here,
Proposition 22 is in
[Convergence and trade-offs in Riemannian gradient descent and Riemannian proximal point](../riemannian-gd-proximal-point/index.md),
and Propositions 10, 12, 14 and 18, Facts 15 and 19 and Corollary 16 are in the
[core](../riemannian-optimization-core/index.md), in the forms stated there.

On compact sets, saddle points exist
([](#prop-riemannian-implicit-optimism-saddle-exists)), and so do proximal points,
composite steps and projections.

Not covered: existence of composite steps and proximal points on sets that are not compact,
outside the local solver's hypotheses; computation of projections; finite-precision
computation; and the experiments.

## The formal statements at a glance

```{literalinclude} ../../lean/Lemmata/RiemannianOptimism/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/riemannian-implicit-optimism.md
```

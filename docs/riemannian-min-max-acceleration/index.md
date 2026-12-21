---
title: "Accelerated methods for Riemannian min-max optimization ensuring bounded geometric penalties [formalization]"
numbering:
  headings: false
---

```{include} ../_generated/provenance/riemannian-min-max-acceleration.md
```

:::{note}
This entry formalizes results of the paper *Accelerated Methods for Riemannian Min-Max
Optimization Ensuring Bounded Geometric Penalties* by David Martínez-Rubio, Christophe Roux,
Christopher Criscitiello and Sebastian Pokutta [@martinezrubio2025accelerated]. It covers
saddle-point existence (Theorem 3, Corollary 4 and Lemma 19), corrected extragradient
(Algorithm 3 and Proposition 5), projected gradient descent (Proposition 6 and Lemma 25),
Riemacon-SC (Algorithm 4, Theorem 7, Corollaries 8 and 22, Lemmas 20 and 21), and
alternating best responses (Algorithm 1, Theorem 9 and Corollary 27). For RAMMA and
RAMMA-WC (Algorithms 2 and 5, Definition 35), the entry gives corrected versions of
Theorems 10 and 13, including oracle budgets, and treats regularization and weak
stationarity (Corollary 12, Theorem 34 and Lemma 37). It also covers gap comparisons,
value functions and sensitivity (Lemmas 11, 36 and 40). Numbers refer to arXiv v2.
:::

:::{admonition} Errata
:class: warning

- **Theorem 3.** The two inner extrema in the displayed minimax equality need not exist
  at every feasible point; away from the optimizing slices use extended-real suprema and
  infima. The proof obtains finite certificates from the compact anchor levels and shows
  that the two optimizing slices attain their extrema at a saddle
  ([](#thm-riemannian-min-max-acceleration-sion),
  [](#cor-riemannian-min-max-acceleration-sion-values)).
- **Proof of Lemma 19.** Containment of the $\alpha$-sublevel does not imply containment of
  the $\beta$-sublevel for $\alpha\lt\beta$. The proof separates the entire $\beta$-sublevel
  into one of the disjoint endpoint sublevels before using upper semicontinuity and the
  slack between the thresholds ([](#lem-riemannian-min-max-acceleration-finite-separation)).
- **Algorithm 2.** Its printed shifts can leave the coupling larger than the threshold
  required by Theorem 9. For example, take $\xi=1$, $L_{xy}=1$ and
  $\mu_x=\mu_y=1/100$; the product of the shifted moduli is $1.21$, below $4L_{xy}^2=4$.
  Replacing $L_{xy}$ by $2L_{xy}$ in both shift maxima suffices and increases each shift
  by at most a factor of two ([](#prop-riemannian-min-max-acceleration-printed-shifts),
  [](#lem-riemannian-min-max-acceleration-corrected-shifts)). The prose immediately after
  Algorithm 2 puts an extra minus sign before the maximum defining $\psi$. As in the
  pseudocode, the minimized function is $\psi(y)=\sup_x[-g(x,y)]=-\inf_x g(x,y)$ for
  the primal proximal payoff $g$ ([](#lem-riemannian-min-max-acceleration-nested-dual-prox)).
- **Proof of Theorem 10, Lemmas 29–31 and the RAMMA parameter table.** A bound on the
  sum of *squared* distances is used in Lemma 29 as a bound on the sum of distances.
  The resulting outer tolerances can give twice the requested gap even with an exact
  final response ([](#prop-riemannian-min-max-acceleration-outer-test)). In applying
  Lemma 11(iv) in Lemmas 30 and 31, match the $x$-distance with the sensitivity of the
  **maximizing** response, and the $y$-distance with that of the **minimizing** response,
  using the moduli of the game being solved ([](#lem-riemannian-min-max-acceleration-distance-to-gap)).
  In Lemma 30 the choice of $\varepsilon_3$ drops the square on the shifted modulus
  that appears in the distance estimate. Even at zero coupling the proposed tolerances
  miss the displayed sufficient bound ([](#prop-riemannian-min-max-acceleration-middle-test)).
  The table's $\hat\varepsilon_1$ has denominator $4$ instead of $8$ and
  $\hat\varepsilon_3$ uses a reciprocal power instead of a positive power. The last
  distance budget does not in general meet Algorithm 4's test
  ([](#prop-riemannian-min-max-acceleration-table-test)). We use
  [](#lem-riemannian-min-max-acceleration-common-target) at both levels and charge all
  solves in [](#thm-riemannian-min-max-acceleration-ramma-cost).
- **Theorem 13 and Definition 35.** Changing only the primal shift does not ensure weak
  coupling. The shifted product can be $2.2$ when $4L_{xy}^2=4$. Keep the new primal
  shift and repair the dual one ([](#prop-riemannian-min-max-acceleration-weak-printed),
  [](#lem-riemannian-min-max-acceleration-weak-shift)). The middle problem minimizes
  $\max_x[-f(x,y)-d(x,c)^2/(2\gamma)]$, not the maximum with a positive penalty.
  The cost calculation must retain $\gamma^{-1}=3\max\{L_x,L_{xy}\}$: comparing
  $\rho$ with $L_{xy}$ does not permit replacing $L_x$ by $\rho$. The bound below
  uses the actual shift ([](#thm-riemannian-min-max-acceleration-weak-rate)).
- **Algorithm 5 and Theorem 34.** The proximal parameter must be positive, not zero.
  Start the loop at $x_0$ and sample among the $n$ pre-update points, as in the
  sum in the proof. Require $n\ge1$ even when the initial gap vanishes. In the
  second line of the descent calculation, subtract the approximate objective
  **including** its positive penalty; the printed signs differ on the two sides.
  The proof below compares the approximate proximal objective directly to the value
  at the center ([](#lem-riemannian-min-max-acceleration-weak-prox-residual-sum),
  [](#thm-riemannian-min-max-acceleration-prox-sample)).
- **Algorithm 3.** The uniform geodesic average, initialized at the probe with index $0$,
  must use weight $1/(t+1)$ for the probe with index $t\ge1$, not $1/t$. With the printed
  weight the first probe is discarded at $t=1$. The formal gap bound uses the uniform
  average of all the probes ([](#cor-riemannian-min-max-acceleration-rceg-average)).
- **Proposition 6.** The proof's factor $1-\mu/(4L\zeta_R)$ yields $4L\zeta_R/\mu$, not
  $2L\zeta_R/\mu$, in front of the logarithm by the stated exponential estimate. The formal
  proof keeps the strong convexity along the comparison geodesic and obtains the sharper factor
  $1-\min\{1,\mu/(L\zeta_R)\}$ for step size $1/L$
  ([](#prop-riemannian-min-max-acceleration-prgd-round)). Also, a Lipschitz constant of $f$
  restricted to $X$ need not bound the ambient gradient: on a horizontal unit segment,
  $f(u,v)=u^2/2+C v$ is $1$-Lipschitz but its gradient has a normal component of size $|C|$.
  The formal rate uses a trial-radius bound, with one way to supply it in
  [](#lem-riemannian-min-max-acceleration-prgd-radius).
- **Proof of Theorem 7.** The initial potential includes a nonnegative squared-distance term,
  so it is not bounded above by the initial objective gap alone. Summing the recurrence gives
  the bound $2(K+1)(1+c)\hat\varepsilon/c$ on the error term; the smaller printed coefficient
  $4\sqrt{\xi}K^{3/2}$ does not follow from that sum. The formal proof
  pays for the initial dual term from the proximal penalty and retains the exact error
  coefficient. The paper's tolerance and budget still suffice
  ([](#prop-riemannian-min-max-acceleration-sc-rate),
  [](#thm-riemannian-min-max-acceleration-sc-accuracy)).
- **Proof of Corollary 8.** The proximal center may lie outside $X$. The feasible diameter
  alone does not bound the smoothness of its squared-distance penalty: the proof uses the
  radius $2D$ from the center to $X$, giving $L'=L+\zeta_{2D}/\gamma$. The trial radius also
  uses a bound on the ambient gradient rather than a Lipschitz constant of $f|_X$
  ([](#lem-riemannian-min-max-acceleration-smooth-prox-fields),
  [](#lem-riemannian-min-max-acceleration-projected-absolute-prox)).
- **Proof of Theorem 9.** The bound on the new maximizing distance has a coefficient
  $1/16+17^2L_{xy}^2/(16^2\mu_x\mu_y)$. Squaring it cannot drop the cross term. The
  formal proof bounds the full squared two-coordinate update and obtains contraction
  by $1/2$ in place of $3/5$ ([](#lem-riemannian-min-max-acceleration-rabr-contract)).
- **Proof of Lemma 11(iii).** In the intermediate bound after the squared triangle inequality,
  the error term is $4\hat\varepsilon/\mu_x$, not $4\hat\varepsilon/\mu_x^2$, and the sensitivity
  coefficient is $2L_{xy}^2/\mu_x^2+1$, not $2L_{xy}^2/\mu_x+1$. The statement of the lemma
  already has the correct constants ([](#lem-riemannian-min-max-acceleration-approx-response)).
- **Proof of Corollary 12.** Both slices in the test at tolerance $\varepsilon/2$ must
  use the regularized payoff. The two regularization-bias terms are bounded using the
  distances of the *comparators* from the centers, not the distances of a fixed global
  saddle ([](#cor-riemannian-min-max-acceleration-regularized-accuracy)).
- **Lemmas 20 and 21.** The last quadratic-growth bound in the proof of Lemma 20 is missing
  a factor $1/2$; the stated model constant is correct
  ([](#lem-riemannian-min-max-acceleration-absolute-model)). The new energy in Lemma 21
  uses the new dual vector in both squared norms. The transport proof must use the mirror
  coefficient $\gamma+2/\mu$ in Algorithm 4, not $\gamma+4/\mu$. In the first change of base,
  $\xi-\zeta_{2D}$ gives $3(\xi-1)/4$, not $3(\xi-1)/2$, as the coefficient of the full
  difference of squared norms ([](#lem-riemannian-min-max-acceleration-sc-transport)).
- **Proofs of Lemmas 29–31, radii.** Clipping the transported vector does not put
  the new center in the feasible set. A penalty centered there can contribute
  $2D/\gamma$, not just $D/\gamma$, to a gradient bound. Use the same $2D$ radius
  for the smoothness estimate; it still gives a constant trial penalty after scaling
  ([](#lem-riemannian-min-max-acceleration-shift-bound),
  [](#lem-riemannian-min-max-acceleration-trial-penalty)).
- **Lemma 25.** The radius $\|g(x)\|/L$ is the distance from $x$ to the trial point *before*
  projection, not to the projected point. For example, on $[0,1]$ with $f(x)=x+x^2/2$ and step
  size $1$, the trial from $0$ is $-1$ and the projection returns to $0$
  ([](#lem-riemannian-min-max-acceleration-prgd-warm-start)).
- **Proof of Corollary 27.** The bound with $D^2$ in the warm-start error leaves the
  proximal distance in the logarithmic budget when the tolerance is relative to that
  distance. The formal proof projects the possibly infeasible center to initialize
  the inner run and keeps the distance factor on both sides, so the budget is uniform
  even when the exact solution and center coincide
  ([](#cor-riemannian-min-max-acceleration-relative-inner)).
- **Lemma 36, attainment.** The proof claims that compact superlevel sets at one $\tilde x$
  suffice to attain the maximum at every $x$. Compactness of the intersection of different
  slices' superlevel sets does not give compactness of an individual slice's superlevel set.
  [](#thm-riemannian-min-max-acceleration-one-slice) refutes the one-slice claim, and
  [](#lem-riemannian-min-max-acceleration-attainment) gives a sufficient condition for each slice.
  The convexity of the finite upper value is unaffected.
- **Lemma 40.** The response $x^*(y)$ minimizes $f(\cdot,y)$, not maximizes it
  ([](#def-riemannian-min-max-acceleration-min-response)).
:::

For $\min_{x\in X}\max_{y\in Y} f(x,y)$, a saddle point gives the same value whether the first
or second variable is optimized first. Away from the saddle, the two values can differ. The
acceleration analysis uses both that difference and distances to the saddle, and sometimes gets
only an approximate best response in one variable. The lemmas below connect these quantities.

The spaces and their tangent fields are those of
[Riemannian optimization: the core](../riemannian-optimization-core/index.md). We write $d$
for the distance in either factor, $\log$ for the logarithm and $\Gamma$ for transport. A saddle
point $(p,q)$ is a minimizing response to $q$ and a maximizing response to $p$. The min-max
lemmas below need no curvature comparisons. The optimization methods use the upper and
lower cosine inequalities. Projected gradient descent and Riemacon require a nonpositive
upper curvature bound; corrected extragradient uses an explicit comparison radius instead.
Absolute-accuracy Riemacon also uses the Hessian bound for the transported logarithm.

For the end-to-end results, see [the oracle model and recursions](#ramma-oracle-model),
[the weak method and its output law](#ramma-weak-output) and
[the query bounds](#ramma-query-bounds). The recursions compute their own subproblem
outputs. They are mathematical algorithms with supplied geometric operations and
projection oracles, not executable manifold implementations.

## Saddle-point existence

```{prf:definition} Geodesic quasiconvexity
:label: def-riemannian-min-max-acceleration-geodesic-quasiconvex
:nonumber:

Each feasible sublevel set $\{x\in X:g(x)\le b\}$ is geodesically convex.
```

```{prf:definition} Geodesic quasiconcavity
:label: def-riemannian-min-max-acceleration-geodesic-quasiconcave
:nonumber:

Each feasible superlevel set $\{y\in Y:g(y)\ge b\}$ is geodesically convex.
```

```{prf:lemma} A finite cover reduces to a single separating slice
:label: lem-riemannian-min-max-acceleration-finite-separation
:enumerator: 19

Let $Y$ be nonempty and geodesically convex. Suppose the slices on $X$ are lower
semicontinuous and geodesically quasiconvex, and the slices on $Y$ are upper semicontinuous
and geodesically quasiconcave. If for some $a\lt b$ and finite $F\subseteq Y$ every
$x\in X$ satisfies $b\lt f(x,y)$ for some $y\in F$, then a single $y_0\in Y$ satisfies
$a\lt f(x,y_0)$ for all $x\in X$.
```

```{prf:proof} of [](#lem-riemannian-min-max-acceleration-finite-separation)
:nonumber:

For two slices, their $b$-sublevels are disjoint and relatively closed. Each $b$-sublevel
along the joining geodesic is connected and lies in the union of the two endpoint sublevels,
by quasiconcavity. It therefore lies in just one side if nonempty. If all $a$-sublevels are
nonempty, the parameter interval is covered by two disjoint open sets: on each side there
is a point with payoff strictly below $b$. Upper semicontinuity gives openness, and the two
endpoints witness nonemptiness. This contradicts connectedness. For induction on the finite
cover, restrict $X$ to the first slice's sublevel at an intermediate threshold strictly between
$a$ and $b$. The other slices still cover that sublevel at $b$. Apply induction there, then
combine its separating slice with the first slice by the two-slice argument.
```

```{prf:theorem} Generalized geodesic Sion theorem
:label: thm-riemannian-min-max-acceleration-sion
:enumerator: 3

With the slice assumptions above, suppose that for some $x_0\in X$, $y_0\in Y$ all
feasible sublevels of $f(\cdot,y_0)$ and all feasible superlevels of $f(x_0,\cdot)$ are
compact. Then there is a feasible pair $(x_*,y_*)$ such that
$f(x_*,y)\le f(x_*,y_*)\le f(x,y_*)$ for all $(x,y)\in X\times Y$.
```

```{prf:proof} of [](#thm-riemannian-min-max-acceleration-sion)
:nonumber:

An upper certificate is a level $b$ with $f(x,y)\le b$ for some feasible $x$ and all
feasible $y$. Its least value is finite: the anchor row attains a maximum on a compact
nonempty superlevel, and the anchor column attains a minimum on a compact nonempty sublevel.
For each level strictly above the least upper threshold, the set of feasible points meeting
all slice inequalities is nonempty and closed inside the compact anchor sublevel. These
sets are nested, so their intersection attains the least threshold. Apply the same argument
to the negative transposed payoff for the greatest lower certificate.

If the two thresholds differ, choose $a\lt b$ strictly between them. The strict
$b$-superlevels cover $X$. Cover the compact $b$-sublevel of the anchor column by finitely
many of them and add the anchor itself to cover the rest of $X$. The finite separation lemma
then gives a lower certificate at $a$, a contradiction. At the common level, the two
certificate witnesses form a saddle point.
```

```{prf:corollary} Finite minimax value with possibly unbounded slices
:label: cor-riemannian-min-max-acceleration-sion-values
:nonumber:

At any saddle $(x_*,y_*)$, both $\inf_x\sup_y f(x,y)$ and $\sup_y\inf_x f(x,y)$ equal
$f(x_*,y_*)$, with the inner extrema taken in the extended reals. The two optimizing
slices attain their extrema at the saddle.
```

```{prf:lemma} Compactness from a single quadratic support
:label: lem-riemannian-min-max-acceleration-compact-sublevels
:nonumber:

On a closed set in a proper metric space, a lower semicontinuous function with a support
$g(u)\ge g(a)+\langle v,\log_a u\rangle+\mu d(a,u)^2/2$, with $\mu\gt0$, has compact
sublevels. Cauchy–Schwarz and a square give $g(u)\ge g(a)-\|v\|^2/\mu+\mu d(a,u)^2/4$.
```

```{prf:corollary} Saddle existence for convex–concave payoffs
:label: cor-riemannian-min-max-acceleration-sion-convex-concave
:enumerator: 4

Suppose the payoff is geodesically convex–concave on geodesically convex domains, with the
same semicontinuity assumptions as Theorem 3. On each side either the domain is compact,
or it is closed in a proper space and the anchor slice (with a minus sign on the maximizing
side) has a positive quadratic support at the anchor. Then there is a saddle point. This
includes the strongly convex–strongly concave case on closed domains in proper spaces,
and the case of one compact domain and one strongly convex or concave anchor slice.
```

## Best responses

```{prf:definition} Minimizing response
:label: def-riemannian-min-max-acceleration-min-response
:nonumber:

A point $a\in X$ is a minimizing response to $y$ if $f(a,y)\le f(u,y)$ for all $u\in X$.
```

```{prf:definition} Maximizing response
:label: def-riemannian-min-max-acceleration-max-response
:nonumber:

A point $b\in Y$ is a maximizing response to $x$ if $f(x,v)\le f(x,b)$ for all $v\in Y$.
```

```{prf:lemma} Sensitivity of the minimizing response
:label: lem-riemannian-min-max-acceleration-min-lipschitz
:enumerator: 40

Let $X$ be geodesically convex, $a$ a minimizing response to $y$ and $b$ one to $z$. The slice
at $y$ has the first-order strong convexity bound with modulus $\mu\gt0$ and gradient
$g(\cdot,y)$. Both slices have first-order smoothness bounds with their respective gradients. If
$\|g(b,y)-g(b,z)\|\le Ld(y,z)$, then $d(a,b)\le (L/\mu)d(y,z)$.
```

```{prf:proof} of [](#lem-riemannian-min-max-acceleration-min-lipschitz)
:nonumber:

By [gradient monotonicity](../riemannian-optimization-core/index.md#prop-riemannian-optimization-core-gradient-monotone)
for the slice at $y$, $\mu d(a,b)^2$ is at most
$\langle \Gamma_b^a g(b,y)-g(a,y),\log_a b\rangle$. First-order optimality gives
$\langle g(a,y),\log_a b\rangle\ge0$ and
$\langle \Gamma_b^a g(b,z),\log_a b\rangle=-\langle g(b,z),\log_b a\rangle\le0$.
Subtract the second transported gradient and apply Cauchy–Schwarz. This bounds
$\mu d(a,b)^2$ by $Ld(y,z)d(a,b)$; divide when $d(a,b)\ne0$.
```

```{prf:lemma} Sensitivity of the maximizing response
:label: lem-riemannian-min-max-acceleration-max-lipschitz
:enumerator: 40

Let $Y$ be geodesically convex, $a$ a maximizing response to $x$ and $b$ one to $z$. The slice
at $x$ has the first-order strong concavity bound with modulus $\mu\gt0$, and the negatives
of both slices have first-order smoothness bounds with the negated gradient fields. If the second-variable gradients at $b$
differ by at most $Ld(x,z)$, then $d(a,b)\le (L/\mu)d(x,z)$.
```

Apply the minimizing result to $(v,u)\mapsto -f(u,v)$. A uniform cross-gradient bound on both
slices, as in Assumption 1 of the paper, gives the advertised Lipschitz bound for every choice
of responses on the set where they exist.

## Values and attainment

```{prf:definition} Upper value
:label: def-riemannian-min-max-acceleration-upper-value
:nonumber:

$\phi(x)=\sup_{v\in Y} f(x,v)$, used for nonempty slices bounded above. At a maximizing
response $b$, its value is $f(x,b)$.
```

```{prf:definition} Lower value
:label: def-riemannian-min-max-acceleration-lower-value
:nonumber:

$\psi(y)=\inf_{u\in X} f(u,y)$, used for nonempty slices bounded below. At a minimizing
response $a$, its value is $f(a,y)$.
```

```{prf:lemma} Strong convexity of the upper value
:label: lem-riemannian-min-max-acceleration-upper-convex
:enumerator: 36

If $Y\ne\varnothing$, $f(x,\cdot)$ is bounded above for every $x\in X$, and all the
first-variable slices are $\mu$-strongly geodesically convex on $X$, then so is $\phi$.
```

```{prf:proof} of [](#lem-riemannian-min-max-acceleration-upper-convex)
:nonumber:

For every fixed $v\in Y$, apply the slice inequality to $x,z\in X$ and a point at fraction
$t$ of their geodesic. Bound $f(x,v)$ and $f(z,v)$ by $\phi(x)$ and $\phi(z)$. The right
side no longer depends on $v$, so taking the supremum preserves the inequality.
```

```{prf:lemma} Strong concavity of the lower value
:label: lem-riemannian-min-max-acceleration-lower-concave
:enumerator: 40

If $X\ne\varnothing$, $f(\cdot,y)$ is bounded below for every $y\in Y$, and all the
second-variable slices are $\mu$-strongly geodesically concave on $Y$, then so is $\psi$.
```

```{prf:lemma} Attainment from a compact superlevel set
:label: lem-riemannian-min-max-acceleration-attainment
:enumerator: 36

For a fixed $x$, suppose $A=\{v\in Y:f(x,v)\ge c\}$ is nonempty and compact for some $c$,
and $f(x,\cdot)$ is upper semicontinuous on $A$. There is a maximizing response $b$, and
$\phi(x)=f(x,b)$.
```

Take a maximum on $A$ by upper semicontinuity. All values outside $A$ are less than $c$, so this
is a maximum on $Y$ as well.

```{prf:theorem} Compact superlevels at one slice are not enough
:label: thm-riemannian-min-max-acceleration-one-slice
:nonumber:

On $X=[0,1]$ and $Y=[0,\infty)$ take $f(x,y)=x^2+(2x-1)y$. The slices are lower
semicontinuous and $2$-strongly convex in $x$, and upper semicontinuous and concave in $y$.
Every superlevel of the slice at $x=0$ is compact, but the slice at $x=1$ is unbounded above.
```

At $0$ the slice is $-y$, so the superlevel of height $c$ is $[0,-c]$ (empty if $c>0$).
At $1$ the slice is $1+y$. In particular, even on a compact minimizing domain, one
sup-compact slice cannot replace a condition at the slice being maximized.

## Gaps and distances

```{prf:definition} Duality gap
:label: def-riemannian-min-max-acceleration-duality-gap
:nonumber:

For a feasible pair $(x,y)$ with finite values, $G(x,y)=\phi(x)-\psi(y)$.
```

Fix a saddle point $(p,q)$ of value $v_*=f(p,q)$. The one-sided gaps are
$G_x(x)=\phi(x)-v_*$ and $G_y(y)=v_*-\psi(y)$.

```{prf:lemma} The two one-sided gaps
:label: lem-riemannian-min-max-acceleration-gap-decomposition
:enumerator: 11(i)

$G(x,y)=G_x(x)+G_y(y)$, with both summands nonnegative and at most $G(x,y)$.
```

```{prf:proposition} Gap and approximate saddle point
:label: prop-riemannian-min-max-acceleration-approx-saddle
:nonumber:

For a feasible pair with finite values, $G(x,y)\le\varepsilon$ if and only if
$f(x,b)-f(a,y)\le\varepsilon$ for all $(a,b)\in X\times Y$. No saddle point need be given
for this equivalence.
```

The first assertion uses $\psi(y)\le f(p,y)\le v_*\le f(x,q)\le\phi(x)$. For the second,
any difference against a comparator pair is at most $G$. Conversely, take a supremum in $b$
and an infimum in $a$ in the comparator bounds. This gives the
[core's approximate saddle criterion](../riemannian-optimization-core/index.md#def-riemannian-optimization-core-approx-saddle-point).

```{prf:lemma} One-sided gaps control distance
:label: lem-riemannian-min-max-acceleration-gap-to-distance
:enumerator: 11(ii)

On geodesically convex sets, assume $f(\cdot,q)$ is $\mu_x$-strongly convex and
$f(p,\cdot)$ is $\mu_y$-strongly concave with $\mu_x,\mu_y\gt0$. Then
$$
d(x,p)^2\le 2G_x(x)/\mu_x,\qquad d(y,q)^2\le 2G_y(y)/\mu_y.
$$
```

Apply [quadratic growth](../riemannian-optimization-core/index.md#prop-riemannian-optimization-core-quadratic-growth)
on the saddle slices. For example $f(x,q)-v_*\ge (\mu_x/2)d(x,p)^2$, and the upper value at
$x$ is at least $f(x,q)$.

```{prf:lemma} One gap and an approximate response
:label: lem-riemannian-min-max-acceleration-approx-response
:enumerator: 11(iii)

Let $G_y(y)\le\varepsilon$ and let $x$ satisfy $f(x,y)-\psi(y)\le\hat\varepsilon$.
Suppose $-f(p,\cdot)$ and $f(\cdot,y)$ are strongly convex on their geodesically convex
sets with positive moduli $\mu_y,\mu_x$, respectively. For a minimizing response $a$ to $y$
with $d(a,p)\le K_x d(y,q)$,
$$
d(x,p)^2+d(y,q)^2\le
\frac{4\hat\varepsilon}{\mu_x}+(2K_x^2+1)\frac{2\varepsilon}{\mu_y}.
$$
In particular one can take $K_x=L_{xy}/\mu_x$ under the response hypotheses.
```

Quadratic growth at $a$ gives $d(x,a)^2\le 2\hat\varepsilon/\mu_x$. Use
$d(x,p)^2\le 2d(x,a)^2+2d(a,p)^2$ and the one-sided distance bound in $y$.

```{prf:lemma} Distance controls the gap
:label: lem-riemannian-min-max-acceleration-distance-to-gap
:enumerator: 11(iv)

At $(x,y)$, suppose $f(\cdot,y)$ is $P_x$-Lipschitz and $f(x,\cdot)$ is $P_y$-Lipschitz.
Let their responses $a,b$ satisfy $d(a,p)\le K_x d(y,q)$ and $d(b,q)\le K_y d(x,p)$.
Then
$$
G(x,y)\le d(y,q)(P_y+P_xK_x)+d(x,p)(P_x+P_yK_y).
$$
```

Split $G$ at $f(x,y)$. The two differences are at most $P_x d(x,a)$ and $P_y d(y,b)$.
The triangle inequality and the response bounds give the result. For the paper's constants
use $K_x=L_{xy}/\mu_x$ and $K_y=L_{xy}/\mu_y$.

## Riemannian corrected extragradient

Work on the product with the squared distance equal to the sum of the two squared
factor distances. Write $G=(\nabla_x f,-\nabla_y f)$ for the signed gradient field and
$\Phi_p(v)=f(v_x,p_y)-f(p_x,v_y)$ for the gap against a comparator $p$.

```{prf:definition} A corrected extragradient round
:label: def-riemannian-min-max-acceleration-rceg-step
:nonumber:

With primary iterate $x$, probe $v$, next primary iterate $y$, and step $\eta$, the
logarithm equations are $\log_x v=-\eta G(x)$ and
$\log_v y=\log_v x-\eta G(v)$.
```

```{prf:definition} A finite corrected extragradient run
:label: def-riemannian-min-max-acceleration-rceg-run
:nonumber:

For $k=0,\ldots,K-1$, the primary points $x_k,x_{k+1}$ and probe $v_k$ satisfy the round equations.
```

```{prf:lemma} A Lipschitz bound for the signed product field
:label: lem-riemannian-min-max-acceleration-rceg-field
:nonumber:

On a product region, if the two within-slice transported Lipschitz bounds and the two
cross-gradient bounds each have constant $L$, the signed field has transported Lipschitz
constant $2L$ in the product distance. Split each component at a mixed point, use the
triangle inequality and transport isometry, then sum the squared bounds.
```

```{prf:lemma} The comparison for one corrected round
:label: lem-riemannian-min-max-acceleration-rceg-comparison
:nonumber:

Suppose the segment from $v$ back to $x$ is within $D$ of $p$ and the cosine comparisons
apply, with constants $\zeta=\zeta_D$ and $\delta=\delta_D$. Use an actual joint-field
Lipschitz bound $J$ for the pair $(x,v)$. If
$\Phi_p(v)+\mu d(v,p)^2/2\le-\langle G(v),\log_v p\rangle$, then
$$
2\eta\Phi_p(v)+d(y,p)^2+\eta\mu d(v,p)^2+
(\delta-\zeta(\eta J)^2)d(x,v)^2\le d(x,p)^2.
$$
```

```{prf:proof} of [](#lem-riemannian-min-max-acceleration-rceg-comparison)
:nonumber:

The probe equation and transport of the reversed logarithm give
$\log_v y=\eta(\Gamma_x^v G(x)-G(v))$, hence $d(v,y)\le\eta Jd(x,v)$. Apply the
lower cosine bound to the logarithm from $v$ to $x$ and the upper one to the logarithm
from $v$ to $y$. Subtract them using the correction equation. In a convex–concave
problem the first-order slice inequalities provide the required model at $v$.
```

```{prf:lemma} The step sizes in Algorithm 3 meet the product-field condition
:label: lem-riemannian-min-max-acceleration-rceg-stepsize
:nonumber:

With $J=2L$, both choices meet $\zeta(\eta J)^2+\eta\mu\le\delta$: for $\mu=0$ take
$\eta\le\sqrt{\delta/(4L^2\zeta)}$, and for $\mu\gt0$ use
$\eta\le\min\{\sqrt{\delta/(8L^2\zeta)},\delta/(2\mu)\}$.
```

```{prf:proposition} Bounded iterates and squared-distance contraction
:label: prop-riemannian-min-max-acceleration-rceg-rate
:enumerator: 5

Let $s$ be a saddle with $G(s)=0$, let $r\ge d(x_0,s)$ and $D\ge4r$, and suppose the
feasible product region contains the radius-$2r$ ball around $s$. Assume the first-order
slice bounds with modulus $\mu\ge0$, transported $J$-Lipschitzness on the ball, and the
upper and lower cosine inequalities. For positive upper curvature $\kappa_{\max}$, require
$D\sqrt{\kappa_{\max}}\lt\pi$. With $\eta\gt0$ and
$\zeta(\eta J)^2+\eta\mu\le\delta$, every primary iterate is within $r$ of $s$ and
$$
d(x_k,s)^2\le(1-\eta\mu/2)^k d(x_0,s)^2 .
$$
Each probe satisfies $d(x_k,v_k)\le d(x_k,s)$ and $d(v_k,s)\le2r$.
```

```{prf:proof} of [](#prop-riemannian-min-max-acceleration-rceg-rate)
:nonumber:

If $d(x_k,s)\le r$, stationarity and Lipschitzness bound the probe displacement by
$\eta Jd(x_k,s)\le d(x_k,s)$. The triangle inequality then puts the probe and the
segment back to $x_k$ within the required radii, so the comparison applies without
assuming feasible iterates in advance. Use $\Phi_s(v_k)\ge0$ and
$d(v_k,s)^2\ge d(x_k,s)^2/2-d(x_k,v_k)^2$ to obtain the contraction. Iteration
preserves the radius and proves the finite-horizon bound.
```

```{prf:corollary} The convex–concave bound for the probe average
:label: cor-riemannian-min-max-acceleration-rceg-average
:nonumber:

With $\mu=0$, a geodesically convex feasible product, and $K\ge1$ rounds, form the uniform
recursive geodesic average $\bar v$ of the $K$ probes, using weight $1/(k+1)$ at index $k$.
For every feasible comparator $p$ with $d(p,s)+2r\le D$,
$$
\Phi_p(\bar v)\le\frac{d(x_0,p)^2}{2\eta K}.
$$
If the comparator radius bound holds on the entire feasible product, this gives a full
approximate saddle guarantee by bounding the numerator uniformly there.
```

The round inequality telescopes for each such $p$; geodesic Jensen bounds the gap of
the average by the mean gap of the probes.

```{prf:lemma} Distance accuracy from a logarithmic budget
:label: lem-riemannian-min-max-acceleration-rceg-distance-budget
:nonumber:

For $A\ge0$, $\varepsilon_d\gt0$ and $1-\eta\mu/2\ge0$,
$\log(A/\varepsilon_d)\le K\eta\mu/2$ implies
$(1-\eta\mu/2)^K A\le\varepsilon_d$. Use $A=d(x_0,s)^2$ for the squared-distance rate.
```

```{prf:corollary} A gap guarantee from the last iterate's distance
:label: cor-riemannian-min-max-acceleration-rceg-last-gap
:nonumber:

Let $u$ be feasible with $d(u,s)^2\le E$. Suppose the differences
$f(u_x,b)-f(s_x,b)$ and $f(a,s_y)-f(a,u_y)$ are at most $C d(u_x,s_x)$ and
$C d(u_y,s_y)$, respectively, for all feasible $a,b$ and $C\ge0$. Then $u$ is a
$2C\sqrt E$-saddle point. The middle term $f(s_x,b)-f(a,s_y)$ is nonpositive by
saddle optimality. No response away from $s$ is needed.
```

```{prf:corollary} Existence of finite corrected extragradient runs
:label: cor-riemannian-min-max-acceleration-rceg-exists
:nonumber:

An exponential map realizes both logarithm equations in each round for any starting
point and finite horizon. This statement does not require the comparisons or a saddle.
```

## Projected Riemannian gradient descent

For this section $f$ is a one-variable objective on a geodesically convex set $X$.
It is $L$-smooth and $\mu$-strongly convex in the core's first-order sense, with the same
field $g$ and $\mu\ge0$. Use step size $\eta\gt0$ with $\eta L\le1$. Write $\zeta_R$ for the
constant of the lower curvature bound at radius $R$.

```{prf:definition} A projected-gradient step
:label: def-riemannian-min-max-acceleration-prgd-step
:nonumber:

From $x$, take a trial point $z$ with $\log_x z=-\eta g(x)$. The next point $x^+$ is a
metric projection of $z$ onto $X$. The trial need not be feasible. Its displacement is
$d(x,z)=\eta\|g(x)\|$.
```

```{prf:definition} A projected-gradient run
:label: def-riemannian-min-max-acceleration-prgd-run
:nonumber:

Start at $x_0\in X$. For $k\lt N$, the triple $(x_k,z_k,x_{k+1})$ is a projected-gradient
step. Only the first $N$ steps and their trials are prescribed.
```

```{prf:lemma} The projected step comparison
:label: lem-riemannian-min-max-acceleration-prgd-model
:nonumber:

For $x,p\in X$, a step $(x,z,x^+)$ and $d(x,z)\le R$,
$$
2\eta(f(x^+)-f(p))+d(x^+,p)^2+(1-\eta L)d(x,x^+)^2
\le (\zeta_R-\eta\mu)d(x,p)^2.
$$
```

```{prf:proof} of [](#lem-riemannian-min-max-acceleration-prgd-model)
:nonumber:

Use the lower cosine inequality to bound the smoothness model at $x^+$ by the difference of
squared distances to $z$. Projection gives $d(x^+,z)^2+d(x^+,p)^2\le d(p,z)^2$. The upper
cosine inequality bounds this last square from $x$, with the coefficient $\zeta_R$. Substitute
$\log_x z=-\eta g(x)$ and use strong convexity to bound the linear term against $f(p)$.
```

```{prf:lemma} Warm start from distance
:label: lem-riemannian-min-max-acceleration-prgd-warm-start
:enumerator: 25

Under the same assumptions, $f(x^+)-f(p)\le (\zeta_R/(2\eta))d(x,p)^2$. This also holds
for $\mu=0$.
```

```{prf:proposition} Contraction in one projected round
:label: prop-riemannian-min-max-acceleration-prgd-round
:enumerator: 6

For any comparator $p\in X$ and a trial displacement at most $R$,
$$
f(x^+)-f(p)\le(1-\alpha)(f(x)-f(p)),\qquad
\alpha=\min\{1,\eta\mu/\zeta_R\}.
$$
```

```{prf:proof} of [](#prop-riemannian-min-max-acceleration-prgd-round)
:nonumber:

In [](#lem-riemannian-min-max-acceleration-prgd-model), compare with the point at fraction
$\alpha$ of the geodesic from $x$ to $p$. Strong convexity along that geodesic subtracts
$(\mu/2)\alpha(1-\alpha)d(x,p)^2$ from the interpolated objective. Combined with the
$-\eta\mu$ in the step comparison, the remaining squared-distance term has coefficient
$\alpha(\zeta_R\alpha-\eta\mu)/(2\eta)\le0$.
```

```{prf:proposition} Rates from an initial gap or distance
:label: prop-riemannian-min-max-acceleration-prgd-rate
:enumerator: 6

If $d(x_k,z_k)\le R$ for $k\lt N$, set $Q=1-\min\{1,\eta\mu/\zeta_R\}$,
$A=f(x_0)-f(p)$ and $B=\zeta_R d(x_0,p)^2/(2\eta)$. Then
$$
f(x_n)-f(p)\le Q^n A\quad(n\le N),\qquad
f(x_{n+1})-f(p)\le Q^n B\quad(n\lt N).
$$
```

The first estimate iterates the one-step contraction. The second starts with the
projected warm start, then applies the same contraction.

```{prf:corollary} A sufficient budget for accuracy
:label: cor-riemannian-min-max-acceleration-prgd-accuracy
:nonumber:

In the rate statement let $A\ge0$ (for instance, $p$ minimizes $f$ on $X$), $\mu\gt0$,
and $\varepsilon\gt0$. It suffices that
$$
N\ge \frac{\zeta_R}{\eta\mu}\ln\frac{A}{\varepsilon}
\quad\text{or}\quad
N\ge1\quad\text{and}\quad N-1\ge\frac{\zeta_R}{\eta\mu}\ln\frac{B}{\varepsilon}.
$$
Then $f(x_N)-f(p)\le\varepsilon$. A zero prefactor needs no decay: zero rounds suffice
if $A=0$, or one round if $B=0$.
```

Use $Q\le \exp(-\eta\mu/\zeta_R)$ in the geometric rates. The budgets count projected steps
of a run, not the cost of computing any projection.

```{prf:lemma} A radius bound from the initial gradient
:label: lem-riemannian-min-max-acceleration-prgd-radius
:nonumber:

Suppose $d(u,x_0)\le D$ on $X$ and the gradient field is $G$-Lipschitz under parallel transport.
Then every trial in the run has $d(x_k,z_k)\le\eta(\|g(x_0)\|+GD)$.
```

The transport is an isometry, so the change in gradient norm is at most $Gd(x_k,x_0)$. This
bound does not identify a Lipschitz constant of the objective on $X$ with the ambient
norm of its gradient.

```{prf:corollary} Existence of finite projected runs
:label: cor-riemannian-min-max-acceleration-prgd-exists
:nonumber:

On a compact set $X$ in a space with an exponential map, there is a projected-gradient run
of any length from any $x_0\in X$. This existence statement does not require the comparison
inequalities.
```

Use the exponential map for each trial, then choose a point minimizing distance on the compact
set. This proves existence, not an implementation of the projection oracle.

Projected gradient descent also implements the inexact proximal point method of
[Convergence and trade-offs in Riemannian gradient descent and Riemannian proximal point](../riemannian-gd-proximal-point/index.md),
which is the second half of Proposition 8 of that paper. A step of that method from $z$ with
$\eta=1/L$ asks for a point near the minimizer $p$ of $F=f+\tfrac L2d(\cdot,z)^2$ over $X$.
In nonpositive curvature $F$ is $L$-strongly convex and $L(1+\zeta_D)$-smooth on $X$, so
Proposition 6 applies with condition number $(1+\zeta_D)\zeta_R$.

```{prf:proposition} Projected gradient descent for the proximal problems
:label: prop-riemannian-min-max-acceleration-prgd-implements
:nonumber:

Let the cosine inequalities and the Hessian bound hold for $[\kappa_{\min},\kappa_{\max}]$
with $\kappa_{\max}\le0$. Let $X$ be geodesically convex, $z,p\in X$, let $D$ bound the
distances from $z$ along the geodesics between points of $X$, and let $f$ be convex on $X$ with
an $L$-Lipschitz gradient $g$ and $g(p)=L\log_pz$. Run projected gradient descent on $F$ with
the gradient $g-L\log_{(\cdot)}z$, the step $1/(L(1+\zeta_D))$ and the start $z$, with trial
displacements at most $R$. Let $0\lt C\le1/4$ and $\Delta,\beta\ge0$ with
$C(2(1+\zeta_D)^2+2\Delta\beta)\le\Delta\beta$. If
$N\ge(1+\zeta_D)\zeta_R\ln(2/C)$, then $d(x_N,p)\le\tfrac12d(z,p)$ and
$\|\tfrac1Lg(x_N)-\log_{x_N}z\|^2\le\Delta\beta\,d(x_N,z)^2$, the two criteria of a step of
the inexact proximal point method.
```

Strong convexity at $p$, where the gradient of $F$ vanishes, gives
$\tfrac L2d(x_N,p)^2\le F(x_N)-F(p)$. Smoothness of $f$ at $p$ gives $F(z)-F(p)\le Ld(z,p)^2$.
With the rate of Proposition 6 this gives $d(x_N,p)^2\le Cd(z,p)^2$. The criteria then follow
as for the composite method of that entry
([](#prop-riemannian-gd-proximal-point-composite-implements)). For a ball of radius $2R$ around $z$, $D=2R$, and
the number of steps is $O(\zeta_R^2\log(1/C))$, the $\tilde O(\zeta_R^2)$ of the paper.

## Strongly convex Riemacon with absolute accuracy

Algorithm 4 uses a fixed absolute tolerance for each proximal problem, unlike the relative
criterion in [the earlier Riemacon entry](../riemannian-acceleration-prox/index.md). Let $X$ be
geodesically convex with diameter at most $D$, and use proximal parameter $\gamma\gt0$ and
$\xi\ge4\zeta_{2D}-3$. For a $\bar\mu$-strongly geodesically convex objective, take
$$
\mu=\min\{\bar\mu,(9\xi\gamma)^{-1}\},\qquad
K=(\gamma\mu)^{-1}=\max\{(\gamma\bar\mu)^{-1},9\xi\},\qquad
c=\frac{1}{2\sqrt{\xi K}}.
$$
Thus $\xi c\le1/6$. The paper's masses are $A_k=(1+c)^k$; ratios of successive masses,
not their sizes, determine the updates.

```{prf:definition} Absolute proximal accuracy
:label: def-riemannian-min-max-acceleration-absolute-prox
:nonumber:

Write $F_x(v)=f(v)+d(v,x)^2/(2\gamma)$. An output $y\in X$ satisfies the absolute test with
witness $q$ if $q$ minimizes $F_x$ on $X$ and $F_x(y)\le F_x(q)+\hat\varepsilon$.
```

```{prf:definition} A round of absolute-accuracy Riemacon
:label: def-riemannian-min-max-acceleration-sc-step
:nonumber:

From output $y_-$ with unprojected dual vector $w$, clip $w$ to the tangent ball of radius $D$
to get $\bar w$. Choose the center $x$ by $\log_{y_-}x=\frac{\xi c}{1+\xi c}\bar w$ and
let $u=\Gamma_{y_-}^{x}\bar w+\log_x y_-$ be the carried vector. Take an output $y$ satisfying
the absolute proximal test at $x$. With $Y=\log_x y$, use
$$
m=\frac{u+c(1+2K)Y}{1+c},\qquad w^+=\Gamma_x^y m+\log_y x.
$$
The term $(1+2K)Y$ is the paper's $-(\gamma+2/\mu)$ times the approximate subgradient.
```

```{prf:definition} A finite absolute-accuracy run
:label: def-riemannian-min-max-acceleration-sc-run
:nonumber:

Start at $x_0\in X$, obtain $y_0$ by the same absolute proximal test, and set $w_0=0$.
The next $N$ rounds have the stated coupling, proximal accuracy and dual update.
```

```{prf:lemma} Strong affine lower model with absolute error
:label: lem-riemannian-min-max-acceleration-absolute-model
:enumerator: 20

For an absolute test at $x$ and $p\in X$, put $v=-\gamma^{-1}\log_x y$. Then
$$
f(p)\ge f(y)+\langle v,\log_x p-\log_x y\rangle+
\frac{\mu}{4}\|\log_x p-\log_x y\|^2-2(K+1)\hat\varepsilon.
$$
Only the lower cosine inequality with nonpositive upper curvature is needed for this lemma.
```

```{prf:proof} of [](#lem-riemannian-min-max-acceleration-absolute-model)
:nonumber:

The proximal objective has modulus $\nu=\mu+1/\gamma$. At its minimizer $q$, quadratic
growth and the absolute test bound $\|e\|^2\le 2\hat\varepsilon/\nu$, where
$e=\log_x y-\log_x q$; here the logarithm is nonexpansive. Apply growth again against $p$,
using $\log_x p-\log_x q=d_0+e$ with $d_0=\log_x p-\log_x y$. After expanding the squares,
the quadratic contribution besides the affine term is
$(\mu/2)\|d_0\|^2+\nu\langle d_0,e\rangle+(\nu/2)\|e\|^2-\hat\varepsilon$.
Young's inequality leaves $(\mu/4)\|d_0\|^2$ and an error at most
$\hat\varepsilon+(\nu^2/\mu-\nu/2)\|e\|^2\le2(K+1)\hat\varepsilon$.
```

Write $E(z,P)=\tfrac12\|z-P\|^2+\tfrac{\xi-1}{2}\|z\|^2$ as in the
[relative-error entry](../riemannian-acceleration-prox/index.md).

```{prf:lemma} The two changes of base
:label: lem-riemannian-min-max-acceleration-sc-transport
:enumerator: 21

In the notation of a round, with $p$ within $D$ of both outputs,
$$
\begin{aligned}
E(u,\log_x p)-(1+c)E(m,\log_x p)
\le E(w,\log_{y_-}p)-(1+c)E(w^+,\log_y p).
\end{aligned}
$$
```

```{prf:proof} of [](#lem-riemannian-min-max-acceleration-sc-transport)
:nonumber:

Put $s=\xi c$. The first change of base, including clipping, supplies a credit of
$\frac{\xi-1}{4}\,3s\|u\|^2$, by the same exact moving-quadratic estimate as in the
relative-error method. For the second change, use $r=(1+c)/(c(1+2K))$ and the offset
$u/(1+c)$ in the inexact moving-quadratic estimate. Because $4\xi Kc^2=1$ and $s\le1/6$,
$r\lt1$ and $r/((1-r)(1+c))=2s/(1-2s)\le3s$. Thus the second cost, weighted by $1+c$,
is at most the first credit.
```

```{prf:definition} The potential divided by the current mass
:label: def-riemannian-min-max-acceleration-sc-potential
:nonumber:

At output $y$ and unprojected vector $w$, the normalized potential for comparator $p$ is
$P=f(y)-f(p)+(\mu/2)E(w,\log_y p)$.
```

```{prf:proposition} The perturbed Lyapunov inequality
:label: prop-riemannian-min-max-acceleration-sc-lyapunov
:nonumber:

For one round and any $p\in X$, the normalized potentials satisfy
$(1+c)P_+\le P_-+(1+c)2(K+1)\hat\varepsilon$.
```

```{prf:proof} of [](#prop-riemannian-min-max-acceleration-sc-lyapunov)
:nonumber:

Use the lower model at $y_-$ and $p$ with weights $1$ and $c$. The coupling identity is
$\log_x y_-=-\xi c\,u$. On expanding the tangent energies, all terms depending on $\log_x p$
cancel by the mirror identity $(1+c)m=u+c(1+2K)Y$. Put $s=\xi c$, $b=c(1+2K)$ and $t=1+c$.
The remaining difference, after scaling by $4/\mu$, is
$A\|Y\|^2+B\|u\|^2+C\langle Y,u\rangle$, where
$$
A=t(4K+1)-\xi b^2/t,\qquad B=s^2+s/t,\qquad C=2sb/t.
$$
The weight identities give $A\ge2K$, $B\ge1/(2K)$ and $0\le C\le2$. Cauchy–Schwarz and a
square give nonnegativity. The change-of-base bound transfers the resulting tangent
inequality to the two outputs.
```

```{prf:proposition} The finite-horizon gap and its error floor
:label: prop-riemannian-min-max-acceleration-sc-rate
:nonumber:

For a run with any fixed $\hat\varepsilon\ge0$, comparator $p\in X$, and $R_0=d(x_0,p)$,
for every $n\le N$,
$$
f(y_n)-f(p)\le (1+c)^{-n}\frac{5R_0^2}{9\gamma}+
\frac{(1+c)2(K+1)}{c}\hat\varepsilon.
$$
```

For the initialization, use $F_{x_0}(y_0)\le F_{x_0}(p)+\hat\varepsilon$. The penalty
$d(y_0,x_0)^2/(2\gamma)$ pays for the part of the dual term bounded by
$(\mu/2)d(y_0,x_0)^2$; the remaining initial coefficient is at most
$(1/\gamma+\mu)/2\le5/(9\gamma)$. Subtract the error floor from the normalized potential
and iterate the contraction $1/(1+c)$.

```{prf:theorem} Accuracy with the paper's budget
:label: thm-riemannian-min-max-acceleration-sc-accuracy
:enumerator: 7

For target $\varepsilon\gt0$, use $\hat\varepsilon=\varepsilon c/(4K)$, equivalently
$\varepsilon/(8K\sqrt{\xi K})$. If
$$
N\ge \frac{1}{c}\log_2\frac{2R_0^2}{\gamma\varepsilon},
$$
then $f(y_N)-f(p)\le\varepsilon$. If $R_0=0$, no positive lower bound on $N$ is needed.
In particular this gives an $\varepsilon$-minimizer when $p$ minimizes $f$ on $X$.
```

Convexity of the exponential gives $2^c\le1+c$ since $0\le c\le1$. The budget therefore
bounds the decaying term by $5\varepsilon/18$. The error floor is at most
$35\varepsilon/54$ using $K\ge9$ and $c\le1/6$. Their sum is below $\varepsilon$.

```{prf:corollary} Existence of finite exact runs
:label: cor-riemannian-min-max-acceleration-sc-exact-run
:nonumber:

On a compact set with a continuous objective and an exponential map, there are finite runs
from every feasible initial point with all proximal solves exact, for every nonnegative
absolute tolerance. This existence assertion does not need the curvature comparisons.
```

Choose a minimizer of each continuous proximal objective on $X$ and use the exponential map
for each new center. This does not give a procedure or a cost for computing those minimizers.

### Smooth objectives: projected inner runs

```{prf:lemma} Smoothness and strong convexity of the proximal objective
:label: lem-riemannian-min-max-acceleration-smooth-prox-fields
:nonumber:

If $f$ is geodesically convex and $L$-smooth with first-order field $g$, and $d(u,x)\le B$
for $u\in X$, then $F_x$ has modulus $1/\gamma$ and is $L'=L+\zeta_B/\gamma$-smooth on $X$.
Both inequalities use $g_x(u)=g(u)-\gamma^{-1}\log_u x$. The center $x$ need not be feasible.
```

The lower cosine comparison supplies the strong convexity of the penalty. The upper one
supplies its smoothness on the radius-$B$ ball, and the two inequalities add to those for $f$.

```{prf:lemma} The projected subroutine meets the absolute proximal test
:label: lem-riemannian-min-max-acceleration-projected-absolute-prox
:nonumber:

Suppose $q$ minimizes $F_x$ on $X$, the diameter of $X$ is at most $D$, and $\|g\|\le G$
on $X$. Use PRGD for $F_x$ with step $\eta=1/L'$ from any feasible start. Set
$R=\eta(G+B/\gamma)$. After $n+1$ steps the output passes the absolute proximal test at
positive tolerance $\hat\varepsilon$ if
$$
\log\frac{\zeta_R D^2}{2\eta\hat\varepsilon} \le \frac{\eta}{\gamma\zeta_R}n .
$$
If $D=0$, the warm-start bound is zero and one step suffices.
```

The norm of $g_x$ bounds the trial displacement by $R$ before projection. The first
projected step has a gap at most $\zeta_R D^2/(2\eta)$ and the next $n$ reduce it by at least
the geometric factor from Proposition 6, bounded above by $\exp(-\eta n/(\gamma\zeta_R))$.

```{prf:definition} Riemacon-SC with projected inner runs
:label: def-riemannian-min-max-acceleration-sc-projected-run
:nonumber:

The outer coupling and mirror updates are unchanged. At each center, including $x_0$,
supply a projected run on the proximal objective, and use its last point as the proximal
output. An exact minimizer is a witness for measuring accuracy, not a computed iterate.
```

```{prf:corollary} Smooth Riemacon-SC with a two-level budget
:label: cor-riemannian-min-max-acceleration-sc-projected-accuracy
:enumerator: 8

For the outer parameters and target of Theorem 7, use the inner budget above with $B=2D$
and $\hat\varepsilon=\varepsilon c/(4K)$ at every center. Then a nested run with the
outer budget of Theorem 7 satisfies $f(y_N)-f(p)\le\varepsilon$ for any feasible comparator
$p$ with that outer budget. For $\gamma=1/L$ with $L\gt0$, the reciprocal inner step is
$L(1+\zeta_{2D})$. With $N$ outer rounds after initialization, the run contains
$(N+1)(n+1)$ projected steps in all.
```

The clipping bounds the distance from each center to the previous output by $D$. Since
that output belongs to $X$, every point of $X$ is within $2D$ of the center. Apply the inner
lemma at every center, including the feasible initial center, then apply Theorem 7.

```{prf:corollary} Existence of nested finite runs
:label: cor-riemannian-min-max-acceleration-sc-projected-exists
:nonumber:

On a compact set with a continuous objective and an exponential map, the nested run
relation is realizable for any finite outer and inner lengths. This uses choice of
metric projections and exact proximal minimizers and does not require the comparisons.
```

## Alternating best responses

The alternating algorithm minimizes the slice at the old maximizing point, then maximizes
the slice at the new minimizing point. The two subsolvers have distance-relative targets.

```{prf:definition} A round of alternating best responses
:label: def-riemannian-min-max-acceleration-rabr-step
:nonumber:

Given a feasible $(x,y)$, let $a$ minimize $f(\cdot,y)$ and let $b$ maximize $f(x',\cdot)$.
The feasible outputs $(x',y')$ have slice gaps at most $\mu_x d(x,a)^2/512$ and
$\mu_y d(y,b)^2/512$, respectively. Exact responses are witnesses, not computed iterates.
```

```{prf:definition} A finite alternating best-response run
:label: def-riemannian-min-max-acceleration-rabr-run
:nonumber:

Each successive pair of points up to a finite horizon satisfies the round relation.
```

```{prf:lemma} Weak coupling supplies normalized response bounds
:label: lem-riemannian-min-max-acceleration-rabr-sensitivity
:nonumber:

Let $(p,q)$ be a saddle point and $w=\sqrt{\mu_y/\mu_x}$ for positive slice moduli.
Under the first-order strong convexity, concavity and smoothness assumptions of Lemma 40,
if $4L_{xy}^2\le\mu_x\mu_y$ then the minimizing response to $y$ is within
$(w/2)d(y,q)$ of $p$ and the maximizing response to $x$ is within
$d(x,p)/(2w)$ of $q$. Apply Lemma 40 with the second response at the saddle.
```

```{prf:lemma} One round halves the weighted squared distance
:label: lem-riemannian-min-max-acceleration-rabr-contract
:nonumber:

With positive slice moduli, geodesically convex domains and the normalized sensitivity
bounds with weight $w\gt0$, a round gives
$$
d(x',p)^2+w^2d(y',q)^2\le\tfrac12\bigl(d(x,p)^2+w^2d(y,q)^2\bigr).
$$
```

```{prf:proof} of [](#lem-riemannian-min-max-acceleration-rabr-contract)
:nonumber:

Growth bounds convert each relative slice gap to a distance from its response of at
most $1/16$ times the starting distance. Set $A=d(x,p)$, $B=wd(y,q)$,
$C=d(x',p)$ and $E=wd(y',q)$. The triangle inequality and the response bounds give
$C\le A/16+17B/32$ and $E\le B/16+17C/32$. Substituting the first in the second gives
$E\le17A/512+353B/1024$. Cauchy–Schwarz bounds the sum of squares by $A^2+B^2$ times
$(1/16)^2+(17/32)^2+(17/512)^2+(353/1024)^2\lt1/2$.
```

```{prf:theorem} Alternating best-response distance rate
:label: thm-riemannian-min-max-acceleration-rabr-rate
:enumerator: 9

In a run satisfying the one-round hypotheses, at round $k$ the weighted squared distance
is at most $2^{-k}$ times its initial value. The proof does not need a curvature comparison.
```

```{prf:corollary} Ordinary squared distance
:label: cor-riemannian-min-max-acceleration-rabr-unweighted
:nonumber:

The ordinary squared distance is at most $2^{-k}\max\{w^2,w^{-2}\}$ times its initial
value. This conversion does not rescale the metrics or require equal within-slice smoothness.
```

```{prf:lemma} A round budget for squared-distance accuracy
:label: lem-riemannian-min-max-acceleration-rabr-distance-budget
:nonumber:

If the ordinary bound is $2^{-k}A$ with $A\ge0$, then for $\varepsilon\gt0$ the condition
$k\ge\log_2(A/\varepsilon)$ suffices. When $A=0$, the bound holds without a positive round count.
```

```{prf:lemma} Relative Riemacon can supply a slice solve
:label: lem-riemannian-min-max-acceleration-rabr-restart
:nonumber:

Use the restart theorem of [the relative-error entry](../riemannian-acceleration-prox/index.md).
Four blocks, each of length $m$ with $\gamma\mu m^2\ge8320\xi^2$ and $m\gt0$, give a
feasible endpoint with gap at most $\mu/512$ times the initial squared distance to the
slice minimizer. This assumes the relative proximal tests within those blocks.
```

```{prf:corollary} Existence with exact responses
:label: cor-riemannian-min-max-acceleration-rabr-exists
:nonumber:

On compact domains with continuous slices, exact minimizing and maximizing responses
supply finite runs from every feasible initial pair. This selects witnesses and asserts no
algorithm for computing those responses.
```

### Projected accuracy for a relative proximal solve

```{prf:lemma} Projecting the proximal center gives a feasible warm start
:label: lem-riemannian-min-max-acceleration-relative-start
:nonumber:

If $b$ projects $x$ onto $X$, then $d(b,q)^2+d(b,x)^2\le d(q,x)^2$ for every $q\in X$.
Use quadratic growth of the squared-distance objective at its constrained minimizer.
```

```{prf:corollary} A uniform budget for the relative inner test
:label: cor-riemannian-min-max-acceleration-relative-inner
:enumerator: 27

For the proximal objective of a convex $L$-smooth function, start the inner run at a
projection of the center $x$. Assume distances from $x$ to $X$ are at most $B$, use
$s=(L+\zeta_B/\gamma)^{-1}$ and bound each trial displacement by $R$. Given $\Delta\gt0$,
$n+1$ inner projected steps suffice for $F_x(y)-F_x(q)\le\Delta d(x,q)^2/(78\gamma)$ if
$$
\log\frac{78\gamma\zeta_R}{2s\Delta}\le \frac{s}{\gamma\zeta_R}n .
$$
```

The rate starts with $d(b,q)^2$ where $b$ is the initial projection. This is bounded by
$d(x,q)^2$ even when $x=q$, so the budget only needs to bound the relative coefficient.
This inner test counts the initial projection and projected steps. The complete restarted
solver and its cost appear in [](#cor-riemannian-min-max-acceleration-relative-rate).

## Regularization of the saddle problem

```{prf:definition} Two quadratic shifts
:label: def-riemannian-min-max-acceleration-regularized-payoff
:nonumber:

From centers $(a,b)$ and weights $\nu_x,\nu_y$ form
$h(x,y)=f(x,y)+\tfrac{\nu_x}{2}d(x,a)^2-\tfrac{\nu_y}{2}d(y,b)^2$.
```

```{prf:lemma} Moduli of the minimizing slices
:label: lem-riemannian-min-max-acceleration-regularized-min-slice
:nonumber:

For $\nu_x\ge0$, the two cosine comparisons in nonpositive curvature add $\nu_x$ to the
first-order convexity modulus and $\nu_x\zeta_{R_x}$ to the smoothness bound, with $R_x$ a
radius from $a$ to $X$. The field changes by $-\nu_x\log_x a$.
```

```{prf:lemma} Moduli of the maximizing slices
:label: lem-riemannian-min-max-acceleration-regularized-max-slice
:nonumber:

Apply the minimizing result to the negative transposed payoff: for $\nu_y\ge0$ the
modulus of the negative slice increases by $\nu_y$, its smoothness bound by
$\nu_y\zeta_{R_y}$, and its field changes by $-\nu_y\log_y b$.
```

```{prf:lemma} Cross-gradient differences are unchanged
:label: lem-riemannian-min-max-acceleration-regularized-cross
:nonumber:

The added field in a given tangent space depends only on its own coordinate and center,
so it cancels from the difference taken in the other coordinate.
```

```{prf:lemma} Gap transfer with the output's regularization credits
:label: lem-riemannian-min-max-acceleration-regularized-gap
:nonumber:

If $(x,y)$ is an $\alpha$-saddle point of $h$, then for every feasible comparator $(p,q)$,
$$
f(x,q)-f(p,y)\le\alpha+\tfrac{\nu_x}{2}\bigl(d(p,a)^2-d(x,a)^2\bigr)
 +\tfrac{\nu_y}{2}\bigl(d(q,b)^2-d(y,b)^2\bigr).
$$
```

```{prf:corollary} Reducing convex–concave saddle accuracy to strong convexity–concavity
:label: cor-riemannian-min-max-acceleration-regularized-accuracy
:enumerator: 12

If comparator distances from the centers are each at most $D\gt0$, set both weights to
$\varepsilon/(2D^2)$. An $\varepsilon/2$-saddle of the regularized payoff is then an
$\varepsilon$-saddle of the original payoff. The transfer does not require that a best
response is attained in any unregularized slice.
```

```{prf:lemma} Radius bound for an approximate regularized saddle
:label: lem-riemannian-min-max-acceleration-regularized-radius
:enumerator: 37

If $(p,q)$ is a saddle of $f$ and $(x,y)$ is an $\alpha$-saddle of $h$ on the same
domains, then
$$
\nu_x d(x,a)^2+\nu_y d(y,b)^2\le \nu_x d(p,a)^2+\nu_y d(q,b)^2+2\alpha.
$$
Use the gap transfer against $(p,q)$ and the nonnegativity of that comparator gap for $f$.
```

```{prf:corollary} The equal-weight radius bound
:label: cor-riemannian-min-max-acceleration-regularized-common-radius
:nonumber:

With common weight $\nu\gt0$, the squared product distance to the centers increases by
at most $2\alpha/\nu$ relative to the original saddle's squared distance. At $\alpha=0$
this is the radius of Lemma 37.
```

```{prf:proposition} The printed shifts can miss the weak-coupling bound
:label: prop-riemannian-min-max-acceleration-printed-shifts
:nonumber:

For $\xi=L_{xy}=1$ and $\mu_x=\mu_y=1/100$, the printed shift
$9\xi\mu_i+\max\{L_{xy},\mu_i\}$ gives shifted moduli $11/10$, whose product is less
than $4L_{xy}^2$.
```

```{prf:lemma} Corrected shifts for the weakly coupled subproblem
:label: lem-riemannian-min-max-acceleration-corrected-shifts
:nonumber:

For $\xi,L_{xy}\ge0$ and positive moduli, use $\nu_i=9\xi\mu_i+\max\{2L_{xy},\mu_i\}$.
Each shifted modulus is at least $2L_{xy}$, so the product is at least $4L_{xy}^2$.
The new shifts are positive and at most twice the printed ones.
```

## Accuracy certificates for RAMMA

Algorithm 2 accelerates two envelope problems. The following results compose its
subproblem certificates, with all solver outputs and exact witnesses supplied. This
allows other solvers to be substituted. The [oracle analysis](#ramma-oracle-model)
constructs one such solver and derives the certificates instead.

```{prf:definition} The primal proximal payoff
:label: def-riemannian-min-max-acceleration-primal-prox-payoff
:nonumber:

With outer center $c$ and parameter $\gamma$, let $g(x,y)=f(x,y)+d(x,c)^2/(2\gamma)$.
Its upper envelope is the proximal objective of $\phi=\sup_y f(\cdot,y)$.
```

```{prf:definition} The innermost saddle payoff
:label: def-riemannian-min-max-acceleration-nested-prox-payoff
:nonumber:

With middle center $d$ and parameter $\eta$, let $h(x,y)=g(x,y)-d(y,d)^2/(2\eta)$.
The negative lower envelope of $h$ is the proximal objective of $\psi=-\inf_x g(x,\cdot)$.
The centers in both definitions may lie outside the feasible domains.
```

```{prf:definition} An acceleration frame before checking subproblems
:label: def-riemannian-min-max-acceleration-sc-frame
:nonumber:

The frame records the initial feasibility and zero dual vector, the coupling logarithms
and the mirror updates of an absolute-accuracy run, but not the accuracy of its output
at any center. Attach a proximal certificate at each center to get a run.
```

```{prf:lemma} An approximate saddle supplies both envelope gaps
:label: lem-riemannian-min-max-acceleration-envelope-gaps
:nonumber:

If a payoff has saddle value $v_*$, an $\alpha$-saddle with finite envelope values at
its two coordinates has upper-envelope gap at most $\alpha$ and negative lower-envelope
gap at most $\alpha$.
```

```{prf:lemma} The primal certificate from an upper-envelope gap
:label: lem-riemannian-min-max-acceleration-primal-envelope-prox
:nonumber:

An exact saddle of $g$ witnesses a proximal minimizer of $\phi$ in its minimizing
coordinate. A feasible point with upper-envelope gap at most $\alpha$ for $g$ passes the
absolute proximal test at $c$ with tolerance $\alpha$, provided the upper values are finite.
```

```{prf:lemma} The middle certificate from an innermost saddle
:label: lem-riemannian-min-max-acceleration-nested-dual-prox
:nonumber:

An exact saddle of $h$ witnesses a proximal minimizer of $\psi$ in its maximizing
coordinate. The maximizing coordinate of an $\alpha$-saddle of $h$ passes the absolute
proximal test at $d$ with tolerance $\alpha$, with the slice values finite where used.
```

```{prf:lemma} A gap certificate from the weakly coupled innermost run
:label: lem-riemannian-min-max-acceleration-ramma-innermost-gap
:nonumber:

Let $A$ be the initial squared distance to the saddle of the innermost payoff, and let
$w$ be the sensitivity weight. If the last slices satisfy the comparator Lipschitz bounds
with $C$, the output after $n$ certified alternating rounds is an approximate saddle at
precision $2C\sqrt{2^{-n}\max\{w^2,w^{-2}\}A}$. The shifted moduli and the original
cross-gradient bounds supply the weak-coupling hypotheses with the corrected shifts.
```

```{prf:lemma} All middle proximal tests from innermost certificates
:label: lem-riemannian-min-max-acceleration-ramma-middle-run
:nonumber:

Supply an exact saddle witness and an approximate saddle certificate for the innermost
payoff at each middle center. With the frame on $\psi$, these form an absolute-accuracy
run on $\psi$. This includes the initialization.
```

```{prf:lemma} Middle envelope accuracy
:label: lem-riemannian-min-max-acceleration-ramma-middle-accuracy
:nonumber:

The negative lower envelope $\psi$ inherits the strong convexity modulus of the negative
maximizing slices of $f$. An absolute-accuracy run on $\psi$ with the tolerance and
budget of Theorem 7 reaches its target $\delta_y$ against the maximizing coordinate
$q$ of a saddle of $g$.
```

```{prf:lemma} From the middle output and one slice solve to a primal certificate
:label: lem-riemannian-min-max-acceleration-ramma-middle-transfer
:nonumber:

Let $(p,q)$ be a saddle of $g$ with positive slice moduli $\mu_x,\mu_y$. Suppose
$\psi(y)-\psi(q)\le\delta_y$, and $x$ is a $\delta_x$-minimizer of $g(\cdot,y)$ with
an exact response witness within $K d(y,q)$ of $p$. If
$g(x,v)-g(p,v)\le Gd(x,p)$ for all feasible $v$, the primal proximal error is at most
$$
G\sqrt{4\delta_x/\mu_x+(2K^2+1)\,2\delta_y/\mu_y}.
$$
Use the distance bound of Lemma 11, then take the supremum of the slice inequality.
```

```{prf:proposition} A certified primal call with both inner layers
:label: prop-riemannian-min-max-acceleration-ramma-primal-call
:nonumber:

Supply the middle frame, the innermost saddle certificates at the middle tolerance of
Theorem 7, and its round budget. Under the preceding modulus, response and slice bounds,
the middle output and one final minimizing slice solve pass the outer absolute
proximal test at any tolerance at least the displayed error. Applying this at each
outer center gives the absolute-accuracy run on $\phi$.
```

```{prf:lemma} Final maximizing response and squared distance
:label: lem-riemannian-min-max-acceleration-ramma-final-response
:nonumber:

If the outer point $x$ has primal-envelope gap at most $\alpha$, a $\beta$-accurate
maximizing response $y$ gives
$d(x,p)^2+d(y,q)^2\le (2J^2+1)\,2\alpha/\mu_x+4\beta/\mu_y$,
where $J$ bounds sensitivity of the exact maximizing response to $x$ relative to $p$.
This is the maximizing version of Lemma 11(iii).
```

```{prf:theorem} Conditional accuracy of the RAMMA output
:label: thm-riemannian-min-max-acceleration-ramma-outer-accuracy
:enumerator: 10

Given a certified outer run with the tolerance and budget of Theorem 7, use its last
output $x$ and a $\beta$-accurate maximizing response $y$. Under the preceding slice
and sensitivity hypotheses, with $f(x,v)-f(p,v)\le C d(x,p)$ and
$f(u,q)-f(u,y)\le C d(y,q)$ for all feasible comparators, the output is an approximate
saddle at precision
$$
2C\sqrt{(2J^2+1)\,2\alpha/\mu_x+4\beta/\mu_y}.
$$
The positive modulus of $\phi$ comes from the supremum of the minimizing slices.
The proof first applies the outer envelope bound, then reconstructs a pair and
uses the comparator Lipschitz bounds. The stated precision is conditional on the
supplied runs and subproblem certificates, not an oracle complexity assertion.
```

## Weakly convex proximal stationarity

For the weakly convex proximal loop (Algorithm 5), work with $\rho$-weakly geodesically convex
functions: the strong convexity inequality along geodesics holds with modulus $-\rho$.
Take a positive proximal parameter $\gamma$ with $\nu=\gamma^{-1}-\rho\gt0$.
The proximal residual at a point $x$ with exact witness $p$ is $d(x,p)/\gamma$.

```{prf:lemma} Regularizing a weakly convex function
:label: lem-riemannian-min-max-acceleration-weak-prox-modulus
:nonumber:

Under the nonpositive lower cosine comparison, the proximal objective of a
$\rho$-weakly convex function has strong convexity modulus $\nu$.
```

```{prf:lemma} A local Hölder bound for weakly convex proximal points
:label: lem-riemannian-min-max-acceleration-weak-prox-holder
:nonumber:

If $p,q$ are exact proximal points of $x,y$ and their four distances to both centers
are at most $D$, then $d(p,q)^2\le 2D\, d(x,y)/(\gamma\nu)$. Add the growth inequalities
at $p$ and $q$; the unsmoothed function cancels, and the two differences of squared
penalties are bounded by the triangle inequality.
```

```{prf:lemma} First-order remainder of the weakly convex Moreau envelope
:label: lem-riemannian-min-max-acceleration-weak-moreau
:nonumber:

With those hypotheses and the upper cosine comparison, put $t=d(x,y)$ and
$G(x)=-\gamma^{-1}\log_x p$. For
$R=M(y)-M(x)-\langle G(x),\log_x y\rangle$ one has
$$
-\frac{t}{\gamma}\sqrt{\frac{2Dt}{\gamma\nu}}
\le R \le \frac{\zeta_D}{2\gamma}t^2.
$$
Here $M$ is the Moreau envelope. The upper bound evaluates the proximal objective at
$p$; the lower compares with $q$ and uses the Hölder bound and nonexpansiveness of the
logarithm. Thus in a region with uniformly bounded proximal distances this gives an
explicit first-order model for the proximal log field.
```

```{prf:lemma} Sum of squared proximal displacements
:label: lem-riemannian-min-max-acceleration-weak-prox-residual-sum
:nonumber:

For $n$ inexact proximal steps with absolute tolerance $\sigma$ and exact witnesses
$p_k$, one has
$$
\sum_{k=0}^{n-1} d(x_k,p_k)^2\le 4\gamma[f(x_0)-f(x_n)]
   +4n\sigma(\gamma+\nu^{-1}).
$$
The test bounds both the objective decrease up to $\sigma$ and the squared distance
of $x_{k+1}$ from $p_k$ by $2\sigma/\nu$. The squared triangle estimate and telescoping
then give the sum bound.
```

```{prf:lemma} Finite counting bound
:label: lem-riemannian-min-max-acceleration-weak-prox-count
:nonumber:

For $\gamma,\varepsilon\gt0$, if the sum of squared displacements is at most
$n(\gamma\varepsilon)^2/3$, then three times the number of indices $k\lt n$ with
$d(x_k,p_k)\gt\gamma\varepsilon$ is at most $n$. This is the finite counting form of
Markov's inequality.
```

```{prf:theorem} A finite stationarity budget for inexact proximal point
:label: thm-riemannian-min-max-acceleration-weak-prox-budget
:enumerator: 34

Let $\ell$ be any lower bound on $f$ on the feasible set. At tolerance $\sigma$ and
positive target $\varepsilon$, if
$$
24(f(x_0)-\ell)\le n\gamma\varepsilon^2,\qquad
24\sigma(\gamma+\nu^{-1})\le (\gamma\varepsilon)^2,
$$
then at least two thirds of the residuals are at most $\varepsilon$ for $n\gt0$. No
existence of a minimizer of $f$ is required; the proximal witnesses are supplied.
```

```{prf:lemma} Residual threshold in the tangent space
:label: lem-riemannian-min-max-acceleration-weak-log-count
:nonumber:

The same bad-index count is obtained by comparing
$\|-\gamma^{-1}\log_{x_k} p_k\|$ with $\varepsilon$, by the norm law for the logarithm.
```

```{prf:theorem} Conditional RAMMA-WC residual guarantee
:label: thm-riemannian-min-max-acceleration-ramma-wc-count
:enumerator: 13

If the minimizing slices are $\rho$-weakly convex and the upper envelope $\phi$ is finite,
it inherits the weak modulus. In each round, supply an exact saddle witness of the
primal proximal payoff and a feasible approximate saddle of that payoff at tolerance
$\sigma$, with finite slice values for the gap conversion. Use its minimizing coordinate
as the next iterate. The preceding budget, applied to $\phi$, gives the two-thirds
residual guarantee. This is a finite count, so it also gives the success fraction for
uniform sampling of the $n$ indices. For the calls needed to obtain the certificates,
see [](#thm-riemannian-min-max-acceleration-weak-cost).
```

## Why the printed tolerances do not compose

The next tests concern the sufficient conditions in the proof. In particular, they do
not show that the printed algorithm must return a bad point. An inner solver might
achieve a smaller error than the one requested.

```{prf:proposition} The outer accuracy test fails even for a separable quadratic
:label: prop-riemannian-min-max-acceleration-outer-test
:nonumber:

Take $X=Y=[0,r]$ with $0\lt r\le1/8$ and $f(x,y)=(x^2-y^2)/2$. The saddle is
$(0,0)$, both oriented gradients are the identity in their own variable, the moduli
and smoothness constants are one, and $L_{xy}=0$. Each slice is $r$-Lipschitz.
The paper's maximum of the two sensitivity-adjusted Lipschitz bounds thus gives $C=r$.
At $\varepsilon=r^2/4$, the candidate $(r,0)$ satisfies the printed envelope and
response tests $\varepsilon_1=\varepsilon/(4r)$ and $\varepsilon_2=\varepsilon/(8r)$,
but its duality gap is $2\varepsilon$.
```

```{prf:proof} of [](#prop-riemannian-min-max-acceleration-outer-test)
:nonumber:

The upper envelope is $x^2/2$, so the primal error is $r^2/2\le r/16=\varepsilon_1$.
The response at zero is exact. The comparator $(0,0)$ already gives the full gap
$r^2/2$. In general, $d_x^2+d_y^2\le E$ gives $d_x+d_y\le\sqrt{2E}$, not $E$.
```

```{prf:proposition} Substitution in the middle accuracy test
:label: prop-riemannian-min-max-acceleration-middle-test
:nonumber:

Set $L_{xy}=0$, $b=\mu_x+\gamma^{-1}$ and $P=\varepsilon_1^2(\mu_x\gamma)^3/(C_k^2\xi)$.
Here $C_k$ is the proof's gap coefficient for the primal proximal game. For positive
parameters, the printed $\varepsilon_3=\mu_y P/64$ and
$\varepsilon_4=bP/128$ give
$$
\left(\sqrt{2}C_k\sqrt{4\varepsilon_4/b+2\varepsilon_3/\mu_y}\right)^2
=2\left(C_k\sqrt P/4\right)^2.
$$
Thus even the larger printed target $C_k\sqrt P/4$ is not certified by this estimate.
```

```{prf:proposition} Three numerical checks on the parameter table
:label: prop-riemannian-min-max-acceleration-table-test
:nonumber:

Test each level separately with target, curvature factor and gap coefficient one,
$\mu=1$ and proximal parameter $1/16$. Algorithm 4 requires $1/512$. The table's
formulas for $\hat\varepsilon_1$ and $\hat\varepsilon_3$ give $1/256$ and $8$,
respectively. Its $\varepsilon_5=(1/16)/32$ gives the gap upper bound
$\sqrt{2\varepsilon_5}=1/16$, again larger than $1/512$.
```

(ramma-oracle-model)=
## From projection and gradient queries to a saddle point

A call returns its answer and a natural number. **One partial gradient costs one query;
one metric projection costs one query.** Repeated calls use the previous answer and add
the charges. This counts the stated schedule, without caching or early stopping.
Arithmetic, clipping a tangent vector, distances, logarithm and exponential maps and
transport are not charged. In particular a tangent-space clip is not a call to a
feasible-set projection. No payoff value, saddle point, proximal minimizer or stopping
oracle is queried.

Here are the common assumptions for the recursions, in addition to the stated signs,
accuracy and initial feasibility:

- Each domain (`Domain`) is compact and geodesically convex, with a supplied metric
  projection, diameter at most $D\ge0$, an exponential map and the core's cosine and
  transported-log comparisons with curvature parameters $(\kappa,0)$. The two factors
  may have different $\kappa$. Use a common $\xi\ge4\zeta_{2D}-3$ for both.
- A slice has data $a=(\mu,L_a,G_a)$ with $L_a,G_a\gt0$. It is continuous on the domain
  and satisfies the lower and upper first-order inequalities with coefficients $\mu/2$
  and $L_a/2$ on the squared distance. Its ambient gradient norm is at most $G_a$.
  The lower modulus may be negative before regularization.
- A `Regular` game has these properties uniformly for $f(\cdot,y)$ with data $a$ and
  $-f(x,\cdot)$ with data $b$. Each partial gradient is $c=L_{xy}\ge0$-Lipschitz in
  the *other* variable. Write $\mu_x,\mu_y$ for the moduli, $L_x,L_y$ for the
  smoothness bounds, $G_x,G_y$ for the norm bounds and $B=\max\{G_x,G_y\}$. Sion
  and compactness supply the witnesses used in the proofs.

### Counting a single acceleration

```{prf:definition} The common clipped mirror loop
:label: def-riemannian-min-max-acceleration-engine
:nonumber:

Make a proximal call at the starting point and initialize the carried vector to zero.
At each step clip that vector at radius $D$, exponentiate the prescribed fraction at
the previous answer and call the subroutine at the resulting center. Move the clipped
vector to the center, apply the mirror rule with the logarithm of the new answer, then
move the result to that answer. Retain the center, answer, carried vector and total cost.
```

For the two mirror rules used here the coupling fraction is in $[0,1]$. Thus each
center is at most $D$ from a feasible answer and at most $2D$ from **every** feasible
point. Write $\lceil z\rceil_+$ for the
least nonnegative integer at least $z$ and set $\log 0=0$ in the budgets only. With
proximal parameter $\gamma$, positive modulus $\mu$ and target $t\gt0$, set
$$
K=\max\{1/(\gamma\mu),9\xi\},\qquad d=(2\sqrt{\xi K})^{-1},\qquad
T_\gamma(\mu,t)=\frac{td}{4K},\qquad
N_\gamma(\mu,t)=1+\left\lceil\frac{\log_2(2D^2/(\gamma t))}{d}\right\rceil_+ .
$$
In particular, when $1/(\gamma\mu)\ge9\xi$ the tolerance is
$t(\gamma\mu)^{3/2}/(8\sqrt\xi)$. This is the comparison used in
[](#prop-riemannian-min-max-acceleration-table-test).

```{prf:lemma} Uniform calls suffice for absolute accuracy
:label: lem-riemannian-min-max-acceleration-engine-budget
:nonumber:

For a strongly geodesically convex objective, suppose every call at such a center
costs $C$ and meets the absolute test with tolerance $T_\gamma(\mu,t)$. The absolute
mirror loop returns a feasible $u$ with $f(u)\le f(p)+t$ for every feasible $p$
and costs exactly $N_\gamma(\mu,t)C$. The leading one pays for the
initial solve even when no further step is needed.
```

For a smooth slice use the following plan for its own proximal subproblems:
$$
\lambda=1/L_a,\qquad s=(L_a+\zeta_{2D}/\lambda)^{-1},\qquad
R=s(G_a+2D/\lambda),\qquad Z=\zeta_R,\qquad
J_a(z)=1+\left\lceil\frac{\log z}{s\lambda^{-1}/Z}\right\rceil_+ .
$$
Here $R$ controls each trial *before* projection. $Z$ is local to this slice.

```{prf:definition} Projected inner descent
:label: def-riemannian-min-max-acceleration-descent
:nonumber:

From $u$, repeat $u\gets\Pi_X\exp_u[-s(g(u)-\lambda^{-1}\log_u p)]$ at fixed center
$p$. The penalty gradient requires no additional partial-gradient query.
```

```{prf:lemma} Descent is a projected run with its exact cost
:label: lem-riemannian-min-max-acceleration-descent-run
:nonumber:

From any feasible start the $j$ updates satisfy the projected run relation for the
regularized field and cost $2j$ queries.
```

```{prf:definition} The absolute response loop
:label: def-riemannian-min-max-acceleration-response-loop
:nonumber:

Use the absolute mirror rule above with coupling fraction $\xi d/(1+\xi d)$ and
$\gamma=\lambda$. At each center solve by projected descent from the original start.
```

```{prf:proposition} An absolute response from projected steps
:label: prop-riemannian-min-max-acceleration-response-cost
:nonumber:

For $\mu\gt0$, use the same feasible start for every projected subproblem. The
absolute loop attains objective error at most $t$ at cost
$$
Q_a(t)=2N_\lambda(\mu,t)J_a\left(\frac{ZD^2}{2s T_\lambda(\mu,t)}\right).
$$
The distance bound in the projected warm start is uniform over all these centers.
```

### Alternating responses without a best-response oracle

```{prf:definition} A relative call with a projected start
:label: def-riemannian-min-max-acceleration-relative-call
:nonumber:

For a block of length $m$ project the center itself before descent. Use
$\Delta_m=1/(m+1)^2$ at all $m+1$ calls, including initialization. The continuation
with $\Delta_{\max\{m,k\}}$ at index $k$ supplies the infinite run relation used in
the restart theorem; the finite block does not execute calls after $m$.
```

```{prf:lemma} Relative restarts with a prescribed block length
:label: lem-riemannian-min-max-acceleration-restart-cost
:nonumber:

For $\mu\gt0$, set $m=\lceil\sqrt{8320\xi^2/(\lambda\mu)}\rceil_+$. Use the relative
mirror rule of [Riemacon](../riemannian-acceleration-prox/index.md) and start each
new block from the previous output. After $j+1$ blocks from $u$, the objective error
relative to a minimizer $p$ is at most $(\mu/8)4^{-j}d(u,p)^2$. The total charge
is $j+1$ times the charge of a single block.
```

```{prf:lemma} Four relative blocks at a known price
:label: lem-riemannian-min-max-acceleration-four-cost
:nonumber:

With this $m$, four successive blocks from $u$ return a feasible point with objective error at most
$\mu d(u,p)^2/512$ for a minimizer $p$. Their combined cost is
$$
F_a=4(m+1)\left[1+2J_a\left(\frac{78\lambda Z}{2s\Delta_m}\right)\right].
$$
The extra one is the projection at the start of **each call**. The formula needs
neither $p$ nor its distance to $u$, and applies when that distance is zero.
```

```{prf:definition} One computed alternating round
:label: def-riemannian-min-max-acceleration-paid-round
:nonumber:

Run the four blocks on the first slice at $y$, starting from $x$. Run them on the
negative second slice at the **new** first point, starting from $y$. Add both charges.
```

```{prf:theorem} RABR: gap, distance and exact number of queries
:label: thm-riemannian-min-max-acceleration-rabr-cost
:nonumber:

Assume positive moduli and $4c^2\le\mu_x\mu_y$. Put $w=\sqrt{\mu_y/\mu_x}$. For
$e\gt0$ use
$$
n=\left\lceil\log_2\frac{2D^2\max\{w^2,w^{-2}\}}{(e/(2B))^2}\right\rceil_+ .
$$
The output has gap at most $e$, squared product distance to a saddle at most
$(e/(2B))^2$, and cost $A_{a,b}(e)=n(F_a+F_b)$. For a squared-distance target
$u\gt0$ alone take $e=2B\sqrt u$.
```

### One accuracy rule for both envelopes

```{prf:lemma} A common envelope and response target
:label: lem-riemannian-min-max-acceleration-common-target
:nonumber:

For positive moduli and requested gap $e\gt0$, set
$$
t=t_{a,b}(e)=\frac{(e/(2B))^2}{(2(c/\mu_y)^2+1)\,2/\mu_x+4/\mu_y}.
$$
Then $t\gt0$ and $2B\sqrt{(2(c/\mu_y)^2+1)\,2t/\mu_x+4t/\mu_y}=e$.
The square on the requested precision pays for the distance-to-gap conversion.
```

```{prf:definition} The envelope level
:label: def-riemannian-min-max-acceleration-paid-level
:nonumber:

Pass just the first coordinate of each regularized game solve to the mirror loop,
but charge the entire solve. Fix the returned first coordinate and run the absolute
response loop on the negative second slice.
```

```{prf:lemma} A paid envelope solve and one final response
:label: lem-riemannian-min-max-acceleration-level-cost
:nonumber:

For positive moduli, suppose a solver at every allowed center returns a pair for the
primal proximal payoff at gap at most $\sigma=T_\gamma(\mu_x,t)$ and price $C$.
Accelerate the upper envelope using the first outputs. Reconstruct the maximizing
coordinate by one absolute response
at the last first coordinate. This gives gap at most $e$ and costs exactly
$$
P_{a,b,\gamma}(e;C)=N_\gamma(\mu_x,t)C+Q_b(t).
$$
The response is paid once, not once per center.
```

```{prf:proof} of [](#lem-riemannian-min-max-acceleration-level-cost)
:nonumber:

The regularized game has a saddle by Sion. Its gap test implies the absolute proximal
test at the current center. The loop gives primal error at most $t$. By sensitivity,
the exact maximizing response moves at most $c/\mu_y$ times the primal distance.
Use [](#lem-riemannian-min-max-acceleration-ramma-final-response), then compare the
two output slices with the saddle using their ambient bounds. The common target
makes the resulting gap at most $e$.
```

Write $a^+=(\mu_x+\gamma^{-1},L_x+\zeta_{2D}/\gamma,G_x+2D/\gamma)$ and define
$b^+$ similarly with $\eta$ and the second geometry. The cross constant stays $c$.
For the next two results assume $\gamma,\eta\gt0$, $\mu_x+\gamma^{-1},\mu_y\gt0$ and
$$
4c^2\le(\mu_x+\gamma^{-1})(\mu_y+\eta^{-1}).
$$

```{prf:definition} The middle call
:label: def-riemannian-min-max-acceleration-paid-primal
:nonumber:

For a primal center, negate and transpose its regularized payoff. The preceding level
now minimizes the negative lower envelope. At each dual center transpose and negate
again, so RABR solves the original payoff plus the primal penalty **minus** the dual
penalty in the original variable order. Return the reconstructed pair in that order.
```

```{prf:proposition} Full saddle accuracy for the primal subproblem
:label: prop-riemannian-min-max-acceleration-primal-cost
:nonumber:

For any primal center within $2D$ of the whole domain and any $\sigma\gt0$, put
$\tau=T_\eta(\mu_y,t_{b,a^+}(\sigma))$. The middle call returns a $\sigma$-saddle of
the primal proximal payoff at cost
$$
M(\sigma)=P_{b,a^+,\eta}\bigl(\sigma; A_{a^+,b^+}(\tau)\bigr).
$$
This permits a weakly convex original first slice. The budget is independent of both
centers, including centers outside the domains.
```

```{prf:definition} RAMMA with uniform inner budgets
:label: def-riemannian-min-max-acceleration-paid-ramma
:nonumber:

Apply the envelope level to the original game with the middle call as its solver. Use
the given feasible pair as the fixed starting pair for the nested game solves.
```

```{prf:theorem} RAMMA: full gap and exact cost
:label: thm-riemannian-min-max-acceleration-ramma-cost
:nonumber:

Assume also $\mu_x\gt0$. For every $\varepsilon\gt0$, use
$\sigma=T_\gamma(\mu_x,t_{a,b}(\varepsilon))$. The result is an $\varepsilon$-saddle of
$f$, and its charge is exactly $P_{a,b,\gamma}(\varepsilon;M(\sigma))$. In the notation
of the paper the structure is $(T_1+1)((T_3+1)T_5+T_4)+T_2$ if $T_1,T_3$ count mirror
steps and $T_2,T_4,T_5$ count queries. Both initial proximal solves are included.
```

(ramma-weak-output)=
## RAMMA-WC and the uniform output law

Let $\mu_x=-\rho$, $\mu_y\gt0$, $\nu=\gamma^{-1}-\rho\gt0$ and $\gamma,\eta\gt0$.
We still need $4c^2\le\nu(\mu_y+\eta^{-1})$. Only the outer loop changes.

```{prf:proposition} The second shift matters in the weak case
:label: prop-riemannian-min-max-acceleration-weak-printed
:nonumber:

Set $\rho=L_x=c=\xi=1$ and $\mu_y=1/100$. Definition 35 gives $\gamma^{-1}=3$
but leaves $\eta^{-1}=1.09$ unchanged. Then $\nu(\mu_y+\eta^{-1})=2.2\lt4$.
This tests the coupling criterion, not the behavior of a run.
```

```{prf:lemma} Shifts that decouple the weak problem
:label: lem-riemannian-min-max-acceleration-weak-shift
:nonumber:

If $\rho\le L_x$, take $\gamma^{-1}=3\max\{L_x,c\}$ and
$\eta^{-1}=9\xi\mu_y+\max\{2c,\mu_y\}$. Then $\nu\ge2\max\{L_x,c\}\gt0$ and the
shifted dual modulus is at least $2c$, so the product test holds.
```

Write $\phi(x)=\max_{y\in Y} f(x,y)$. Use any $\Delta$ with
$\phi(x_0)-\phi(u)\le\Delta$ for every $u\in X$. This includes the true initial gap.

```{prf:lemma} An initial budget without an optimization oracle
:label: lem-riemannian-min-max-acceleration-initial-gap
:nonumber:

For $\rho\ge0$, one may use $\Delta=G_x D+\rho D^2/2$. Apply the first-order lower
bound at $x_0$ with a maximizing response there and compare at $u$ with that same
response. No knowledge of the maximizing response is needed to set the budget.
```

```{prf:definition} RAMMA-WC path
:label: def-riemannian-min-max-acceleration-weak-path
:nonumber:

For $\varepsilon\gt0$ take
$$
n=\max\left\{1,\left\lceil\frac{24\Delta}{\gamma\varepsilon^2}\right\rceil_+\right\},
\qquad \sigma=\frac{(\gamma\varepsilon)^2}{24(\gamma+\nu^{-1})}.
$$
From $x_0$, take the first output of the middle call at center $x_k$ as $x_{k+1}$.
The internal starting pair stays fixed. There is no final maximizing response.
```

```{prf:theorem} Cost and residuals along the computed path
:label: thm-riemannian-min-max-acceleration-weak-cost
:nonumber:

The path costs exactly $nM(\sigma)$ queries. All $x_0,\ldots,x_n$ are feasible.
For exact proximal points $p_k$ of $\phi$ at $x_k$ with parameter $\gamma$,
$$
3\,\#\{0\le k\lt n:\|{-}\gamma^{-1}\log_{x_k}p_k\|\gt\varepsilon\}\le n.
$$
The $p_k$ exist by the saddle argument and do not enter the recurrence.
```

### Why this residual is the norm of a gradient

For an objective $h$ on $X$ set
$\mathcal M(z)=\inf_{u\in X}\{h(u)+d(u,z)^2/(2\gamma)\}$. The minimization is
constrained; the input $z$ is not. This distinction matters at a boundary point.

```{prf:definition} A gradient in logarithmic coordinates
:label: def-riemannian-min-max-acceleration-log-gradient
:nonumber:

A vector $v\in T_x$ represents the first derivative of $H$ if
$$
H(y)-H(x)-\langle v,\log_x y\rangle=o(d(x,y))\qquad(y\to x)
$$
for arbitrary ambient $y$. In the quotient formulation the value at $y=x$ is zero.
```

```{prf:lemma} Uniqueness from exponential rays
:label: lem-riemannian-min-max-acceleration-log-unique
:nonumber:

In the presence of the exponential map, the vector is unique. If two such vectors
differ by $w\ne0$, along $y=\exp_x(tw)$ for $t\downarrow0$ the difference of the
normalized remainders would have constant absolute value $\|w\|$ and tend to zero.
```

```{prf:theorem} Gradient of the constrained weakly convex envelope
:label: thm-riemannian-min-max-acceleration-envelope-gradient
:nonumber:

Let $h$ be lower semicontinuous and $\rho$-weakly geodesically convex on the compact
domain, with $\gamma\gt0$ and $\nu\gt0$. At $x\in X$ with exact proximal point $p$,
the vector $-\gamma^{-1}\log_x p$ is a gradient of $\mathcal M$ in this sense.
```

```{prf:proof} of [](#thm-riemannian-min-max-acceleration-envelope-gradient)
:nonumber:

Each $y$ with $d(x,y)\lt1$ has a proximal minimizer by lower semicontinuity and
compactness. All four distances in [](#lem-riemannian-min-max-acceleration-weak-moreau)
are at most $D+1$. Divide that estimate by $d(x,y)$: both bounds tend to zero.
```

```{prf:lemma} Equivalence to a Fréchet gradient
:label: lem-riemannian-min-max-acceleration-pullback
:nonumber:

If $T_x$ is complete and the space has an exponential map, the logarithmic condition
is equivalent to $v$ being the gradient of $w\mapsto H(\exp_x w)$ at zero in $T_x$.
Indeed $d(x,\exp_x w)=\|w\|$, and $\exp_x$ and $\log_x$ are inverse. This uses no
choice of coordinates on the rest of the manifold.
```

```{prf:theorem} Uniform sampling for an inexact proximal run
:label: thm-riemannian-min-max-acceleration-prox-sample
:nonumber:

Under the envelope hypotheses, start in $X$ and take $n\ge1$ feasible steps whose
proximal objectives are within $\sigma$ of every feasible comparator. Under the two
inequalities in [](#thm-riemannian-min-max-acceleration-weak-prox-budget), a uniform
index in $\{0,\ldots,n-1\}$ gives an envelope gradient of norm at most $\varepsilon$
with probability at least $2/3$. This is a version of Theorem 34 for the stated
nonpositive-curvature comparison assumptions.
```

```{prf:theorem} Theorem 34 for every curvature bound
:label: thm-riemannian-min-max-acceleration-prox-sample-curved
:nonumber:

Let the upper cosine inequality hold for $\kappa_{\min}$ and the lower one for $\kappa_{\max}$
of any sign. Let $X$ be compact and geodesically convex with diameter at most $D$, and let
$r\gt0$ with $(D+r)\sqrt{\kappa_{\max}}\lt\pi$ if $\kappa_{\max}\gt0$. Let $h$ be $\rho$-weakly
geodesically convex and lower semicontinuous on $X$, and let $\gamma\gt0$ with
$\nu=\gamma^{-1}\delta_D-\rho\gt0$. Let the logarithm at each point of $X$ be continuous on $X$.
For $n\ge1$ feasible steps whose proximal objectives are within $\sigma$ of every feasible
comparator, assume $24(h(x_0)-\ell)\le\gamma n\varepsilon^2$ for a lower bound $\ell$ of $h$ and
$24\sigma(\gamma+\nu^{-1})\le(\gamma\varepsilon)^2$. Then a uniform index in
$\{0,\ldots,n-1\}$ gives, with probability at least $2/3$, a point at which $\mathcal M$ has a
gradient of norm at most $\varepsilon$.
```

In nonpositive curvature $\delta_D=1$ and this is the previous theorem with the same budget. In
positive curvature, $\nu\gt0$ makes every proximal problem at a point of $X$ strongly convex,
which gives the residual count and a unique proximal point. The gradient then exists by Lemma 10
in the form proved in
[Convergence and trade-offs in Riemannian gradient descent and Riemannian proximal point](../riemannian-gd-proximal-point/index.md)
([](#lem-riemannian-gd-proximal-point-moreau-gradient-curved)). The printed theorem has no
condition like $\nu\gt0$. Without a unique proximal point the envelope need not have a gradient
([](#prop-riemannian-gd-proximal-point-moreau-gradient-fails)). On caps of the sphere the
logarithm is continuous ([](#prop-riemannian-gd-proximal-point-moreau-gradient-cap)).

```{prf:theorem} Uniform output of the computed weak method
:label: thm-riemannian-min-max-acceleration-weak-sample
:nonumber:

For $h=\phi$ the same conclusion holds on the RAMMA-WC path at the exact price
$nM(\sigma)$. Each maximizing slice is attained, so lower semicontinuity follows
by fixing a maximizer at the point of comparison. The measure on indices counts a
repeated point once per occurrence, not once per distinct value.
```

(ramma-query-bounds)=
## Query bounds and curvature dependence

The exact counts above use the trial penalty of each plan. We first keep the largest
relevant trial penalty $Z$ explicit, then show when it can be replaced by $3$.
The logarithms below are the ones in the schedules, **before** division by any
contraction or growth factor:

- For a response use the maximum of $1$, the binary logarithm in $N_\lambda$ and
  the natural logarithm in $J_a$. For a relative block use the natural logarithm
  in its $J_a$. For RABR use the binary logarithm in its round count.
- $\Lambda$ is the maximum of $1$ and the two relative block logs for the game
  passed to RABR. It is independent of the requested gap when the game and shifts
  are fixed.
- $H$ is the maximum of $1$ and all the other logs used in the indicated solve:
  the envelope calls' binary logs, their final response logs and the RABR round log,
  each at its own requested target. For the weak method this is just the maximum for
  the middle call at $\sigma$. Its outer horizon is counted separately.

### The smooth and alternating subroutines

```{prf:corollary} Smooth absolute acceleration, with the trial penalty visible
:label: cor-riemannian-min-max-acceleration-response-bound
:nonumber:

For $\mu\gt0$ the response cost for target $t$ satisfies
$$
Q_a(t)\le32 Z\xi\sqrt{\xi\max\{L_a/\mu,9\xi\}}\,H^2.
$$
Indeed $N_\lambda\le4\sqrt{\xi K}\,H$ and $J_a\le4 Z\xi H$; every step costs two
queries. This is the dependence of Corollary 8 with an ambient trial bound.
```

```{prf:corollary} Relative acceleration as a standalone solver
:label: cor-riemannian-min-max-acceleration-relative-rate
:nonumber:

For $\mu\gt0$ and target $t\gt0$, let $l=\tfrac12\log_2(\mu D^2/(8t))$. Take
$1+\lceil l\rceil_+$ relative blocks. The last output has objective error at most $t$,
with the exact block charge above, bounded in total by
$$
2700 Z\xi^2\sqrt{\max\{1,L_a/\mu\}}\,\max\{1,\text{block log}\}\max\{1,l\}.
$$
This is the restarted version of Corollary 27, not just a budget for one inner test.
```

```{prf:proposition} Alternating query bound
:label: prop-riemannian-min-max-acceleration-alternating-bound
:nonumber:

For positive moduli choose $U\ge\max\{1,L_x/\mu_x,L_y/\mu_y\}$. The alternating
schedule costs at most $14400 Z\xi^2\sqrt U\,\Lambda H$. With weak coupling the
accuracy guarantee is [](#thm-riemannian-min-max-acceleration-rabr-cost).
```

### The product of the nested costs

Let $K_x=\max\{1/(\gamma\mu_x),9\xi\}$ when $\mu_x\gt0$, and similarly $K_y$
with $\eta,\mu_y$. For the inner game put
$$
U=\xi+\frac{L_x+\zeta_{2D}^{X}/\gamma}{\mu_x+\gamma^{-1}}
     +\frac{L_y+\zeta_{2D}^{Y}/\eta}{\mu_y+\eta^{-1}}.
$$

```{prf:lemma} Middle call before choosing shifts
:label: lem-riemannian-min-max-acceleration-primal-bound
:nonumber:

For $\mu_x+\gamma^{-1},\mu_y\gt0$, take $Z$ bounding the two shifted trial penalties.
Then $M(\sigma)\le58000 Z\xi^2\sqrt{\xi K_y U}\,\Lambda H^2$. The final first-coordinate
response uses one of those two shifted scales and fits in this bound.
```

```{prf:lemma} Full cost before choosing shifts
:label: lem-riemannian-min-max-acceleration-total-bound
:nonumber:

For $\mu_x,\mu_y\gt0$ include also the unshifted dual trial penalty in $Z$. Then the
total cost of the strong schedule is at most
$240000 Z\xi^3\sqrt{K_x K_y U}\,\Lambda H^3$.
The final dual response uses the original scale, but its condition number is bounded
by $9 K_y U$. These two cost inequalities are arithmetic; the coupling condition is
needed for correctness, not for estimating the counts.
```

```{prf:lemma} Precision dependence of the strong logarithms
:label: lem-riemannian-min-max-acceleration-strong-log
:nonumber:

For fixed problem data and shifts, and $0\lt e\le1$,
$H(\varepsilon e)\le H(\varepsilon)+8\log_2(1/e)$ for the strong method.
Each envelope squares the requested reduction factor and the RABR round logarithm
uses the square once more.
```

```{prf:lemma} Precision dependence of the weak logarithms
:label: lem-riemannian-min-max-acceleration-weak-log-growth
:nonumber:

The same inequality holds for the weak method. Here the first square comes from
$\sigma\propto\varepsilon^2$ rather than from the outer acceleration. Both estimates
hold also at $D=0$ under the zero-log convention.
```

### Why the trial penalty costs no extra power of curvature

```{prf:lemma} A uniform trial radius
:label: lem-riemannian-min-max-acceleration-plan-radius
:nonumber:

If $G_a\le2D L_a$ then $R\le2D$ and $\zeta_R\le\xi$. This sufficient condition is
not required for the exact counts.
```

```{prf:lemma} The step denominator controls the curvature of the trial
:label: lem-riemannian-min-max-acceleration-trial-penalty
:nonumber:

Under the same condition $\zeta_R\le3$, independently of $\xi$.
```

```{prf:proof} of [](#lem-riemannian-min-max-acceleration-trial-penalty)
:nonumber:

Since $\lambda=1/L_a$, the step is $1/[L_a(1+\zeta_{2D})]$. Hence
$$
R\sqrt{-\kappa}\le\frac{4D\sqrt{-\kappa}}{1+\zeta_{2D}}\le2,
\qquad \zeta_R\le1+R\sqrt{-\kappa}\le3.
$$
The middle inequality uses $2D\sqrt{-\kappa}\le\zeta_{2D}$. Merely substituting
$R\le2D$ would lose this saving.
```

```{prf:lemma} The gradient condition survives regularization
:label: lem-riemannian-min-max-acceleration-shift-bound
:nonumber:

If $G_a\le2D L_a$ then $G_a+2D/\gamma\le2D(L_a+\zeta_{2D}/\gamma)$. This is why
the constant trial penalty extends to nested solves without assuming that each
new constrained minimizer is a gradient zero.
```

```{prf:corollary} A single objective with a feasible gradient zero
:label: cor-riemannian-min-max-acceleration-zero-rate
:enumerator: 22

For a positive modulus and $L_a$-Lipschitz transported gradient vanishing somewhere
in the domain, set $G_a=DL_a$ with $D\gt0$. The absolute response at target $t\gt0$
attains that accuracy using at most $96\xi\sqrt{\xi\max\{L_a/\mu,9\xi\}}\,H^2$
queries. The solver does not need the location of the zero.
```

### Strong and weak rates

Write $s(\mu)=9\xi\mu+\max\{2c,\mu\}$. Let $L$ bound $L_x,L_y,c$ and, for the
strong result, also $\mu_x,\mu_y$. Thus one can use the paper's $\max\{L_x,L_y,c\}$
when it bounds the moduli. Neither an ordering of the moduli nor equal within-slice
smoothness is required. The next two results assume $G_i\le2DL_i$ in each variable.

```{prf:theorem} Strong RAMMA rate with corrected shifts and tolerances
:label: thm-riemannian-min-max-acceleration-strong-rate
:nonumber:

For positive moduli use $\gamma^{-1}=s(\mu_x)$ and $\eta^{-1}=s(\mu_y)$. The output
is an $\varepsilon$-saddle. Its total query count is at most
$$
14\,400\,000\,\xi^3\sqrt{\xi\left(\frac{L_x}{\mu_x}+\frac{L_y}{\mu_y}
   +\frac{\xi L c}{\mu_x\mu_y}+\xi^2\right)}\,\Lambda H^3.
$$
```

```{prf:proof} of [](#thm-riemannian-min-max-acceleration-strong-rate)
:nonumber:

The shifted moduli each dominate $2c$, so [](#thm-riemannian-min-max-acceleration-ramma-cost)
applies. The two shifted ratios are at most $L_i/s(\mu_i)+\xi$. Using
$9\xi\mu\le s(\mu)\le10\xi\mu+2c$ gives
$$
K_x K_y U\le400\xi\left(L_x/\mu_x+L_y/\mu_y+\xi Lc/(\mu_x\mu_y)+\xi^2\right).
$$
Substitute in [](#lem-riemannian-min-max-acceleration-total-bound) with $Z=3$.
```

```{prf:theorem} RAMMA-WC rate with corrected dual shift
:label: thm-riemannian-min-max-acceleration-weak-rate
:nonumber:

For $\mu_x=-\rho$, $\rho\le L_x$ and $\mu_y\gt0$, use the shifts of
[](#lem-riemannian-min-max-acceleration-weak-shift). The two-thirds residual guarantee
holds on a nonempty horizon at cost at most
$$
\left(1+\frac{72L\Delta}{\varepsilon^2}\right)
1\,392\,000\,\xi^3\sqrt{\xi+L/\mu_y}\,\Lambda H^2.
$$
```

```{prf:proof} of [](#thm-riemannian-min-max-acceleration-weak-rate)
:nonumber:

The prefactor bounds the number of primal calls. The shifted primal ratio is at most
$2\xi$ because $\gamma^{-1}\ge3L_x$ and $\rho\le L_x$. The shifted dual ratio is at
most $L_y/s(\mu_y)+\xi$, so $\xi K_y U\le64\xi^2(\xi+L/\mu_y)$. Apply
[](#lem-riemannian-min-max-acceleration-primal-bound) with $Z=3$.
```

### Supplying the ambient gradient bounds

The paper's setting assumes a common feasible gradient zero. This is stronger than
constrained optimality. It is one way to supply the bounds, not a requirement for
the exact schedules. In particular we do **not** infer it from the smoothness and
strong concavity in the statement of Theorem 13 alone.

```{prf:lemma} From transported and cross estimates to a norm bound
:label: lem-riemannian-min-max-acceleration-gradient-bound
:nonumber:

If the partial gradient vanishes at a feasible pair, varies within its own slice
with transported Lipschitz constant $L_i$ and across slices with constant $c$, its
norm is at most $2D\max\{L_i,c\}$. Move one coordinate at a time; the two norm
changes are at most $DL_i$ and $Dc$.
```

```{prf:lemma} Calibration from the two gradient fields
:label: lem-riemannian-min-max-acceleration-calibrate
:nonumber:

Take $D\gt0$. Assume the first-order lower inequalities of the slices, Lipschitz
transported gradients, the two cross bounds, and a common feasible zero. Replace
$L_i$ in each plan by $\bar L_i=\max\{L_i,c\}$ and use $G_i=2D\bar L_i$. Then the
game is regular with these data. The old norm fields are discarded. The upper model
comes from the transported bound, and the upper model and gradient bound give
continuity.
```

```{prf:corollary} Strong rate with the original smoothness constants
:label: cor-riemannian-min-max-acceleration-calibrated-rate
:nonumber:

If the calibrated game is regular, the strong rate holds for its run with coefficient
$28\,800\,000$ and the **original** $L_x,L_y$ under the radical. Use the logs of the
calibrated plan. The extra ratios $c/\mu_x$ and $c/\mu_y$ are each bounded by
$\xi Lc/(\mu_x\mu_y)$, so the estimate also covers dominant cross sensitivity.
```

```{prf:corollary} Weak rate and gradient of the sampled output
:label: cor-riemannian-min-max-acceleration-calibrated-weak
:nonumber:

For the calibrated regular game with complete first tangent spaces, the weak rate
holds with the **same** coefficient and the logs of the calibrated plan. For $k$
uniform on $\{0,\ldots,n-1\}$, with probability at least $2/3$ the point $x_k$ is
feasible and the Fréchet gradient at zero of $v\mapsto\mathcal M(\exp_{x_k} v)$ for
$h=\phi$ has norm at most $\varepsilon$. Calibration leaves the prescribed primal
shift unchanged since $\max\{\bar L_x,c\}=\max\{L_x,c\}$.
```

### Removing strong convexity on either side

```{prf:proposition} Two-sided regularization with a counted solver
:label: prop-riemannian-min-max-acceleration-regularized-run
:nonumber:

For $D\gt0$ and nonnegative moduli set $\delta=\varepsilon/(2D^2)$. Add
$\delta d(x,x_0)^2/2$ and subtract $\delta d(y,y_0)^2/2$. Run strong RAMMA at target
$\varepsilon/2$ with shifts $s(\mu_i+\delta)$. The original gap is at most
$\varepsilon$, at exactly the strong schedule's cost on that game. The two comparator
penalties together cost at most $\varepsilon/2$ in accuracy.
```

```{prf:corollary} One bound for the convex–concave and one-sided strong cases
:label: cor-riemannian-min-max-acceleration-regularized-rate
:nonumber:

For a regular calibrated game with $L$ also bounding both original moduli, the
preceding construction returns an $\varepsilon$-saddle at cost at most
$$
28\,800\,000\,\xi^3\sqrt{\xi\left(\frac{L_x}{\mu_x+\delta}+\frac{L_y}{\mu_y+\delta}
  +\frac{\xi(L+\xi\delta)c}{(\mu_x+\delta)(\mu_y+\delta)}+\xi^2\right)}\,\Lambda H^3.
$$
Both logarithmic factors refer to the regularized game at target $\varepsilon/2$.
```

This form keeps the two original moduli visible. For fixed data the polynomial factor
is at most of order $1/\sqrt{\varepsilon}$ when just one modulus vanishes; if both
vanish, the coupling term can give $1/\varepsilon$ and disappears when $c=0$. Here
$\delta$ changes with the target: the fixed-game logarithm lemmas do not assert uniform
bounds on $\Lambda,H$ for this family.

:::{admonition} Stronger than the paper
:class: tip

- **Theorems 10 and 13.** For the corrected schedules the leading curvature powers
  outside the square roots are $7/2$ instead of $9/2$ in the strong rate and $3$
  instead of $4$ in the weak rate. Here $\xi=4\max_i\zeta^i_{2D}-3$ is of order
  $\max_i\zeta^i_D$; in the strong display we have moved $\sqrt\xi$ outside.
  The improvement comes from [](#lem-riemannian-min-max-acceleration-trial-penalty)
  and [](#lem-riemannian-min-max-acceleration-shift-bound). The rates allow unequal
  $L_x,L_y$ and either ordering of the positive moduli. They apply under direct gradient
  bounds or the calibrated hypotheses ([](#thm-riemannian-min-max-acceleration-strong-rate),
  [](#thm-riemannian-min-max-acceleration-weak-rate),
  [](#cor-riemannian-min-max-acceleration-calibrated-rate),
  [](#cor-riemannian-min-max-acceleration-calibrated-weak)).
- **Theorem 3 and Corollary 4.** The existence proof works in the abstract geodesic spaces
  without any differentiable structure or curvature comparisons. For the convex–concave
  corollary, a positive modulus is needed only for a support at the two anchors on the
  noncompact sides ([](#thm-riemannian-min-max-acceleration-sion),
  [](#cor-riemannian-min-max-acceleration-sion-convex-concave)).
- **Proposition 5.** The round inequality retains both the probe penalty and the unused
  comparison slack. The radius theorem uses the actual joint-field Lipschitz constant
  and allows any step satisfying the combined inequality, rather than allocating half
  of the curvature coefficient to each term
  ([](#lem-riemannian-min-max-acceleration-rceg-comparison),
  [](#prop-riemannian-min-max-acceleration-rceg-rate)).
- **Proposition 6 and Lemma 25.** The one-step comparison keeps a squared projection
  residual, and the geometric rate uses the factor $1-\min\{1,\eta\mu/\zeta_R\}$ in place
  of the proof's $1-\mu/(4L\zeta_R)$ when $\eta=1/L$. It allows every $0\lt\eta\le1/L$ and
  does not need compactness given the run. The one-step estimate applies against any feasible
  comparator ([](#lem-riemannian-min-max-acceleration-prgd-model),
  [](#prop-riemannian-min-max-acceleration-prgd-round),
  [](#prop-riemannian-min-max-acceleration-prgd-rate)).
- **Lemma 40.** Each distance bound uses strong convexity or concavity on just the first
  slice, and a cross-gradient estimate only at the second response. The parameter space
  of the responses need only be a metric space
  ([](#lem-riemannian-min-max-acceleration-min-lipschitz),
  [](#lem-riemannian-min-max-acceleration-max-lipschitz)).
- **Lemmas 36 and 40.** For inheritance of the modulus, the optimized variable can be an
  arbitrary index set. Neither attainment, semicontinuity nor any convexity in that variable
  is required ([](#lem-riemannian-min-max-acceleration-upper-convex),
  [](#lem-riemannian-min-max-acceleration-lower-concave)).
- **Lemma 11.** The bounds do not need Hadamard comparisons or closed feasible sets. Growth
  is used only on the indicated slices; the distance-to-gap comparisons take the two response
  sensitivities separately and do not require a smoothness bound if those sensitivities are
  already known ([](#lem-riemannian-min-max-acceleration-gap-to-distance),
  [](#lem-riemannian-min-max-acceleration-approx-response),
  [](#lem-riemannian-min-max-acceleration-distance-to-gap)).
- **Theorem 7.** The explicit bound applies at every output, with any fixed nonnegative
  absolute tolerance and with $\xi\ge4\zeta_{2D}-3$. Given a run, it needs neither
  compactness nor a minimizer among the comparators
  ([](#prop-riemannian-min-max-acceleration-sc-rate)).
- **Theorem 9.** The weighted squared distance contracts by $1/2$ instead of $3/5$,
  also at equality in the weak-coupling threshold. The ordinary distance bound needs
  no equality of the within-slice smoothness constants
  ([](#lem-riemannian-min-max-acceleration-rabr-sensitivity),
  [](#thm-riemannian-min-max-acceleration-rabr-rate),
  [](#cor-riemannian-min-max-acceleration-rabr-unweighted)).
- **Lemma 37.** The regularized radius bound holds on constrained domains, with distinct
  weights and an explicit allowance for an approximate saddle
  ([](#lem-riemannian-min-max-acceleration-regularized-radius)).
- **Corollary 8.** The explicit projected-step budget allows every $\gamma\gt0$ and
  uses the improved contraction, without the factor $2$ in front of the inner logarithmic
  budget ([](#cor-riemannian-min-max-acceleration-sc-projected-accuracy)).
:::

:::{note}
**Differences from the paper.** Exact best responses occur as witnesses in proofs;
the algorithms compute approximate responses. The gap lemmas use real suprema and infima with explicit
nonemptiness and boundedness, or with witnesses of attainment. The Sion theorem uses
saddle inequalities directly and states the minimax equality in the extended reals. First-order optimality and
strong monotonicity used here (Proposition 38 and Lemma 39 of the paper) are results of the
[core](../riemannian-optimization-core/index.md). Corrected extragradient remains a run
relation with explicit comparison radii and comparator scope.

The general run theorems permit other solvers with suitable certificates. The separate
charged recursions produce those certificates on compact domains with the stated geometry.
They use the capped absolute mirror rule, reciprocal slice smoothness for the final
response solves, fixed feasible starts, and uniform accuracies and shifts derived here,
not the printed parameter table. The counts are for partial-gradient and projection
oracles, not the cost of implementing projection. In the weak case the measure is on
pre-update indices; no source of random bits is implemented. The derivative is taken
in exponential coordinates, not through an atlas of smooth manifolds.
:::

## Coverage

Covered: Theorem 3, Corollary 4 and Lemma 19 (saddle-point existence and minimax equality),
Algorithm 3 and Proposition 5 (RCEG radii, squared-distance rate and comparator-gap bounds),
Proposition 6 and Lemma 25 (projected descent and warm starts), Algorithm 4, Lemmas 20
and 21 and Theorem 7 (absolute-accuracy Riemacon-SC), Corollaries 8, 22 and 27 (smooth
absolute and restarted relative solvers), Lemma 11, and the value and response bounds
of Lemmas 36 and 40, including a counterexample to one-slice attainment implying
all-slice attainment.

Algorithm 1 and Theorem 9 have distance, gap and query bounds. For Algorithm 2, Theorem 10
and Lemmas 29–31, both conditional transfers and a corrected end-to-end solver are
covered. Corollary 12 has a two-sided regularization bound for nonnegative moduli,
with the radius estimate of Lemma 37. For Algorithm 5, Definition 35 and Theorems 13
and 34 the results include uniform sampling, a first-order expansion and a pullback
gradient, and the corrected RAMMA-WC query bound. The uniform sampling of Theorem 34 also holds
for every curvature bound, if $\gamma^{-1}\delta_D\gt\rho$ and the logarithm is continuous
([](#thm-riemannian-min-max-acceleration-prox-sample-curved)). The other weak results use
nonpositive curvature comparisons.

The results do not validate the unmodified shifts and precision table, assert failure
of the resulting iterates, or prove a lower bound. They do not derive the geometric
comparison axioms from sectional curvature, implement the oracles or measure runtime.

## The formal statements at a glance

```{literalinclude} ../../lean/Lemmata/RiemannianMinMax/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/riemannian-min-max-acceleration.md
```

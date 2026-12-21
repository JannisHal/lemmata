---
title: Reinforcement Learning under Model Mismatch [formalization]
numbering:
  headings: false
---

```{include} ../_generated/provenance/reinforcement-learning-model-mismatch.md
```

:::{note}
This entry formalizes results of *Reinforcement Learning under Model Mismatch* by Aurko Roy,
Huan Xu, and Sebastian Pokutta [@roy2017reinforcement]: Lemma 3.2, Theorem 3.3 for synchronous
simulator samples, and the deterministic content of Remarks 3.4–3.5. It extends tabular
learning to one state-action pair at a time, including a single exploratory trajectory.
It also proves the trajectory minimax result credited there to Arnab Nilim and Laurent
El Ghaoui (Theorem 2.2) under rectangular uncertainty. For a fixed policy it treats weighted projection
(Lemma 4.2, Theorem 4.3 and Corollary 4.4) and extends it to two one-transition updates:
projected TD in value space and ordinary TD(0) in parameter space. It gives counterexamples
and corrected sampled results for Corollary 3.6 and Theorem 3.9, including bounded
stopped episodes with every-visit or restart traces. Both trace rules can fail even
with zero mismatch and full visitation. In Section 4.2 it checks
a corrected directional form of Lemma 4.5 and examines the formulas used in Theorem 4.6
and Corollary 4.7, including failures of attraction to the projected equilibria. For
affine targets it proves two-timescale convergence of corrected linear GTD2 and TDC.
For nonlinear features it proves attraction to the stationary set under explicit
smoothness, sampling and step assumptions. Even then the corrected algorithms can
reach an unstable equilibrium from zero. Result numbers refer to arXiv v2.
:::

:::{admonition} Errata
:class: warning

- **Section 2 (nonstationary policies).** The continuation in the first recurrence must
  use the [remaining policy](#thm-reinforcement-learning-model-mismatch-recursion), not
  restart the sequence at its first action. [One state](#ex-reinforcement-learning-model-mismatch-clock)
  already distinguishes the two values.
- **Theorem 2.2 (scope of the restatement).** To use the row-wise Bellman formula, allow
  the maximizing rows to be chosen together, as in the state-action model used later.
  Projecting an arbitrary set of transition matrices onto individual rows can enlarge
  nature's choices. The [coupled example](#ex-reinforcement-learning-model-mismatch-hull)
  separates the two evaluations, not the two orders of play.
- **Proof of Theorem 3.3 (support differences).** The absolute difference of two support values
  need not be bounded by the absolute support value of the difference. For instance, on the
  two-coordinate simplex, $v=(0,0)$ and $w=(0,1)$ give a left side of $1$ and a right side of $0$.
  The [absolute row-mass bound](#lem-reinforcement-learning-model-mismatch-row-mass) uses the
  supremum of the absolute pairings instead. In particular it does not treat the signed proxy rows
  as probabilities. The [mismatch estimate](#lem-reinforcement-learning-model-mismatch-support-gap)
  chooses a nearby true row for each proxy row, rather than taking the maximum over all pairs.
- **Proof of Theorem 3.3 (sampled update).** In the stochastic-approximation rewrite, evaluate the
  mean map and center the next-state term using the table *before* the sample. The discount
  multiplies the centered next-state term. The [mean update](#lem-reinforcement-learning-model-mismatch-sample-mean)
  and [centered target bound](#lem-reinforcement-learning-model-mismatch-centered-target) use these
  conventions.
- **Remarks 3.4–3.5.** Use Lemma 3.2's $\ell_1$ discrepancy in Remark 3.4 rather than the
  weighted expression from Section 4. In Remark 3.5, the nominal and robust fixed points use
  different continuation values. Their difference is not just the support of the offsets at
  the robust value: even [a row with no uncertainty](#ex-reinforcement-learning-model-mismatch-safe-row)
  can have nonzero Q-error. The conclusion about arbitrarily large absolute losses survives.
- **Corollary 3.6.** Fixed exploration changes the mean operator even when $\beta=0$.
  The [one-state example](#ex-reinforcement-learning-model-mismatch-sarsa-shift) gives its exact
  bias. A [paired update](#ex-reinforcement-learning-model-mismatch-paired) cannot converge to
  the stated optimum on any path. The [almost-sure shift](#ex-reinforcement-learning-model-mismatch-sampled-shift)
  does not require that particular coupling. The one-state example preserves the cheapest
  action, but a [two-state instance with independent draws](#cor-reinforcement-learning-model-mismatch-independent-loss)
  eventually selects a strictly suboptimal policy almost surely. The same loss occurs
  [along a single exploratory trajectory](#thm-reinforcement-learning-model-mismatch-online-separation)
  where Q-learning recovers the optimum. Thus both the exact table claim and the
  zero-mismatch policy guarantee fail.
- **Theorem 3.9.** Scaling every eligibility weight changes the printed test without changing
  the direction of a mean update. The [divergent example](#thm-reinforcement-learning-model-mismatch-trace-divergence)
  passes that test with positive weights. The geometric sum starting at lag zero is
  $1/(1-\vartheta\lambda)$, not $\vartheta\lambda/(1-\vartheta\lambda)$. The latter counts
  only the tail. This is **not just a normalization error**. On a
  [three-state cycle](#thm-reinforcement-learning-model-mismatch-cycle-failure), both
  geometric rules have no limit even with exact probability rows, a unit of fresh
  weight per state per episode and Robbins–Monro steps. The test passes for every
  finite $\rho$. [Shorter traces](#thm-reinforcement-learning-model-mismatch-cycle-recovery)
  restore convergence without changing anything else.
- **Proof of Theorem 3.9.** The sampled TD error at a fixed point is zero in
  [conditional mean](#lem-reinforcement-learning-model-mismatch-episode-fixed), not
  pathwise. In the first noise rewrite remove the extra discount before the realized
  sum. Keep $z_m(i)$ in the cost sum defining $b_t$ and bound differences directly:
  the support term in $A_t$ need not be additive. Global step conditions alone do not
  ensure divergent effective steps for every state. For [forward batches](#thm-reinforcement-learning-model-mismatch-sampled-forward)
  normalize by the initial weight. The [stopped-episode replacement](#thm-reinforcement-learning-model-mismatch-episode-limit)
  uses the actual simulator law, counts only fresh trace mass for the clock and pairs
  each carried subtraction with the preceding transition.
- **After Assumption 4.1.** Domination of every transition probability is sufficient,
  not necessary, for a projected contraction. In the [missing-edge example](#ex-reinforcement-learning-model-mismatch-missing-edge)
  no finite domination constant works, but every projected map contracts.
- **Section 4.1.** The weighted sum of squares is the *square* of the norm. Require positive
  stationary weights. In Lemma 4.2 use [absolute products](#lem-reinforcement-learning-model-mismatch-pairing):
  signed products do not admit the printed termwise comparison. In Theorem 4.3 bound both
  orders of the support difference before squaring, apply domination to absolute coordinates,
  and use [Jensen and stationarity](#lem-reinforcement-learning-model-mismatch-stationarity).
  The strict inequality concerns distinct value vectors, not distinct parameters producing
  the same vector.
- **Corollary 4.4.** Require the smallness test of Theorem 4.3. Assumption 4.1 alone
  allows a [negative right-hand side](#ex-reinforcement-learning-model-mismatch-negative-bound)
  even when all the fixed points exist. In the proof, bound the norm of the target
  difference before adding a scalar error bound.
- **After Corollary 4.4.** A projected contraction alone does not justify convergence of
  sampled algorithms. Even with the correct [stationary law at each time](#ex-reinforcement-learning-model-mismatch-pair-law),
  a trajectory [can miss a state forever](#ex-reinforcement-learning-model-mismatch-stationary-failure).
  This is a sampling obstruction, not a counterexample to the deterministic corollary.
- **Opening of Section 4.2.** On-policy sampling does not by itself give convergence
  to $v_\pi$ with linear features. The [constant-feature example](#ex-reinforcement-learning-model-mismatch-on-policy)
  rules out that limit on every path. The [linear TD theorem](#thm-reinforcement-learning-model-mismatch-linear-limit)
  gives a projected fixed point; recovering the true value requires more, for example
  exact uncertainty and representability.
- **Section 4.2 and Lemma 4.5.** The tangent Gram matrix is $\Phi^\top\Xi\Phi$. With
  projection onto the tangent *space through zero*, the losses in (119) and (120)
  [can differ](#ex-reinforcement-learning-model-mismatch-losses). For (120) project the
  residual, or project the target onto the affine plane through the current value. The
  offset support in the linear TD error must carry the same discount as the sampled value.
- **Theorem 4.6.** A Lipschitz feature Jacobian does not make the maximizing row constant.
  The proof drops its variation; a [linear feature example](#ex-reinforcement-learning-model-mismatch-kink)
  already gives a nondifferentiable loss. Even with no uncertainty the nonlinear GTD2
  update [can freeze](#ex-reinforcement-learning-model-mismatch-frozen) away from stationarity
  for the literal (119). In fact it stays [away from all projected equilibria](#ex-reinforcement-learning-model-mismatch-gtd-failure).
- **Theorem 4.6 and Corollary 4.7, after correcting the formulas.** Stationarity is
  not stability. With a smooth signed proxy and an interior zero of the moment loss the
  [corrected methods](#ex-reinforcement-learning-model-mismatch-trap-failure) can
  reach an [unstable equilibrium](#thm-reinforcement-learning-model-mismatch-trap-escape)
  with positive probability. The local-minimum conclusion in the short version also fails.
  The [replacement](#thm-reinforcement-learning-model-mismatch-nonlinear-robust) proves
  tracking and attraction to the full stationary set, not just its stable points.
- **Projected field (127)–(128).** Use a right limit and the feasible cone, not a
  two-sided derivative or just the boundary tangent space. Even an interval gives
  [different one-sided limits](#ex-reinforcement-learning-model-mismatch-boundary) and
  a [discontinuous projected field](#ex-reinforcement-learning-model-mismatch-jump).
- **Corollary 4.7.** In (115) discount the next feature; in (126) multiply it by the
  fitted weight pairing. Both omissions matter in a [one-state example](#ex-reinforcement-learning-model-mismatch-updates).
  The [corrected mean directions](#thm-reinforcement-learning-model-mismatch-directions)
  retain both factors. The [printed iterations](#ex-reinforcement-learning-model-mismatch-missing-factors)
  need not approach even the set of all equilibria. For linear TDC (116) the
  [counterexample using (108)](#ex-reinforcement-learning-model-mismatch-tdc-failure)
  depends on omitting the discount on the support. Use (48) instead. With affine
  targets and nonsingular moments, the [corrected linear iterations](#thm-reinforcement-learning-model-mismatch-gtd-limit)
  converge without assuming convergence of either component.
:::

The [reinforcement learning core](../reinforcement-learning-core/index.md) gives the general
sampling, trajectory and approximation results used below. Links in the text lead to their
checked statements; the uncertainty model, applications and counterexamples live here.

## Finite transition rows and their support values

The simulator is a finite discounted cost model: there are nonempty finite state and action
sets, a cost $c_i$ for each state-action pair $i=(s,a)$, a discount
$0\le\vartheta<1$, and a nominal probability row $p_i$. The simulator supplies next-state
samples; the algorithm need not know $p_i$.

For each pair, the true confidence offsets $U_i$ and proxy offsets $\widehat U_i$ are nonempty
compact sets, with $U_i\subseteq\widehat U_i$. We require $p_i+U_i$ to consist of probability
rows. The proxy $p_i+\widehat U_i$ does not have this restriction. Each pair has its own row
set; there is no coupled constraint across different rows. Write $\sigma_U(v)=\max_{u\in U}u^\top v$.

```{prf:lemma} Translating the support function
:label: lem-reinforcement-learning-model-mismatch-translation
:nonumber:

For any nonempty compact row set $U$ and any finite vectors $p,v$,
$\sigma_{p+U}(v)=p^\top v+\sigma_U(v)$.
```

The nominal part $p^\top v$ can therefore be estimated by a single next-state sample; the
confidence term $\sigma_U(v)$ is a separate linear optimization over the offsets.

```{prf:lemma} The directed discrepancy
:label: lem-reinforcement-learning-model-mismatch-discrepancy
:nonumber:

For nonempty compact $U,\widehat U$, both extrema in
$\beta(U,\widehat U)=\max_{y\in\widehat U}\min_{x\in U}\|y-x\|_1$ are attained.
A number $b$ bounds this discrepancy if and only if every $y\in\widehat U$ has a witness
$x\in U$ with $\|y-x\|_1\le b$.
```

The inner minimum is a distance to $U$, so it is continuous in the offset. This also gives
attainment of its outer maximum. Write $\beta=\max_i\beta(U_i,\widehat U_i)$ for the paper's
uniform discrepancy. The comparison lemmas also work with any supplied common upper bound.

```{prf:lemma} Support gap for nested confidence regions
:label: lem-reinforcement-learning-model-mismatch-support-gap
:enumerator: 3.2

Let $U\subseteq\widehat U$, with both sets nonempty and compact, and suppose every proxy offset
has a true offset within $b$ in $\ell_1$. Then
$$
0\le\sigma_{\widehat U}(v)-\sigma_U(v)\le b\|v\|_\infty.
$$
The difference is unchanged by translating both sets by the same nominal row.
```

For a maximizing proxy offset $y$, use a nearby true offset $x$. Hölder's inequality bounds
$(y-x)^\top v$ by $b\|v\|_\infty$; set inclusion gives the other direction.

## The true and proxy Q-tables

For a table $Q$, let $V_Q(s)=\min_a Q(s,a)$. The true and proxy Bellman maps are
$$
 (BQ)_i=c_i+\vartheta\sigma_{p_i+U_i}(V_Q),\qquad
 (\widehat BQ)_i=c_i+\vartheta\sigma_{p_i+\widehat U_i}(V_Q).
$$
Taking the action minimum is nonexpansive in the sup norm.

```{prf:lemma} Absolute row mass controls the support map
:label: lem-reinforcement-learning-model-mismatch-row-mass
:nonumber:

For a nonempty compact set $P$ of rows with $\|p\|_1\le L$ for every $p\in P$,
$$
 |\sigma_P(v)-\sigma_P(w)|\le L\|v-w\|_\infty.
$$
The rows need not be probabilities.
```

Use a supporting row for $v$ for the upper difference, and a supporting row for $w$ for the
reverse difference. This estimate yields both contraction moduli.

```{prf:theorem} True Bellman contraction
:label: thm-reinforcement-learning-model-mismatch-true-contraction
:nonumber:

The true robust Q-map $B$ contracts the sup-norm distance by a factor at most $\vartheta$.
```

```{prf:theorem} Proxy Bellman contraction
:label: thm-reinforcement-learning-model-mismatch-proxy-contraction
:nonumber:

If $b\ge0$ bounds the directed discrepancy of every pair and $\vartheta(1+b)<1$, the
proxy Q-map $\widehat B$ contracts by a factor at most $\vartheta(1+b)$.
```

Each true row has absolute mass $1$. A proxy row $p_i+y$ has absolute mass at most
$\|p_i+x\|_1+\|y-x\|_1\le1+b$ for a nearby true offset $x$.

```{prf:theorem} Unique fixed points and deterministic iteration
:label: thm-reinforcement-learning-model-mismatch-fixed-points
:nonumber:

Under the proxy contraction condition, $B$ and $\widehat B$ have unique fixed points
$Q^\star$ and $\widehat Q$. Their respective deterministic Bellman iterations converge
from every initial table.
```

```{prf:theorem} Model-mismatch bias (fixed-point part of Theorem 3.3)
:label: thm-reinforcement-learning-model-mismatch-bias
:nonumber:

With $\beta$ the maximum directed discrepancy and $\vartheta(1+\beta)<1$,
$$
 \|\widehat Q-Q^\star\|_\infty
 \le \frac{\vartheta\beta}{1-\vartheta(1+\beta)}\,\|Q^\star\|_\infty.
$$
In particular the two tables agree when $\beta=0$.
```

At $Q^\star$, the residual of the proxy map is at most
$\vartheta\beta\|Q^\star\|_\infty$ by the support gap. A contraction bounds the distance
to its fixed point by the residual divided by one minus its modulus.

```{prf:lemma} When the relaxation is exact (Remark 3.4)
:label: lem-reinforcement-learning-model-mismatch-exact
:nonumber:

$\beta=0$ if and only if $U_i=\widehat U_i$ for every state-action pair $i$.
```

Indeed, a nearest true offset at distance zero must be the proxy offset itself.
This characterizes equality of the sets, not a necessary condition for equal fixed points.

## Ordering the tables and comparing stationary policies

```{prf:theorem} The proxy fixed point is an upper comparison table
:label: thm-reinforcement-learning-model-mismatch-order
:nonumber:

Whenever $Q^\star$ and $\widehat Q$ are true and proxy fixed points, respectively,
$Q^\star\le\widehat Q$ coordinatewise.
```

Since $B\widehat Q\le\widehat B\widehat Q=\widehat Q$, every iterate of the monotone
true map started at $\widehat Q$ stays below $\widehat Q$. Pass to its limit. The argument
never invokes monotonicity of the proxy map.

Write $v_\pi$ for the fixed point of the **true** robust Bellman map that evaluates a
stationary policy $\pi$. This map uses the prescribed action $\pi(s)$ rather than minimizing
over actions. Let $v^\star=V_{Q^\star}$.

```{prf:theorem} Optimality for stationary Bellman evaluations
:label: thm-reinforcement-learning-model-mismatch-stationary
:nonumber:

For every stationary policy $\pi$, $v^\star\le v_\pi$ pointwise. Greedy stationary selectors
exist, and every policy greedy for $Q^\star$ attains $v_\pi=v^\star$.
```

```{prf:theorem} Greedy-policy value loss
:label: thm-reinforcement-learning-model-mismatch-policy-loss
:nonumber:

Let $\widetilde Q\ge Q^\star$ and let $\widetilde\pi$ be greedy for $\widetilde Q$. Then
$$
 \|v_{\widetilde\pi}-v^\star\|_\infty
 \le \frac{\|\widetilde Q-Q^\star\|_\infty}{1-\vartheta}.
$$
In particular this applies to $\widetilde Q=\widehat Q$.
```

At $v^\star$, the residual of the policy-evaluation map in state $s$ is
$Q^\star(s,\widetilde\pi(s))-v^\star(s)$. It is nonnegative, and the upper-table inequality
bounds it by $V_{\widetilde Q}(s)-v^\star(s)\le\|\widetilde Q-Q^\star\|_\infty$.
The policy-evaluation map contracts by $\vartheta$.

### A sharper guarantee for the selected policy

An arbitrary upper table need not satisfy the Bellman inequality $Bu\le u$. When it does,
call it a **supersolution**. Write $Q^\pi$ for the true robust cost of taking the indicated
first action and then following $\pi$: its entries are $c_i+\vartheta\sigma_{p_i+U_i}(v_\pi)$.

```{prf:theorem} True evaluations between two tables
:label: thm-reinforcement-learning-model-mismatch-sandwich
:nonumber:

If $Bu\le u$ and $\pi$ is greedy for $u$, then
$$
 v^\star\le v_\pi\le V_u,\qquad Q^\star\le Q^\pi\le u.
$$
```

The true policy evaluation map sends $V_u$ below itself. Monotonicity and convergence of
its iterates give the upper value bound. Applying the true row evaluations then bounds
$Q^\pi$ above by $Bu$ and below by $Q^\star$.

```{prf:theorem} No discount denominator for a supersolution
:label: thm-reinforcement-learning-model-mismatch-supersolution-loss
:nonumber:

For the same $u,\pi$,
$$
 \|v_\pi-v^\star\|_\infty\le\|u-Q^\star\|_\infty,\qquad
 \|Q^\pi-Q^\star\|_\infty\le\vartheta\|v_\pi-v^\star\|_\infty.
$$
```

The first estimate uses nonexpansiveness of the action minimum. In the second, the first
action is prescribed in both tables, so the difference only enters at the next state.

```{prf:corollary} The actual proxy-greedy policy (Definition 3.1)
:label: cor-reinforcement-learning-model-mismatch-actual-policy
:nonumber:

For any discrepancy bound $b\ge0$ with $\vartheta(1+b)<1$, every policy $\hat\pi$ greedy for
$\widehat Q$ satisfies the two pointwise comparisons with $u=\widehat Q$ and
$$
 \|v_{\hat\pi}-v^\star\|_\infty\le\|\widehat Q-Q^\star\|_\infty,\qquad
 \|Q^{\hat\pi}-Q^\star\|_\infty
 \le \frac{\vartheta^2 b}{1-\vartheta(1+b)}\|Q^\star\|_\infty.
$$
```

Indeed $B\widehat Q\le\widehat B\widehat Q=\widehat Q$. This applies to every tie-breaking
choice at the fixed point; it does not assert that a sequence of greedy actions stabilizes.

### Why nominal learning can fail

```{prf:example} A policy gap at zero proxy mismatch (Remark 3.5)
:label: ex-reinforcement-learning-model-mismatch-nominal
:nonumber:

Take $m>0$ and $\vartheta=1/2$. In state zero, both simulator actions stay put. The risky
action is free but nature can send the agent to state one instead. The safe action costs
$m/4$ and has no uncertainty. State one is absorbing with cost $m$ for either action. The
proxy is exact ($\beta=0$). In order (risky, safe, either action at state one), the tables are
$$
 Q^{\rm nom}=(0,m/4,2m),\qquad Q^\star=(m,m/2,2m).
$$
The nominal selector takes the risky action, the robust selector the safe one. In the true
robust evaluation the nominal selector loses $m/2$ at state zero.
```

This family gives arbitrarily large absolute losses by scaling costs, not with a fixed
cost bound and fixed discount.

```{prf:example} A change in the continuation alone
:label: ex-reinforcement-learning-model-mismatch-safe-row
:nonumber:

For the safe action at zero the support of the proxy offsets at $v^\star$ is zero, yet
$|Q^{\rm nom}(0,\mathrm{safe})-Q^\star(0,\mathrm{safe})|=m/4>0$.
```

## Expected costs and minimax on trajectories

The true Bellman evaluations above have a trajectory interpretation. At state $s$ with
public memory $k$, the agent chooses $a=\pi(s,k)$ and nature supplies a kernel $\tau(k)$.
Its row for $(s,a)$ must belong to $p_{s,a}+U_{s,a}$. The next state $j$ is drawn from
this row and the new memory is $b(s,k)$. Nature can prescribe a different row for each
state and action, without seeing the future draw. This is **rectangular uncertainty**.

Both strategies are deterministic. Taking $k$ to be the time and incrementing it gives
exactly the policy sequences in Section 2. Alternatively, keep the list of past states
in reverse order and prepend $s$ at each step. This allows both strategies to use the
whole state history. The proofs work for any countable memory set $K$ and update $b$.

### From draws to an infinite return

Write $H_n$ for the current state and memory, starting at $h$. More generally, the
following results apply to any countable information state, with finite observation law
$p_h$ and deterministic update $D(h,j)$. In the game $D((s,k),j)=(j,b(s,k))$. Use the
[product construction](#thm-reinforcement-learning-model-mismatch-product-law) to supply
one draw for each time and possible information state. At step $n$ only the draw indexed
by $H_n$ is used. Write $Pv(h)=\sum_j p_h(j)v(D(h,j))$.

(lem-reinforcement-learning-model-mismatch-path)=
**[The row selected by the realized history](../reinforcement-learning-core/index.md#lem-reinforcement-learning-core-path).**
For bounded $v$, the conditional expectation of $v(H_{n+1})-Pv(H_n)$ given all draws
strictly before step $n$ is zero almost surely.

Indeed $H_n$ is already known. On each event $H_n=i$ use the conditional law for the
fixed row $i$. There are only countably many such events.

(thm-reinforcement-learning-model-mismatch-discounted)=
**[Integrability and expected discounted cost](../reinforcement-learning-core/index.md#thm-reinforcement-learning-core-discounted).**
If $|g|\le G$, the infinite discounted return is integrable. Its expectation satisfies
$$
 J(h)=\mathbb E_h\!\left[\sum_{n\ge0}\vartheta^n g(H_n)\right]
     =\sum_{n\ge0}\vartheta^n\mathbb E_h[g(H_n)],\qquad
 |J(h)|\le G/(1-\vartheta).
$$

(thm-reinforcement-learning-model-mismatch-performance)=
**[Performance difference for a bounded potential](../reinforcement-learning-core/index.md#thm-reinforcement-learning-core-performance).**
For bounded $g,v$,
$$
 J(h)-v(h)=\lim_{N\to\infty}\sum_{n=0}^{N-1}\vartheta^n
 \mathbb E_h\!\left[g(H_n)+\vartheta Pv(H_n)-v(H_n)\right].
$$

Replacing the expected continuation by the expected next potential makes the sum
telescope. The terminal term has absolute value at most $\vartheta^N\sup_i|v(i)|$.

(cor-reinforcement-learning-model-mismatch-payoff-order)=
**[Comparing the whole return](../reinforcement-learning-core/index.md#cor-reinforcement-learning-core-payoff-order).**
Under the same boundedness hypotheses, $g+\vartheta Pv\le v$ implies $J\le v$.
Reversing the one-step inequality gives $v\le J$.

### Nonstationary continuation and stationary evaluations

In the game write $J_{\pi,\tau}$ for this expectation with $g(s,k)=c(s,\pi(s,k))$.

```{prf:theorem} The continuation uses the updated memory
:label: thm-reinforcement-learning-model-mismatch-recursion
:nonumber:

For every pair of strategies and $a=\pi(s,k)$,
$$
 J_{\pi,\tau}(s,k)=c(s,a)+\vartheta\sum_j
 \tau(k)_{s,a}(j)J_{\pi,\tau}(j,b(s,k)).
$$
```

```{prf:example} Resetting the policy clock changes the answer
:label: ex-reinforcement-learning-model-mismatch-clock
:nonumber:

In one state with discount $1/2$, take the free action once, then always pay one. The
total discounted cost from the start is $1$. From the next step, discounting afresh,
it is $2$. Resetting the policy would incorrectly give $1=0+(1/2)\cdot1$.
```

```{prf:lemma} Simultaneous maximizing rows
:label: lem-reinforcement-learning-model-mismatch-kernel
:nonumber:

For every state vector $v$ there is one admissible kernel $P$ with
$P_{s,a}^{\mathsf T}v=\sigma_{p_{s,a}+U_{s,a}}(v)$ for every $(s,a)$.
```

```{prf:theorem} The true value of a stationary policy
:label: thm-reinforcement-learning-model-mismatch-policy-trajectory
:nonumber:

For a stationary policy $\pi$, $v_\pi(s)=\max_\tau J_{\pi,\tau}(s,k)$. One stationary
kernel attains this maximum for every initial state and memory.
```

```{prf:theorem} A prescribed first action
:label: thm-reinforcement-learning-model-mismatch-q-trajectory
:nonumber:

Start with a memory marker $k_0$ never produced by $b$ (for example, time zero). Take
$a$ at that marker and then follow the stationary policy $\pi$. The maximum expected
cost is $Q^\pi(s,a)$. One stationary kernel works for all initial states and first actions.
```

Choose the maximizing rows at $v_\pi$. The same rows maximize the first-step continuation
and the continuation at every later step. This is why the policy comparisons above
control actual worst-case expected costs.

### Attainment and the two orders of play

```{prf:theorem} Nature's best response
:label: thm-reinforcement-learning-model-mismatch-nature-response
:nonumber:

For any $\pi$, one strategy of nature attains $W_\pi(s,k)=\max_\tau J_{\pi,\tau}(s,k)$
for every $(s,k)$. For $a=\pi(s,k)$ this value satisfies
$$
 W_\pi(s,k)=c(s,a)+\vartheta\sigma_{p_{s,a}+U_{s,a}}(W_\pi(\cdot,b(s,k))).
$$
```

```{prf:theorem} The agent's best response
:label: thm-reinforcement-learning-model-mismatch-agent-response
:nonumber:

For any $\tau$, one agent strategy attains $\min_\pi J_{\pi,\tau}(s,k)$ for every
initial state and memory.
```

The strategy sets need not be finite. For either response, solve a Bellman equation
on bounded functions of $(s,k)$. Comparing at a common action and probability row gives
contraction factor $\vartheta$. Choose maximizers or minimizers at the resulting fixed
point and apply the return comparison in both directions.

```{prf:theorem} Stationary saddle against strategies with memory
:label: thm-reinforcement-learning-model-mismatch-saddle
:nonumber:

For every stationary selector $\pi^\star$ greedy at $Q^\star$, there is a stationary
kernel $P^\star$ such that at every $(s,k)$ and for all $\pi,\tau$,
$$
 J_{\pi^\star,\tau}(s,k)\le v^\star(s)\le J_{\pi,P^\star}(s,k).
$$
```

Take the rows maximizing the continuation at $v^\star$. Against this kernel no action
can improve on the action minimum. Conversely, even nature with memory cannot exceed
the true evaluation of the stationary greedy selector.

```{prf:theorem} Trajectory minimax under rectangular uncertainty
:label: thm-reinforcement-learning-model-mismatch-minimax
:enumerator: 2.2

For each initial state and memory,
$$
 \min_\pi\max_\tau J_{\pi,\tau}(s,k)=v^\star(s)
 =\max_\tau\min_\pi J_{\pi,\tau}(s,k).
$$
```

```{prf:corollary} Bellman recursion at the minimax value
:label: cor-reinforcement-learning-model-mismatch-trajectory-bellman
:nonumber:

Fix any initial memory. At the minimax value vector $v$ the row evaluations
$c(s,a)+\vartheta\sigma_{p_{s,a}+U_{s,a}}(v)$ equal $Q^\star(s,a)$. Their minimum
over actions is $v(s)$.
```

### Why the row assumption matters

Consider a one-action model at discount $1/2$. State zero splits equally between states
one and two. Each allowed matrix sends one of these states to the costly absorbing state
four and the other to the free absorbing state three. The two matrices exchange the
assignments. Only state four costs one per step; all other costs are zero.

```{prf:lemma} The individual row sets
:label: lem-reinforcement-learning-model-mismatch-projected-rows
:nonumber:

The constructed rectangular model has, at every state, exactly the rows obtained by
projecting the two allowed matrices onto that state.
```

```{prf:example} Choosing a whole matrix at each time
:label: ex-reinforcement-learning-model-mismatch-coupled
:nonumber:

For every time-indexed sequence of the two matrices the expected cost from zero is $1/4$.
```

```{prf:example} Maximizing the rows separately
:label: ex-reinforcement-learning-model-mismatch-hull
:nonumber:

The row-wise robust Bellman value from zero is $1/2$, exceeding the cost of every such
matrix sequence by $1/4$.
```

With a matrix fixed for each time, the choice cannot depend on which branch the initial
draw took. Half the probability reaches state four after two steps. Selecting rows
separately sends **both** branches there. This is not a counterexample
to minimax equality: there is only one agent action. It concerns which model the row-wise
Bellman formula evaluates.

## Synchronous sampled Q-learning

Hold the table $Q$ fixed before sampling. The target for next state $j$ is
$Y_i(j)=c_i+\vartheta(\sigma_{\widehat U_i}(V_Q)+V_Q(j))$.

```{prf:lemma} Mean of the sampled coordinate update
:label: lem-reinforcement-learning-model-mismatch-sample-mean
:nonumber:

Under $j\sim p_i$, the mean of $(1-\eta)Q_i+\eta Y_i(j)$ is
$(1-\eta)Q_i+\eta(\widehat BQ)_i$.
```

```{prf:lemma} Centered next-state target
:label: lem-reinforcement-learning-model-mismatch-centered-target
:nonumber:

The centered target is $\vartheta(V_Q(j)-p_i^\top V_Q)$, so its absolute value is at most
$2\vartheta\|Q\|_\infty$ at every possible next state.
```

### Sampling and policy guarantees

On a probability space with filtration $\mathcal F_n$, let $X_{n,i}$ be the next state
drawn for coordinate $i$ at step $n$. The assumption `RowSampling` requires $X_{n,i}$ to
be observed by $\mathcal F_{n+1}$ and, for every $j$,
$$
 \mathbb E[\mathbf 1_{\{X_{n,i}=j\}}\mid\mathcal F_n]=p_i(j)\quad\text{almost surely}.
$$
The coordinates can be dependent. We start from a deterministic table and use deterministic
Robbins–Monro steps $a_n\ge0$, $\sum_n a_n=\infty$, $\sum_n a_n^2<\infty$. The last condition
ensures $a_n\le1$ eventually; no upper bound is imposed on the initial steps.

(thm-reinforcement-learning-model-mismatch-product-law)=
**[Realizing the sampling law](../reinforcement-learning-core/index.md#thm-reinforcement-learning-core-product-law).**
For any given finite observation laws $p_i$, take the product probability measure over
all time-coordinate pairs $(n,i)$ and let $\mathcal F_n$ reveal precisely the draws before
$n$. The coordinate observations are independent and satisfy `RowSampling`.

This is one construction of a valid process. The convergence results below need only
the conditional marginals, not this particular construction.

```{prf:lemma} The synchronous sample recursion
:label: lem-reinforcement-learning-model-mismatch-sampled-step
:nonumber:

The run starts at $Q_0$ and updates every coordinate by
$$
 Q_{n+1}(i)=(1-a_n)Q_n(i)+a_nY_i(X_{n,i}),
$$
where all targets use the **same** pre-sample table $Q_n$.
```

(lem-reinforcement-learning-model-mismatch-greedy-limit)=
**[Eventual inclusion of the greedy sets](../reinforcement-learning-core/index.md#lem-reinforcement-learning-core-greedy-limit).**
If tables converge to $u$, then beyond some index every policy greedy for the current
table is greedy for $u$.

Each strict comparison at the limit eventually holds along the sequence. There are only
finitely many such comparisons, so one index works for all selectors.

```{prf:theorem} Almost-sure convergence and eventual policy performance
:label: thm-reinforcement-learning-model-mismatch-sampled-limit
:enumerator: 3.3

With the sampling and step assumptions above, let $b\ge0$ bound all discrepancies and
$k=\vartheta(1+b)<1$. Put $E=\vartheta b\|Q^\star\|_\infty/(1-k)$. Then
$\|\widehat Q-Q^\star\|_\infty\le E$ and $Q_n\to\widehat Q$ almost surely. On that same
event, after a finite random time **every** greedy policy $\pi$ for $Q_n$ is greedy for
$\widehat Q$ and satisfies
$$
 \|v_\pi-v^\star\|_\infty\le E,\qquad
 \|Q^\pi-Q^\star\|_\infty\le\vartheta E.
$$
```

Take $b=\beta$ for the paper's coefficient on the learned table. If the limiting greedy
policy is unique the selectors eventually stabilize. At a tie, the guarantees do not
require convergence of a sequence of action choices.

```{prf:corollary} Exact sampled learning without mismatch
:label: cor-reinforcement-learning-model-mismatch-sampled-exact
:nonumber:

With discrepancy bound zero, $Q_n\to Q^\star$ almost surely. From some finite random time
onward **every** greedy selector has exactly optimal true stationary value.
```

### Switching among late greedy actions

```{prf:theorem} The supersolution comparison with memory
:label: thm-reinforcement-learning-model-mismatch-switching
:nonumber:

If $Bu\le u$ and $\pi(s,k)$ minimizes $u(s,\cdot)$ at every $(s,k)$, then
$v^\star(s)\le W_\pi(s,k)\le V_u(s)$. The action need not be constant at a given state.
```

```{prf:corollary} Deployment after sampled Q-learning
:label: cor-reinforcement-learning-model-mismatch-deployment
:nonumber:

Under the sampled Q-learning hypotheses above, almost surely there is an $N$ such that
for **every** strategy $\pi$ choosing at each $(s,k)$ an action greedy at $s$ for some
$Q_n$ with $n\ge N$,
$$
 v^\star(s)\le W_\pi(s,k)\le v^\star(s)+E.
$$
The choice of $n$ may depend on the state and memory.
```

Fix the training outcome, then evaluate on fresh trajectories. All these actions minimize
$\widehat Q$ in their respective states, so they share a single supersolution. This is not
an online guarantee for a trajectory reused to train the tables.

### Why the stochastic iteration converges

The proof works for a finite collection of coordinates and a finite observation alphabet.
Let $Y_i(q,j)$ denote any sampled target with row mean $F(q)_i$ and use the same synchronous
recursion. Assume the centered target has linear growth:
$|Y_i(q,j)-F(q)_i|\le L(1+\|q\|_\infty)$. For a reference table $v$ put
$$
 e_n=q_n-v,\qquad B_n=\max\{1+\|v\|_\infty,\|e_0\|_\infty,\ldots,\|e_n\|_\infty\}.
$$
This scale is used in the proof, not in the update.

(lem-reinforcement-learning-model-mismatch-history)=
**[Adaptation and integrability of the run](../reinforcement-learning-core/index.md#lem-reinforcement-learning-core-history).**
For each finite $n$, any real statistic of $(q_n,B_n)$ is $\mathcal F_n$-measurable and
integrable. It factors through the finite set of length-$n$ observation histories.

(lem-reinforcement-learning-model-mismatch-series)=
**[Convergence of a centered series](../reinforcement-learning-core/index.md#lem-reinforcement-learning-core-series).**
Suppose $z_n$ is real, $\mathcal F_{n+1}$-measurable and conditionally centered given
$\mathcal F_n$. If $|z_n|\le c_n$ with $\sum_n c_n^2<\infty$, then $\sum_n z_n$ converges
almost surely.

The cross term with the previous partial sum has expectation zero. The partial sums
therefore have second moments bounded by $\sum_n c_n^2$, hence bounded first moments,
and the martingale convergence theorem applies. Use this coordinatewise with
$$
 z_{n,i}=\frac{a_n}{B_n}\big(Y_i(q_n,X_{n,i})-F(q_n)_i\big),\qquad c_n=2La_n.
$$
Conditional centering follows by summing over the finite possible observations, pulling
the pre-step coefficients out of the conditional expectation. Let $m_n=\sum_{j<n}z_j$.

(thm-reinforcement-learning-model-mismatch-normalized)=
**[Pathwise convergence with normalized noise](../reinforcement-learning-core/index.md#thm-reinforcement-learning-core-normalized).**

In a real normed space, suppose $m_n$ converges, $B_n>0$,
$B_{n+1}=\max(B_n,\|e_{n+1}\|)$ and
$$
 e_{n+1}=(1-a_n)e_n+a_n w_n+B_n(m_{n+1}-m_n),\qquad \|w_n\|\le k\|e_n\|,
$$
where $0\le k<1$. If $0\le a_n\le1$ and $\sum_n a_n=\infty$, then $e_n\to0$.

Write $r_n=B_n/B_{n+1}$ and add the tail $\lim m-m_n$ to $e_n/B_n$. In the resulting
recursion the noise increments cancel. The coefficient on the previous norm is at most
$r_n(1-(1-k)a_n)$, and the remaining terms are bounded by one minus that coefficient
times a quantity tending to zero. Thus $e_n/B_n\to0$. A strict increase of $B_n$ would
make the normalized norm one, so $B_n$ must eventually be constant.

(thm-reinforcement-learning-model-mismatch-oracle)=
**[Almost-sure convergence of a finite sampled contraction](../reinforcement-learning-core/index.md#thm-reinforcement-learning-core-oracle).**
Under the conditional row laws, Robbins–Monro steps and centered growth bound, suppose
$\|F(q)-v\|_\infty\le k\|q-v\|_\infty$ for all $q$, with $0\le k<1$. Then
$q_n\to v$ almost surely from any deterministic initial table.

Only contraction toward $v$ is needed. Apply the pathwise result after the finite prefix
where steps might exceed one. For Q-learning take $F=\widehat B$ and $v=\widehat Q$;
the centered bound above supplies the growth condition.

(thm-reinforcement-learning-model-mismatch-equivalent)=
**[Changing the norm of contraction](../reinforcement-learning-core/index.md#thm-reinforcement-learning-core-equivalent).**
With the same sampling, steps and growth hypotheses, it suffices to have
$\|L(F(q)-v)\|\le k\|L(q-v)\|$ for all $q$, where $L$ is a continuous linear
isomorphism with continuous inverse. The iterates still converge to $v$ almost surely.

Apply $L$ to the error recursion and the convergent noise series. The scale $B_n$
remains in the original coordinates and is nondecreasing. After proving
$Le_n/B_n\to0$, apply $L^{-1}$ before arguing that $B_n$ stabilizes. This lets us use
weighted Euclidean contraction without assuming sup-norm contraction of a projection.

```{prf:example} A signed proxy with nonzero fixed-point bias
:label: ex-reinforcement-learning-model-mismatch-signed-proxy
:nonumber:

Take two absorbing simulator states, one action, costs $(1,0)$, and discount $1/4$.
Both true offset sets are $\{0\}$. At state zero the proxy also allows offset
$(1/2,-1/2)$, yielding the signed row $(3/2,-1/2)$; at the other state it also uses only
$\{0\}$. The discrepancy is bounded by $1$, so the proxy contracts. The true and proxy
Q-tables are $(4/3,0)$ and $(8/5,0)$, with sup-norm error $4/15$.
```

## Fixed exploration in robust SARSA

In equation (40), the confidence term still uses the greedy values $V_Q$, but the sampled
next action is uniform with probability $\delta\in[0,1]$ and greedy otherwise. Put
$G_Q(j)=|\mathcal A|^{-1}\sum_a(Q(j,a)-V_Q(j))\ge0$.

```{prf:lemma} The exploratory target in mean
:label: lem-reinforcement-learning-model-mismatch-sarsa-mean
:nonumber:

For any greedy selector and nominal next-state law $p_i$, averaging the SARSA target over
both draws gives
$$
 (F_\delta Q)_i=(\widehat BQ)_i+\vartheta\delta\,p_i^\top G_Q.
$$
```

```{prf:example} A shifted fixed point with no mismatch
:label: ex-reinforcement-learning-model-mismatch-sarsa-shift
:nonumber:

With one self-loop state, costs $0,1$, no uncertainty and $0<\vartheta<1$, the optimal table
is $(0,1)$. For $\delta>0$ this is not fixed by $F_\delta$. Instead $(s,s+1)$ is fixed, where
$s=\vartheta\delta/(2(1-\vartheta))>0$.
```

```{prf:example} Failure on every paired sample path
:label: ex-reinforcement-learning-model-mismatch-paired
:nonumber:

In this model update both coordinates synchronously from $(0,1)$, with first step 1 and
subsequent steps in $[0,1]$. At each time use opposite next actions for the two coordinates.
For **every** sequence of these pairs, the sum of the two Q-factors is at least
$1+\vartheta$ after each step. The tables cannot converge to $(0,1)$.
```

A fresh fair bit choosing the order of the pair makes each coordinate uniform ($\delta=1$);
the two draws need not be independent across coordinates. The pathwise proof uses the sum
$S_n$ of the two Q-factors: $S_{n+1}=(1-a_n)S_n+a_n(1+\vartheta S_n)$. The failure also
applies to steps $a_n=1/(n+1)$ satisfying the paper's two step-size conditions.

### An exploration-dependent replacement

Take a common discrepancy bound $b\ge0$ and write $k_\delta=\vartheta(1+b+2\delta)$.

```{prf:theorem} Mean SARSA contraction
:label: thm-reinforcement-learning-model-mismatch-sarsa-contraction
:nonumber:

If $k_\delta<1$, then $F_\delta$ contracts the sup norm with modulus $k_\delta$.
```

The uniform action average and the minimum are each nonexpansive. Their difference $G_Q$
therefore costs at most twice the table distance. This is a sufficient test, not a necessity.

```{prf:theorem} Bias including exploration
:label: thm-reinforcement-learning-model-mismatch-sarsa-bias
:nonumber:

Under that test, every fixed point $q$ of $F_\delta$ satisfies $Bq\le q$ and
$$
 \|q-Q^\star\|_\infty\le
 \frac{\vartheta(b+2\delta)}{1-k_\delta}\|Q^\star\|_\infty.
$$
```

```{prf:corollary} Greedy extraction from the mean limit
:label: cor-reinforcement-learning-model-mismatch-sarsa-policy
:nonumber:

Under the same test, deterministic iteration of $F_\delta$ converges from any start to its
unique fixed point $q$. Every policy greedy for $q$ has true Q-error at most
$\vartheta^2(b+2\delta)\|Q^\star\|_\infty/(1-k_\delta)$.
```

This policy is greedy at deployment; it is not the randomized exploration policy.

### Sampled SARSA

Use the conditional row law on triples $(j,c,a)$ with probability
$p_i(j)\Pr(c)/|\mathcal A|$, where $\Pr(c=1)=\delta$. Use action $a$ if $c=1$ and the
greedy value otherwise. Different coordinates may still be coupled. Only the sampled
continuation uses this coin, not the offset support.

```{prf:lemma} Centered exploratory target
:label: lem-reinforcement-learning-model-mismatch-sarsa-centered
:nonumber:

The sampled target differs from $F_\delta Q$ in its coordinate by at most
$2\vartheta\|Q\|_\infty$ for every triple.
```

```{prf:theorem} Almost-sure replacement for Corollary 3.6
:label: thm-reinforcement-learning-model-mismatch-sampled-sarsa
:nonumber:

Under this sampling law and Robbins–Monro steps, if $k_\delta<1$ the tables converge
almost surely to the fixed point of $F_\delta$. Its error from $Q^\star$ is at most
$E_\delta=\vartheta(b+2\delta)\|Q^\star\|_\infty/(1-k_\delta)$. Eventually every greedy
selector is greedy at that limit and has true Q-error at most $\vartheta E_\delta$.
```

```{prf:example} The shift is the almost-sure limit, not just a mean calculation
:label: ex-reinforcement-learning-model-mismatch-sampled-shift
:nonumber:

In the one-state example with positive discount and exploration, suppose
$\vartheta(1+2\delta)<1$. From every initial table, with the conditional triple laws
and Robbins–Monro steps, the sampled tables converge almost surely to $(s,s+1)$ and
not to $(0,1)$, where $s=\vartheta\delta/(2(1-\vartheta))$.
```

Thus the discrepancy with the printed exactness claim persists even for independent
coordinate draws. No particular pairing of the samples is required.

### Fixed exploration can change the greedy policy

For each $0<\delta\le1$, consider the following two-state model with **no uncertainty**,
discount $1/4$ and costs in $[0,1]$. At state zero, exit for free to state one or pay
$\delta/16$ to stay. State one is absorbing, with action costs zero and one. The optimal
policy exits and then uses the free action. During training, the possibility of choosing
the costly action at state one makes exiting less attractive.

```{prf:example} A strict reversal at zero mismatch
:label: ex-reinforcement-learning-model-mismatch-exploration-gap
:nonumber:

Here $\beta=0$ and $Q^\star$ is the cost table, with $\|Q^\star\|_\infty=1$. In the order
(exit, stay) at zero and (free, costly) at one, the exploratory map fixes
$$
 \begin{pmatrix}
 \delta/6 & \delta(3+\delta)/(6(6+\delta)) \\
 \delta/6 & 1+\delta/6
 \end{pmatrix}.
$$
Its unique greedy policy stays at zero and uses the free action at one. Its value loss at
zero is $\delta/12$ and its true Q-error is $\delta/48$.
```

The second entry in the first row is strictly smaller than the first. Once exploration
is turned off, staying costs $(\delta/16)/(1-1/4)=\delta/12$. Prescribing the first action
before following the policy discounts that loss one more time.

```{prf:theorem} Almost-sure selection of the wrong action
:label: thm-reinforcement-learning-model-mismatch-sampled-gap
:nonumber:

For the conditional triple laws and Robbins–Monro steps, the sampled SARSA tables converge
almost surely to the displayed table from every start. Eventually every greedy choice is
the indicated suboptimal policy and incurs the stated losses.
```

```{prf:corollary} Independent draws and harmonic steps
:label: cor-reinforcement-learning-model-mismatch-independent-loss
:nonumber:

With the product probability law, $Q_0=0$ and $a_n=1/(n+1)$, almost surely every sufficiently
late greedy selector has $\|Q^\pi-Q^\star\|_\infty=\delta/48>0$.
```

```{prf:theorem} A matching linear upper order
:label: thm-reinforcement-learning-model-mismatch-exploration-upper
:nonumber:

For **any** model with zero discrepancy and discount $1/4$, under the conditional triple
laws and Robbins–Monro steps, almost surely every sufficiently late greedy policy satisfies
$$
 \|Q^\pi-Q^\star\|_\infty\le (\delta/2)\|Q^\star\|_\infty.
$$
```

Thus the dependence on fixed exploration is linear in the worst case, up to constants.
The example varies the stay cost with $\delta$; it does not assert a positive loss for
all small exploration rates on a single fixed instance.

## Learning one state-action pair at a time

The synchronous theorem uses one observation **per row** at each step. What if only
one row is visited? The answer depends both on how its sample is drawn and on which
clock sets its step size.

Let $I_n$ be the row selected at step $n$ and $X_n$ its observation. `VisitSampling`
requires $I_n$ to be known at $\mathcal F_n$, $X_n$ to be observed by $\mathcal F_{n+1}$,
and
$$
 \Pr(X_n=j\mid\mathcal F_n)=p_{I_n}(j)\quad\text{almost surely}.
$$
The row can be chosen using the full past. There is no need to observe other rows.

(lem-reinforcement-learning-model-mismatch-selected)=
**[Selecting a row before seeing its draw](../reinforcement-learning-core/index.md#lem-reinforcement-learning-core-selected).**
Given `RowSampling` and such a choice $I_n$, the selected observation $X_{n,I_n}$
satisfies `VisitSampling`. No independence between rows is necessary.

### Why the clock matters

Let $N_n(i)$ count visits to row $i$ strictly before step $n$. Give each row its own
deterministic Robbins–Monro sequence $a_{i,m}$ and write
$d_{n,i}=\mathbf 1_{\{I_n=i\}}a_{i,N_n(i)}$.

(lem-reinforcement-learning-model-mismatch-visit-sum)=
**[Local step sums](../reinforcement-learning-core/index.md#lem-reinforcement-learning-core-visit-sum).**
For every path, every $n,i$ and every $f$ with $f(0)=0$,
$$
 \sum_{t<n}f(d_{t,i})=\sum_{m<N_n(i)} f(a_{i,m}).
$$

Take $f(x)=x$ and $f(x)=x^2$. If every row is visited infinitely often, each receives
infinite total step length but finite total squared step length. Merely having both
sum conditions on a **global** step sequence does not give the first conclusion.

```{prf:example} Infinite visits do not rescue a global harmonic clock
:label: ex-reinforcement-learning-model-mismatch-global-clock
:nonumber:

In the one-state self-loop with costs $(0,1)$, discount $1/2$ and no uncertainty,
start Q-learning at zero. Visit the costly action at times $4,8,16,\ldots$ and the free
action otherwise. Use $1/(n+1)$ at global step $n$. Both actions are visited infinitely
often, but the costly entry stays at most $1/2$. The tables cannot tend to $(0,1)$.
```

The free entry stays zero. At each visit to the costly action its increase is at most
$1/(n+1)$. If $D$ is the next scheduled visit, the proof keeps the costly entry plus
$2/D$ at most $1/2$: doubling $D$ frees enough for the next increase. This is a
limitation of a possible asynchronous extension, not of the synchronous theorem.

### Convergence with local steps

(lem-reinforcement-learning-model-mismatch-square-series)=
**[A bound on the realized sum of squares](../reinforcement-learning-core/index.md#lem-reinforcement-learning-core-square-series).**
For real $\mathcal F_{n+1}$-measurable increments $z_n$ centered given $\mathcal F_n$,
suppose $\sum_{t<n} z_t^2\le C$ for every $n$ on every path, with deterministic $C$.
Then $\sum_n z_n$ converges almost surely.

The second moment of each partial sum equals the expectation of the sum of squares.
This version does not need a square-summable deterministic bound indexed by global time:
the first large step of a rarely selected row might occur arbitrarily late.

(thm-reinforcement-learning-model-mismatch-async-noise)=
**[Pathwise contraction with separate clocks](../reinforcement-learning-core/index.md#thm-reinforcement-learning-core-async-noise).**

For finite tables suppose $0\le d_{n,i}\le1$, $\sum_n d_{n,i}=\infty$ for every $i$,
$m_n$ converges, $B_0>0$, $B_0\ge\|e_0\|_\infty$ and
$B_{n+1}=\max(B_n,\|e_{n+1}\|_\infty)$. If $0\le k<1$,
$\|w_n\|_\infty\le k\|e_n\|_\infty$ and
$$
 e_{n+1,i}=(1-d_{n,i})e_{n,i}+d_{n,i}w_{n,i}+B_n(m_{n+1,i}-m_{n,i}),
$$
then $e_n\to0$.

Set $u_n=e_n/B_n$, $t_n=\lim m-m_n$, $y_n=u_n+t_n$ and $r_n=B_n/B_{n+1}$.
The coefficient of $y_{n,i}$ in the next step is $1-c_{n,i}=r_n(1-d_{n,i})$.
Since $c_{n,i}\ge d_{n,i}$, each new clock still has divergent sum. For every $\epsilon>0$,
eventually
$$
 |y_{n+1,i}|\le (1-c_{n,i})|y_{n,i}|+c_{n,i}(k\|u_n\|_\infty+\epsilon).
$$
An eventual bound $R$ on $\|u_n\|_\infty$ therefore gives an eventual bound arbitrarily
close to $kR$: apply scalar relaxed descent to the positive part of
$|y_{n,i}|-(kR+\epsilon)$, then use finiteness of the rows and $t_n\to0$. Start at
$R=1$ and repeat. Once $\|u_n\|_\infty$ stays below one, the running maximum cannot grow.

(thm-reinforcement-learning-model-mismatch-visit-oracle)=
**[Almost-sure convergence under predictable visits](../reinforcement-learning-core/index.md#thm-reinforcement-learning-core-visit-oracle).**
Use the finite targets, row means $F$ and centered growth bound from the
[synchronous result](#thm-reinforcement-learning-model-mismatch-oracle). At each step
update only $I_n$, relaxing toward its sampled target by its local step. Assume
`VisitSampling`, local Robbins–Monro steps and $N_n(i)\to\infty$ almost surely for each
row. If $\|F(q)-v\|_\infty\le k\|q-v\|_\infty$ for all $q$ and $0\le k<1$, then
$q_n\to v$ almost surely from any deterministic starting table.

The current row, previous visits and previous observations determine the pre-step table,
counts and running scale. For each row the normalized noise is conditionally centered
and its absolute value is at most $2Ld_{n,i}$. Its squared increments thus sum to at most
$4L^2\sum_m a_{i,m}^2$. Apply the series lemma, then the pathwise theorem after the
finite prefix where some local steps might exceed one. Neither a bounded gap between
visits nor a positive limiting frequency is assumed.

```{prf:lemma} The one-row Q-update
:label: lem-reinforcement-learning-model-mismatch-visit-step
:nonumber:

The run starts at $Q_0$ and applies the sampled Q-update to row $i=I_n$ with successor
$X_n$ and step $a_{i,N_n(i)}$. Every other entry is unchanged.
```

```{prf:theorem} Asynchronous extension of Theorem 3.3
:label: thm-reinforcement-learning-model-mismatch-visit-q
:nonumber:

Under the visit and step assumptions above with nominal successor rows and
$k=\vartheta(1+b)<1$, the tables converge almost surely to $\widehat Q$. The table
error is at most $E=\vartheta b\|Q^\star\|_\infty/(1-k)$. Eventually every greedy
selector is greedy at the limit and has true value error at most $E$ and true Q-error
at most $\vartheta E$.
```

```{prf:theorem} Asynchronous SARSA with fixed exploration
:label: thm-reinforcement-learning-model-mismatch-visit-sarsa
:nonumber:

With the conditional triple law at the visited row, local steps, infinite visits and
$k_\delta<1$, the one-row SARSA update converges almost surely to the fixed point of
$F_\delta$. Its error is at most $E_\delta$. Eventually every greedy selector is greedy
at the limit and has true Q-error at most $\vartheta E_\delta$.
```

### When does one trajectory visit all pairs?

Call the nominal model **communicating** if no nonempty proper subset of states is closed
under every action. Thus the union of the positive-probability transition graphs is
strongly connected. A fixed policy need not have this property.

(lem-reinforcement-learning-model-mismatch-recurrent)=
**[Observations at recurrent rows](../reinforcement-learning-core/index.md#lem-reinforcement-learning-core-recurrent).**
Under `VisitSampling`, if $p_i(j)>0$, then almost surely on paths visiting $i$ infinitely
often, the event $I_n=i, X_n=j$ occurs infinitely often.

The conditional probability of this event given the past is
$\mathbf 1_{\{I_n=i\}}p_i(j)$. On the paths in question these probabilities have
divergent sum. Apply Lévy's conditional Borel–Cantelli lemma.

```{prf:theorem} Fixed exploration guarantees visits
:label: thm-reinforcement-learning-model-mismatch-exploration-visits
:nonumber:

Suppose the nominal model is communicating and the conditional triples have
$\delta>0$. Whenever the coin calls for exploration, use the sampled successor and
proposed action as the next pair. Then every pair is visited infinitely often almost
surely. The nonexploring choices are unrestricted by this visitation theorem.
```

Some pair recurs because there are finitely many. At every positive-probability
successor of a recurrent pair, every proposed action recurs by the lemma. The set of
states at which **all** actions recur is thus nonempty and closed under every action.

### Q-learning and SARSA on the same path

Use the [product law](#thm-reinforcement-learning-model-mismatch-product-law) on
triples indexed by time and pair. Start with any pair and table. At step $n$ read only
the triple $(j,c,a)$ for the current pair. The next pair is $(j,a)$ on exploration
and otherwise $(j,a')$ for a minimizer $a'$ in the **pre-update SARSA table** $R_n$.
Train a second table $Q_n$ by Q-learning on the same transitions. It does not choose
the actions. Both use the same local clocks.

```{prf:lemma} The sampled next action is the next action taken
:label: lem-reinforcement-learning-model-mismatch-online-step
:nonumber:

The SARSA recursion starts at the specified pair and table and follows the rule above.
Only $i=I_n$ is updated, with sampled target
$$
 c_i+\vartheta\big(\sigma_{\widehat U_i}(V_{R_n})+R_n(I_{n+1})\big).
$$
This holds even on a self-loop. The support still uses the greedy minimum.
```

```{prf:theorem} Sampling and coverage along the generated path
:label: thm-reinforcement-learning-model-mismatch-online-sampling
:nonumber:

For a communicating model and $0<\delta\le1$, the selected triples have the required
conditional law and their state components have the nominal conditional law. Almost
surely every pair is visited infinitely often.
```

The feedback recursion depends only on strictly earlier draws when choosing $I_n$.
This verifies predictability rather than assuming it of the generated trajectory.

```{prf:theorem} Off-policy Q-learning along this trajectory
:label: thm-reinforcement-learning-model-mismatch-online-q
:nonumber:

Under these conditions and local Robbins–Monro steps, $k<1$ suffices for almost-sure
convergence of $Q_n$ to $\widehat Q$ and the eventual value and Q-error guarantees
$E,\vartheta E$ for all its greedy selectors. No test on $k_\delta$ is needed.
```

```{prf:theorem} On-policy SARSA along this trajectory
:label: thm-reinforcement-learning-model-mismatch-online-sarsa
:nonumber:

Under the same sampling and step conditions, if $k_\delta<1$, then $R_n$ converges
almost surely to the exploratory fixed point. Its error is at most $E_\delta$ and
eventually every greedy selector has true Q-error at most $\vartheta E_\delta$.
```

These are results about the learned tables and their greedy policies, not a bound on
the cost incurred while exploring.

### Strict policy reversal despite complete visitation

Modify the [two-state instance](#ex-reinforcement-learning-model-mismatch-exploration-gap)
by sending **both** actions at state one back to zero. Keep the discount $1/4$, costs
$(0,\delta/16)$ and $(0,1)$, and exact rows. For $0<\delta\le1$ put
$$
 u=\frac{\delta(2+\delta)}{12(8+\delta)},\qquad w=\frac{u+\delta/2}{4}.
$$

```{prf:example} A communicating counterexample
:label: ex-reinforcement-learning-model-mismatch-return-gap
:nonumber:

The model is communicating, $\beta=0$ and $Q^\star$ is the cost table of norm one.
The exploratory fixed point is
$$
 R=\begin{pmatrix} w & \delta/16+u \\ u & 1+u\end{pmatrix}.
$$
Its only greedy policy stays at zero and takes the free action at one. Its value loss at
zero is $\delta/12$ and its true Q-error is $\delta/48$.
```

Indeed $w-(\delta/16+u)=3\delta/(8(8+\delta))>0$. The free action at one now has
positive policy value $\delta/48$ because it leads back to the costly decision.

```{prf:theorem} Opposite greedy choices from the same data
:label: thm-reinforcement-learning-model-mismatch-online-separation
:nonumber:

From **any** initial pair, start both tables at zero and take local steps $1/(m+1)$.
Almost surely $Q_n\to Q^\star$ and $R_n\to R$. Eventually every Q-learning greedy
selector exits at zero and has exactly optimal first-action table, whereas every SARSA
greedy selector stays there and incurs the stated losses.
```

## Temporal differences and trace normalization

```{prf:example} Passing the printed TD test with positive drift
:label: ex-reinforcement-learning-model-mismatch-trace-test
:nonumber:

Take two absorbing simulator states, one action, costs $(1,0)$ and $\vartheta=3/4$. The
first proxy allows offsets $(u,-u)$ with $|u|\le1/2$; the simplex restricts the true upper
endpoint to zero. The other state has only zero offsets. Here $\beta=1$ and the true value
is $(4,0)$. For $\lambda=1/4$ the printed test $\vartheta(1+\rho\beta)<1$ holds both for
$\rho=1/4$ and for the paper's geometric expression $\rho=3/13$. Yet at $(x,0)$, $x\ge0$,
the first proxy residual is $1+x/8$ and the second is zero.
```

```{prf:theorem} Divergence despite the smallness test
:label: thm-reinforcement-learning-model-mismatch-trace-divergence
:nonumber:

Write $H(x)$ for the first proxy target at $(x,0)$. For $x_0=0$, $z_n\ge1/4$ and
nonnegative $\gamma_n$ with divergent sum, the recursion
$x_{n+1}=x_n+\gamma_n z_n(H(x_n)-x_n)$ tends to $+\infty$.
```

Use a one-transition simulation from each state with predictable initial weight $1/4$ and
all later weights zero. The simulator never moves, so sampled and mean residuals coincide.
This gives the first test with $z_n=1/4$; in fact $4x_n\ge\sum_{j<n}\gamma_j$. For the
ordinary forward geometric return every residual in a rollout is identical, so the full
geometric multiplier $16/13$ produces the same divergence.

### A sufficient condition for finite forward mean updates

Normalize by a positive initial weight and absorb it into the step length. Supply finitely
many later-state stochastic kernels $P_t$ and nonnegative normalized weights $w_t$. Set
$Lx=\sum_t w_tP_t x$, $\tau=\sum_t w_t$. For the one-step proxy policy map $T$, define
$H(x)=T x+L(T x-x)$. This describes a forward **mean** update with a frozen value vector;
it is not an assertion that arbitrary random traces have these means.

```{prf:lemma} Normalized forward modulus
:label: lem-reinforcement-learning-model-mismatch-tail
:nonumber:

If $T$ has sup-norm modulus $k$, then $H$ has modulus at most $k+(1+k)\tau$.
```

```{prf:theorem} A common fixed point and trace-independent bias
:label: thm-reinforcement-learning-model-mismatch-forward-limit
:nonumber:

Let $k=\vartheta(1+b)$ for any common discrepancy bound $b\ge0$. If $k+(1+k)\tau<1$,
there is a common fixed point $u$ of $T$ and $H$ satisfying
$$
 \|u-v_\pi\|_\infty\le\frac{\vartheta b}{1-k}\|v_\pi\|_\infty.
$$
Every deterministic iteration $x_{n+1}=(1-a_n)x_n+a_nH(x_n)$ converges to $u$ for
$0\le a_n\le1$ with $\sum_n a_n=\infty$.
```

The one-step fixed point cancels the entire tail. This is why the contraction condition
uses the normalized tail mass but the bias estimate does not.

### Sampled forward traces

For each starting state $i$ take a finite observation whose first successor has the
nominal law for $(i,\pi(i))$. At each later lag $t$ the observation provides a pair
$(S_t,J_t)$ with joint law $P_t(i,s)p_{(s,\pi(s))}(j)$. The observation as a whole has a
fixed conditional row law given the pre-step history. We need no independence across lags.
Let $Y(s,j)$ be the one-step target $c_{(s,\pi(s))}+\vartheta(\sigma_{\widehat U_{(s,\pi(s))}}(x)+x_j)$.

```{prf:lemma} The finite forward target in mean
:label: lem-reinforcement-learning-model-mismatch-batch
:nonumber:

For first successor $J$ and a single frozen table $x$, the mean of
$$
 Y(i,J)+\sum_t w_t\big(Y(S_t,J_t)-x_{S_t}\big)
$$
is $H(x)_i$.
```

```{prf:theorem} Almost-sure finite forward TD convergence
:label: thm-reinforcement-learning-model-mismatch-sampled-forward
:nonumber:

Under these conditional laws, with $k+(1+k)\tau<1$ and Robbins–Monro effective steps,
synchronous relaxation toward the sampled target converges almost surely to the one-step
proxy fixed point $u$. Its bias is at most $\vartheta b\|v_\pi\|_\infty/(1-k)$.
```

```{prf:corollary} Robust TD with no tail
:label: cor-reinforcement-learning-model-mismatch-td-zero
:nonumber:

For $x_{n+1}(i)=(1-a_n)x_n(i)+a_nY(i,X_{n,i})$ with the conditional nominal successor
laws and Robbins–Monro steps, $k<1$ suffices for the same almost-sure convergence and bias.
```

## Stopped episodes: every-visit and restart TD

The forward-batch result allows general lag laws, but can require a short trace even
in a nominal model. We now exploit the fact that consecutive transitions belong to
**one path**. The resulting condition covers every nominal $0\le\lambda\le1$ and
allows the decision to continue to depend on the state just reached.

### Which weights are predictable?

Fix a policy $\pi$. Write $p_s$ for its nominal transition row, $c_s$ for its cost,
$\widehat U_s$ for the proxy offsets and $T$ for the one-step proxy policy map.
A `Rollout` has a finite law of paths $S_0,\ldots,S_H$ and a stopping time $N\le H$.
Whether $t<N$ is known from the prefix through $S_t$. Given that prefix, $S_{t+1}$
has law $p_{S_t}$. The formal model fills in the path past stopping; no update uses
those extra transitions.

An `Episode` supplies nonnegative fresh and carried weights $a_t(i),b_t(i)$ for each
coordinate $i$, determined by the same prefix. Write $z_t=a_t+b_t$, suppressing $i$.
The conditions for a fixed $\lambda\ge0$ are
$$
 b_0=0,\qquad a_t=0\text{ if }S_t\ne i,\qquad
 0\le b_{t+1}\le\vartheta\lambda z_t,\qquad a_t=b_t=0\text{ for }t\ge N.
$$
Thus $z_t$ cannot see the next state, but $b_{t+1}$ **can**. For the entire episode
freeze the pre-episode table $x$ and set
$$
 d_t(x)=c_{S_t}+\vartheta\big(\sigma_{\widehat U_{S_t}}(x)+x_{S_{t+1}}\big)-x_{S_t},\qquad
 g_i(x)=\sum_{t<H}z_t(i)d_t(x).
$$

```{prf:lemma} Stopping really truncates the sum
:label: lem-reinforcement-learning-model-mismatch-stopped-sum
:nonumber:

For every path, $g_i(x)=\sum_{t<N}z_t(i)d_t(x)$.
```

```{prf:lemma} Cancellation at a one-step solution
:label: lem-reinforcement-learning-model-mismatch-episode-fixed
:nonumber:

If $Tv=v$, then $\mathbb E g_i(v)=0$ for every coordinate.
```

Test the conditional transition law against $z_t(i)$ before summing over $t$. All
expectations in the next calculation are under **one fixed episode plan**, including
when comparing two tables. The plan itself may change between episodes.

### An overlap test instead of a bound on total trace length

For constants $L,\lambda\ge0$ impose `Overlap` and a strict inequality:
$$
 \|R-\lambda p_s\|_1\le L\quad(s\in S,\ R\in p_s+\widehat U_s),
 \qquad \kappa=\vartheta(L+\lambda)<1.
$$
The row $R$ can be signed. This separates the nominal continuation that can pay for
carried eligibility from the part whose absolute mass we must bound.

```{prf:lemma} Nominal rows
:label: lem-reinforcement-learning-model-mismatch-nominal-overlap
:nonumber:

If the selected proxy offsets are all zero, take $L=1-\lambda$ for $0\le\lambda\le1$.
Then $\kappa=\vartheta$, independently of trace length.
```

```{prf:theorem} Domination by the true rows
:label: thm-reinforcement-learning-model-mismatch-true-overlap
:nonumber:

If each selected true row dominates $\lambda p_s$ coordinatewise and the proxy
mismatch is at most $\beta$, then one can take $L=1-\lambda+\beta$.
```

After subtracting $\lambda p_s$, the true row is nonnegative with mass $1-\lambda$;
for each proxy row, add its discrepancy from a nearby true row. In particular
$\lambda=0$ recovers the usual test $\vartheta(1+\beta)<1$. For positive $\lambda$,
even **zero mismatch** does not imply domination: the true set may already include
rows that assign zero mass to a nominally possible transition.

```{prf:lemma} A fallback without domination
:label: lem-reinforcement-learning-model-mismatch-short-overlap
:nonumber:

With discrepancy at most $\beta$ and $\lambda\ge0$, one can always use
$L=1+\beta+\lambda$. Thus $\vartheta(1+\beta+2\lambda)<1$ suffices for the overlap test.
```

This follows by the triangle inequality. Whenever the one-step test holds strictly,
this fallback allows some positive trace length, independently of the episode horizon.

```{prf:theorem} One-step limit and bias under overlap
:label: thm-reinforcement-learning-model-mismatch-overlap-solution
:nonumber:

Under the overlap test and discrepancy bound $\beta\ge0$, $T$ has a unique fixed point
$v$ and, with $k=\min\{\kappa,\vartheta(1+\beta)\}$,
$$
 \|v-v_\pi\|_\infty\le\frac{\vartheta\beta}{1-k}\|v_\pi\|_\infty.
$$
```

### Paying for the next subtraction

For one coordinate put $A=\sum_{t<H}a_t$, $Z=\sum_{t<H}z_t$ and $D=\mathbb E A$.
Define
$$
 \begin{aligned}
 R_s(x)&=c_s+\vartheta\big((1-\lambda)p_s^\top x+\sigma_{\widehat U_s}(x)\big),\\
 P_t(x)&=z_t R_{S_t}(x)+(\vartheta\lambda z_t-b_{t+1})x_{S_{t+1}}.
 \end{aligned}
$$

```{prf:theorem} Exact mean identity
:label: thm-reinforcement-learning-model-mismatch-episode-cancel
:nonumber:

$D x_i+\mathbb E g_i(x)=\mathbb E\sum_{t<H}P_t(x)$.
```

The fresh subtractions cancel $A x_i$. Shift the carried ones back one transition,
using $b_0=b_H=0$. The remaining difference between the two sides is the mean of
$\vartheta(1-\lambda)\sum_t z_t(x_{S_{t+1}}-p_{S_t}^\top x)$, which vanishes by
predictability. We did **not** condition away the dependence of $b_{t+1}$ on $S_{t+1}$.

```{prf:theorem} A pathwise trace bound
:label: thm-reinforcement-learning-model-mismatch-paired-bound
:nonumber:

Under `Overlap`, on each path
$$
 \left|\sum_{t<H}P_t(x)-\sum_{t<H}P_t(y)\right|
 \le [A-(1-\kappa)Z]\|x-y\|_\infty.
$$
```

Indeed $R_s$ has modulus at most $\vartheta L$ by support translation. The other
coefficient in $P_t$ is nonnegative. The sum of the two bounds is therefore
$\kappa Z-\sum_{t<H}b_{t+1}=A-(1-\kappa)Z$, at most $\kappa A$ when $\kappa<1$.

```{prf:theorem} Contraction without dividing by the visit mass
:label: thm-reinforcement-learning-model-mismatch-episode-contract
:nonumber:

For $\kappa<1$,
$$
 |D(x_i-y_i)+\mathbb E g_i(x)-\mathbb E g_i(y)|\le D\kappa\|x-y\|_\infty.
$$
This holds even if $D=0$.
```

### From the conditional estimate to sampled convergence

```{prf:theorem} Adaptive stopped-episode TD
:label: thm-reinforcement-learning-model-mismatch-episode-limit
:nonumber:

Choose the plan at the start of episode $n$ from the current internal state, which may
store past observations and the table. Use its conditional law on a common finite
alphabet and update all coordinates on the same path by $x_{n+1,i}=x_{n,i}+\gamma_n g_i(x_n)$.
Assume a deterministic start, Robbins–Monro $\gamma$, uniformly bounded total trace mass
and almost surely $\sum_n\gamma_n D_{n,i}=\infty$ for each $i$, where $D_{n,i}$ is the
conditional expected **fresh** mass. Under the overlap test and mismatch bound, the
tables converge almost surely to the unique one-step solution $v$ with the bias bound above.
```

Apply the [adaptive contraction theorem](../reinforcement-learning-core/index.md#thm-reinforcement-learning-core-adaptive)
with $y=v$. The bounded total trace mass gives a uniform linear growth estimate for the
sampled sum. No lower bound on each nonzero $D_{n,i}$ is needed. A constant positive
rescaling of the traces changes neither the overlap test nor divergence of the clocks.

```{prf:lemma} Actual update for a repeated plan
:label: lem-reinforcement-learning-model-mismatch-episode-step
:nonumber:

With the same plan at every episode the defined recursion adds exactly
$\gamma_n\sum_{t<N}z_t(i)d_t(x_n)$ to coordinate $i$.
```

```{prf:theorem} Every-visit and restart eligibility
:label: thm-reinforcement-learning-model-mismatch-geometric-update
:nonumber:

Start with unit weight for a visit at time zero before stopping. At each subsequent
active time use $\vartheta\lambda z_{t-1}$ off visits. On a visit use
$1+\vartheta\lambda z_{t-1}$ for every-visit TD, or $1$ for restart TD. After stopping
use zero. Both are instances of the predictable episode conditions.
```

```{prf:theorem} Sampled convergence of both geometric rules
:label: thm-reinforcement-learning-model-mismatch-geometric-limit
:nonumber:

For a fixed finite rollout law sampled conditionally each episode, suppose every state
has positive probability of a visit **before** stopping. With Robbins–Monro steps and
the overlap and mismatch hypotheses, both rules converge almost surely to $v$ from
any deterministic table, with the same bias bound.
```

Here positive visit probability gives positive expected fresh mass and finiteness of
the plan bounds the total trace. Neither needs to be assumed separately.

```{prf:corollary} All nominal trace parameters
:label: cor-reinforcement-learning-model-mismatch-nominal-episode
:nonumber:

For zero proxy offsets, the same sampling, coverage and step conditions give almost-sure
convergence to $v_\pi$ for both rules, every $0\le\lambda\le1$ and every discount below one.
```

### One simulation from each state

The paper also describes a simulation for coordinate $i$ as starting at $i$. We can
use a different trajectory for each coordinate in a synchronous update. A single
finite random seed can encode the tuple of trajectories, including any dependence
between them. Each path must still have its own prescribed conditional transitions
given its own prefix.

```{prf:theorem} Adaptive batches of paths
:label: thm-reinforcement-learning-model-mismatch-batch-adaptive
:nonumber:

Use the [adaptive episode hypotheses](#thm-reinforcement-learning-model-mismatch-episode-limit)
with one plan per coordinate, all driven by the same seed with the specified conditional
law. For $i$, take the increment and expected fresh mass from plan $i$ alone. The same
almost-sure limit and bias bound hold.
```

```{prf:theorem} Every-visit and restart TD from prescribed starts
:label: thm-reinforcement-learning-model-mismatch-batch-starts
:nonumber:

Take a fixed finite batch law sampled conditionally each round, with path $i$ starting
at $i$ and containing at least one transition. Use either geometric rule, a common
frozen table and Robbins–Monro steps. Under the overlap and mismatch hypotheses,
the synchronous batch recursion converges almost surely to $v$ with the same bias bound.
```

The first visit alone gives $D_i\ge1$. No recurrence assumption is needed here.

### A stopped robust example

Take two states with uniform nominal rows, costs $(1,0)$ and discount $9/10$. Each true
and proxy row is either nominal or $(5/8,3/8)$. Draw three independent uniform states,
starting at the first one; stop after one transition if the second state is zero, else
use both transitions. Put $\lambda=3/4$. The true rows dominate $\lambda p_s$, so
$L=1/4$ and $\kappa=9/10$ despite the large discount.

```{prf:example} Repeated visits and early stopping
:label: ex-reinforcement-learning-model-mismatch-stopped-weights
:nonumber:

On $(0,0,1)$ the second coefficient for state zero vanishes by stopping. On $(1,1,0)$
the second coefficient for state one is $67/40$ for every-visit TD and $1$ for restart.
On $(0,1,0)$ even restart carries $27/40$ for state zero.
```

```{prf:example} Both stopped recursions learn the robust value
:label: ex-reinforcement-learning-model-mismatch-stopped-limit
:nonumber:

With independent episodes and harmonic steps, either rule converges almost surely to
$(53/8,45/8)$ from any deterministic table.
```

## Why exact uncertainty is not enough for geometric traces

The first [divergence example](#thm-reinforcement-learning-model-mismatch-trace-divergence)
uses a signed proxy. Could correcting the geometric sum and requiring a unit initial
weight salvage Theorem 3.9 for **exact** row sets? The following example rules this out.
All rows are probabilities, the robust Bellman map is a contraction and there is no
sampling noise. The instability comes from the trace itself.

### A three-state cycle

One action cycles deterministically through $0,1,2,0$. Each episode ends at the
return to zero. Costs are $(1,0,0)$ and $\vartheta=90/91$. At state $i$ both true
and proxy uncertainty allow every convex combination of the nominal jump to $i+1$
(modulo three) and a jump to state zero. Write $\lambda=273/275$ and
$q=\vartheta\lambda=54/55$.

```{prf:example} The two tests separate
:label: ex-reinforcement-learning-model-mismatch-cycle-data
:nonumber:

Here $\beta=0$ and $v_\pi=(91,90,90)$. Every state is visited before stopping.
The printed test $\vartheta(1+\rho\beta)<1$ holds for **every** real $\rho$,
but there is no $L$ satisfying the overlap test at this $\lambda$.
```

In fact the jump from zero back to zero has disjoint support from the nominal jump,
so $L\ge1+\lambda$. The one-step residual on the realized path is
$$
 \delta_i(x)=\mathbf1_{i=0}+\frac{90}{91}\max(x_0,x_{i+1})-x_i.
$$

```{prf:lemma} The actual geometric increment
:label: lem-reinforcement-learning-model-mismatch-cycle-increment
:nonumber:

For both every-visit and restart TD the increment before multiplication by the step is
$$
 g(x)=\big(\delta_0+q\delta_1+q^2\delta_2,\ \delta_1+q\delta_2,\ \delta_2\big).
$$
```

There is no repeated pre-stop visit on which the rules could differ. Start at the zero
table and use $x_{n+1}=x_n+\gamma_n g(x_n)$ with $\gamma_n=2/(2n+3)$. This is a shifted
harmonic sequence, with all steps in $(0,1]$.

```{prf:theorem} Both sampling conventions give the same run
:label: thm-reinforcement-learning-model-mismatch-cycle-starts
:nonumber:

Instead of sharing the full cycle, start coordinate $i$ at $i$ and stop at the next
arrival at zero, after $3-i$ transitions. For either rule and **every** nonnegative
trace parameter, this synchronous batch gives exactly the same sequence of tables.
```

### A growing quadratic near the solution

Define two scalar coordinates and a quadratic function of them:
$$
 \begin{aligned}
 Y(x)&=5x_0-4x_1-x_2-5,\\
 Z(x)&=5+(625x_0-770x_1+91x_2)/847,\\
 E(x)&=Z(x)^2-hY(x)Z(x)+kY(x)^2,\qquad h=10/121,\quad k=5/77.
 \end{aligned}
$$
Both coordinates vanish at $v_\pi$. Since $k>h^2/4$, completing the square gives
$E>0$ whenever $Y\ne0$. Local expansion alone would not exclude a run landing
exactly on the exceptional line $Y=Z=0$. The choice of clock excludes this on **every**
finite prefix, including steps where the maximizing row changes.

```{prf:lemma} A parity obstruction from zero
:label: lem-reinforcement-learning-model-mismatch-cycle-transverse
:nonumber:

For both geometric methods $Y(x_n)\ne0$ for every $n$.
```

Rationals with odd denominator are closed under sums, differences, products and
maxima. All coefficients in $g$ are of this form. Since $\gamma_n/2=1/(2n+3)$,
induction shows that each $x_{n,i}/2$ also has odd denominator. If $Y(x_n)=0$,
so would $5/2$.

```{prf:theorem} Exact expansion inside the half-unit ball
:label: thm-reinforcement-learning-model-mismatch-cycle-expansion
:nonumber:

Whenever $\|x_n-v_\pi\|_\infty<1/2$,
$$
 E(x_{n+1})=(1+h\gamma_n+k\gamma_n^2)E(x_n).
$$
```

In this ball zero is a worst successor at every state. Substitution gives
$Y^+=Y+\gamma_n Z$ and $Z^+=Z+\gamma_n(hZ-kY)$, which imply the identity.
Only the current table must lie in the ball, not the next one.

```{prf:theorem} Infinitely many errors of at least one half
:label: thm-reinforcement-learning-model-mismatch-cycle-separation
:nonumber:

For either rule $\|x_n-v_\pi\|_\infty\ge1/2$ infinitely often.
```

Otherwise, from some $N$ onward, $E$ would grow by at least $h\gamma_n E(x_N)$ at
each step. The steps have infinite sum, whereas $E$ is bounded on the closed ball.

```{prf:theorem} No limit at zero mismatch
:label: thm-reinforcement-learning-model-mismatch-cycle-failure
:nonumber:

Both geometric TD recursions have **no limit**, despite Robbins–Monro steps, a unit
of fresh eligibility at every coordinate on every episode, $\beta=0$ and satisfaction
of the printed test.
```

Indeed, convergence to any $w$ would require $g(w)=0$. Otherwise continuity leaves
some coordinate moving in one direction by at least a positive multiple of $\gamma_n$
eventually. The triangular formula for $g$ forces all three one-step residuals to
vanish, so $w=v_\pi$, which the separation theorem excludes. This does not claim that
the norm tends to infinity.

```{prf:theorem} Repair on the same cycle
:label: thm-reinforcement-learning-model-mismatch-cycle-recovery
:nonumber:

Keeping the model, initial table, stopping rule and clock unchanged, both methods
converge to $(91,90,90)$ for every $0\le\lambda<1/180$.
```

The [fallback test](#lem-reinforcement-learning-model-mismatch-short-overlap) here
reduces to $(90/91)(1+2\lambda)<1$. This is a sufficient interval, not a sharp
transition between convergence and failure. In contrast, the [nominal result](#cor-reinforcement-learning-model-mismatch-nominal-episode)
covers the whole interval $[0,1]$: zero offsets are stronger than zero mismatch.

## Weighted policy evaluation with linear features

Fix a policy $\pi$. Let $P$ be an exploration kernel with strictly positive stationary
probability vector $\xi$, and put $\xi_{\min}=\min_i\xi_i$. The true and proxy evaluation
maps $T,\widehat T$ use action $\pi(i)$ in each state, with no minimization over actions.
All discrepancies in this section use the weighted norm, not the tabular $\ell_1$ distance.

(lem-reinforcement-learning-model-mismatch-norm)=
**[Weighted coordinates](../reinforcement-learning-core/index.md#lem-reinforcement-learning-core-norm).**
Scaling coordinate $i$ by $\sqrt{\xi_i}$ gives a Euclidean representation of the norm:
$\|x\|_\xi^2=\sum_i\xi_i x_i^2$.

(lem-reinforcement-learning-model-mismatch-pairing)=
**[Signed pairing in the weighted norm](../reinforcement-learning-core/index.md#lem-reinforcement-learning-core-pairing).**
$|u^\top v|\le (\|u\|_\xi/\xi_{\min})\|v\|_\xi$ for any two real vectors.

Bound $\xi_{\min}|u^\top v|$ by $\sum_j\xi_j|u_j||v_j|$ and apply Cauchy–Schwarz.

```{prf:lemma} Weighted row witnesses
:label: lem-reinforcement-learning-model-mismatch-weighted-discrepancy
:nonumber:

For nonempty compact sets $U,\widehat U$, the discrepancy
$$
 D_\xi(U,\widehat U)=\max_{y\in\widehat U}\min_{x\in U}\frac{\|y-x\|_\xi}{\xi_{\min}}
$$
is at most $b$ if and only if every $y\in\widehat U$ admits $x\in U$ with
$\|y-x\|_\xi/\xi_{\min}\le b$.
```

```{prf:lemma} Weighted support gap
:label: lem-reinforcement-learning-model-mismatch-weighted-gap
:enumerator: 4.2

If $U\subseteq\widehat U$ and $D_\xi(U,\widehat U)\le b$, then
$0\le\sigma_{\widehat U}(v)-\sigma_U(v)\le b\|v\|_\xi$.
```

For each state $i$, denote the discrepancy of the selected action by $d_i$ and take any
row bounds $b_i\ge d_i$. Write $B=\max_i d_i$ for the paper's worst row. Assumption 4.1
is needed only for these actions: for some $\alpha\ge0$, every true probability row $p$
for $(i,\pi(i))$ satisfies $\vartheta p_j\le\alpha P_{ij}$ for every $j$.

```{prf:lemma} Averaging under the exploration kernel
:label: lem-reinforcement-learning-model-mismatch-stationarity
:nonumber:

$\|P|x|\|_\xi\le\|x\|_\xi$, where $|x|$ denotes coordinatewise absolute values.
```

```{prf:lemma} Root-mean-square versus maximum discrepancy
:label: lem-reinforcement-learning-model-mismatch-rms
:nonumber:

The exact row vector satisfies $\|d\|_\xi\le B$.
```

```{prf:theorem} Weighted Bellman estimate (Theorem 4.3, strengthened)
:label: thm-reinforcement-learning-model-mismatch-weighted
:nonumber:

Under the selected-row domination and discrepancy bounds, for any $v,w$,
$$
 \|\widehat T v-\widehat T w\|_\xi\le k\|v-w\|_\xi,
 \qquad k=\alpha+\vartheta\|b\|_\xi.
$$
```

For a maximizing proxy row, split off a nearby true row. With $x=v-w$, the true part is
bounded by $\alpha(P|x|)_i$ and the remaining part by $\vartheta b_i\|x\|_\xi$. Swap $v,w$
to bound the reverse difference. The triangle inequality in weighted coordinates gives the
sum of the two moduli. No sign condition on the proxy row is needed.

```{prf:lemma} Weighted model error
:label: lem-reinforcement-learning-model-mismatch-weighted-error
:nonumber:

The row bounds alone give $\|\widehat T v-Tv\|_\xi\le\vartheta\|b\|_\xi\|v\|_\xi$.
```

```{prf:lemma} The paper's smallness test
:label: lem-reinforcement-learning-model-mismatch-paper-modulus
:nonumber:

If $\alpha^2+\vartheta^2 B^2<1/2$, then
$\alpha+\vartheta B\le\sqrt{2(\alpha^2+\vartheta^2B^2)}<1$.
```

### An incoming-mass condition and a sharp coefficient

A weaker test looks only at how much probability can arrive at each state. For $c\ge0$
require that **every** kernel $R$ formed from true rows for the evaluated policy satisfy
$$
 \vartheta^2\sum_i\xi_i R_{ij}\le c^2\xi_j\qquad\text{for all }j.
$$
Call this the column condition. The reference transition probabilities do not enter it.

```{prf:theorem} Contraction estimate from the column condition
:label: thm-reinforcement-learning-model-mismatch-columns
:nonumber:

Under the column condition and row discrepancy bounds $b_i$,
$$
 \|\widehat T v-\widehat T w\|_\xi
 \le (c+\vartheta\|b\|_\xi)\|v-w\|_\xi.
$$
```

For each state, maximize on the side with the larger support value and choose a nearby
true row $R_i$. This bounds the absolute difference by
$\vartheta |R_i^\top(v-w)|+\vartheta b_i\|v-w\|_\xi$. For the first term, Jensen gives
$$
 \sum_i\xi_i\vartheta^2|R_i^\top x|^2
 \le \sum_j x_j^2\vartheta^2\sum_i\xi_i R_{ij}\le c^2\|x\|_\xi^2.
$$
The triangle inequality accounts for the second term.

```{prf:lemma} Domination implies the column condition
:label: lem-reinforcement-learning-model-mismatch-domination
:nonumber:

If $\vartheta R_{ij}\le\alpha P_{ij}$ for the selected actions, with $\alpha\ge0$,
then the column condition holds with $c=\sqrt{\vartheta\alpha}$.
```

Multiply the inequality by $\vartheta\xi_i$ and sum over $i$. Stationarity gives
$\sum_i\xi_i P_{ij}=\xi_j$. Summing instead over $j$ gives $\vartheta\le\alpha$.

```{prf:corollary} Geometric-mean improvement to Theorem 4.3
:label: cor-reinforcement-learning-model-mismatch-geometric
:nonumber:

Under selected-action domination and the same discrepancy bounds, the coefficient is
$\sqrt{\vartheta\alpha}+\vartheta\|b\|_\xi$, with $\sqrt{\vartheta\alpha}\le\alpha$.
```

```{prf:example} Sharpness at zero mismatch
:label: ex-reinforcement-learning-model-mismatch-sharp
:nonumber:

For every $0<\vartheta<\alpha<1$, a two-state exact model satisfies domination for both
actions and attains
$\|\widehat T x-\widehat T 0\|_\xi=\sqrt{\vartheta\alpha}\|x\|_\xi$ for some nonzero $x$.
```

The evaluated action sends both states to state zero. Both rows of the exploration action
are $\xi=(\vartheta/\alpha,1-\vartheta/\alpha)$. For $x=(1,0)$ the output difference
is constant $\vartheta$, whereas the input norm is $\sqrt{\vartheta/\alpha}$. This is
sharpness of the uniform **Bellman coefficient**, not of every projected error bound.

### Projection, convergence and error

Let $K$ be any linear subspace of representable values, for example the range of a feature
matrix. Write $\Pi$ for the weighted orthogonal projection onto $K$. In the scaled coordinates
this is ordinary orthogonal projection onto the scaled subspace. No choice of a full-rank
feature matrix or inverse Gram matrix is required.

(lem-reinforcement-learning-model-mismatch-nonexpansive)=
**[Nonexpansive projection](../reinforcement-learning-core/index.md#lem-reinforcement-learning-core-nonexpansive).**
$\|\Pi v-\Pi w\|_\xi\le\|v-w\|_\xi$.

```{prf:example} A missing exploration edge
:label: ex-reinforcement-learning-model-mismatch-missing-edge
:nonumber:

Take $\vartheta=1/2$, exact absorbing rows for the evaluated action, and exploration rows
$(0,1)$ and $(1/2,1/2)$ with $\xi=(1/3,2/3)$. No finite $\alpha$ satisfies the row
domination inequality. Yet the column condition holds with $c=1/2$ and
$\Pi\widehat T$ is $1/2$-Lipschitz for **every** feature space $K$.
```

Indeed, the evaluated action stays at zero with probability one but $P_{00}=0$.

```{prf:theorem} Deterministic projected iteration
:label: thm-reinforcement-learning-model-mismatch-projected-iteration
:nonumber:

Under the weighted Bellman hypotheses with $k<1$, $\Pi\widehat T$ has a unique fixed point
$u\in K$. The iteration $x_{n+1}=\Pi\widehat T x_n$ converges to $u$ from every initial value.
```

(lem-reinforcement-learning-model-mismatch-split)=
**[Orthogonal decomposition](../reinforcement-learning-core/index.md#lem-reinforcement-learning-core-split).**
For arbitrary $v,t$, including $v\notin K$,
$$
 \|v-\Pi t\|_\xi^2=\|\Pi(t-v)\|_\xi^2+\|v-\Pi v\|_\xi^2.
$$

```{prf:theorem} Separating approximation and model error
:label: thm-reinforcement-learning-model-mismatch-projected-error
:nonumber:

With the same hypotheses, put $v=v_\pi$, $e=\|u-v\|_\xi$,
$r=\|v-\Pi v\|_\xi$ and $\Delta=\vartheta\|b\|_\xi\|v\|_\xi$. Then
$$
 e^2\le (ke+\Delta)^2+r^2,\qquad e\le\frac{\Delta+r}{1-k}.
$$
```

Use $t=\widehat T u$, so $\Pi t=u$. Compare $t$ to $Tv=v$ via $\widehat T v$ and apply
the weighted Bellman and model error estimates. Orthogonality gives the squared bound;
the triangle inequality gives the second bound directly.

```{prf:theorem} Projected error under the column condition
:label: thm-reinforcement-learning-model-mismatch-column-error
:nonumber:

For any projected fixed point the same two estimates hold under the column condition and
row bounds alone, with $k=c+\vartheta\|b\|_\xi<1$. In particular, under domination one
may take $c=\sqrt{\vartheta\alpha}$.
```

```{prf:corollary} Separating the two amplification factors
:label: cor-reinforcement-learning-model-mismatch-mixed
:nonumber:

For $0\le k<1$ and $\Delta,r\ge0$, the squared estimate $e^2\le(ke+\Delta)^2+r^2$ gives
$$
 e\le\frac{k\Delta+\sqrt{\Delta^2+(1-k^2)r^2}}{1-k^2}
 \le\frac{\Delta}{1-k}+\frac{r}{\sqrt{1-k^2}}.
$$
```

Complete the square in $(1-k^2)e-k\Delta$. The approximation term keeps its square-root
denominator even when the proxy introduces model error.

```{prf:corollary} Worst-row specialization
:label: cor-reinforcement-learning-model-mismatch-paper-error
:enumerator: 4.4

Under the paper's smallness test and selected-row domination,
$$
 e\le\frac{\vartheta B\|v\|_\xi+r}{1-\sqrt{2(\alpha^2+\vartheta^2 B^2)}}.
$$
```

```{prf:example} A negative bound in the printed Corollary 4.4
:label: ex-reinforcement-learning-model-mismatch-negative-bound
:nonumber:

Use the [signed two-state example](#ex-reinforcement-learning-model-mismatch-signed-proxy)
with $P$ the identity, $\xi=(1/8,7/8)$ and $K$ the full space. Domination holds with
$\alpha=\vartheta=1/4$. The proxy and projected fixed points both equal $(8/5,0)$ and
the true value is $(4/3,0)$. Yet $B\ge4$, so the denominator above is negative and the
printed upper bound is strictly below the actual error.
```

Indeed, the proxy offset $(1/2,-1/2)$ has weighted norm $1/2$, and the only true offset
is zero. Dividing by $\xi_{\min}=1/8$ gives the lower bound on $B$.

```{prf:corollary} Exact uncertainty with linear approximation
:label: cor-reinforcement-learning-model-mismatch-exact-error
:nonumber:

If all selected discrepancies vanish, domination with $0\le\alpha<1$ suffices, and
$e\le r/\sqrt{1-\alpha^2}$.
```

### Projected TD from one transition per step

For this extension, draw a single pair $(I_n,J_n)$ with conditional law
$\xi_i p_{i,\pi(i)}(j)$ given the past. Observe it by $\mathcal F_{n+1}$ and use the same
Robbins–Monro steps as before. The first state has the reference weights, but its
successor comes from the **nominal row of the evaluated action**, not necessarily the
exploration kernel. Write $e_i$ for the coordinate vector and set $g_i=\Pi(e_i/\xi_i)$.

(lem-reinforcement-learning-model-mismatch-impulse)=
**[Representing state evaluation](../reinforcement-learning-core/index.md#lem-reinforcement-learning-core-impulse).**
$g_i\in K$ and $\langle g_i,x\rangle_\xi=x_i$ for every $x\in K$.

For a transition $z=(i,j)$ write
$$
 D(x,z)=c_{i,\pi(i)}+\vartheta\big(\sigma_{\widehat U_{i,\pi(i)}}(x)+x_j\big)-x_i,
 \qquad Y(x,z)=\Pi\big(x+D(x,z)e_i/\xi_i\big).
$$
The update is $x_{n+1}=(1-a_n)x_n+a_nY(x_n,(I_n,J_n))$. This definition also works
outside $K$.

```{prf:lemma} One-transition update in the feature space
:label: lem-reinforcement-learning-model-mismatch-td-step
:nonumber:

From $x_0\in K$ every iterate belongs to $K$ and satisfies
$$
 x_{n+1}=x_n+a_nD(x_n,(I_n,J_n))g_{I_n}.
$$
```

The update needs one scalar TD error and the vector associated with the sampled state.
It uses the exact weighted projection to define those vectors. It is not a procedure for
estimating a Gram matrix or computing the projection from data.

```{prf:lemma} Mean projected target
:label: lem-reinforcement-learning-model-mismatch-td-mean
:nonumber:

For every $x$, $\sum_{i,j}\xi_i p_{i,\pi(i)}(j)Y(x,(i,j))=\Pi\widehat T x$.
```

The mean TD error given $i$ is $(\widehat T x)_i-x_i$. The factor $1/\xi_i$ cancels
its sampling weight. Now use linearity of the projection.

```{prf:theorem} Almost-sure convergence of projected TD
:label: thm-reinforcement-learning-model-mismatch-td-limit
:nonumber:

If $\Pi\widehat T$ contracts in the weighted norm with modulus $0\le k<1$, it has a
unique fixed point $u\in K$. Under the conditional pair law and step assumptions above,
$x_n\to u$ almost surely from any deterministic initial vector.
```

The pair is shared by all coordinates. Compact offsets bound each support by a constant
times $\|x\|_\infty$. The projection is a bounded linear map in finite dimension, so
both the sampled target and its centered version grow at most linearly. Apply the
[change-of-norm theorem](#thm-reinforcement-learning-model-mismatch-equivalent) with
$Lx=(\sqrt{\xi_i}x_i)_i$.

```{prf:theorem} Error at the sampled limit
:label: thm-reinforcement-learning-model-mismatch-sampled-projection
:nonumber:

Under the same sampling and step assumptions, the column condition and row bounds with
$k=c+\vartheta\|b\|_\xi<1$ suffice. Almost surely the iterates converge to a projected
fixed point $u\in K$ with $e=\|u-v_\pi\|_\xi$ satisfying
$$
 e^2\le(ke+\Delta)^2+r^2,\qquad e\le(\Delta+r)/(1-k).
$$
```

### Why stationary marginals alone are insufficient

```{prf:example} Correct transition law at every fixed time
:label: ex-reinforcement-learning-model-mismatch-pair-law
:nonumber:

Now make **both** actions absorbing in both states, keep $\xi=(1/3,2/3)$ and
$\vartheta=1/2$, and use zero offsets. Draw $S_0\sim\xi$ once and take
$(I_n,J_n)=(S_0,S_0)$ forever. Every policy satisfies domination with $\alpha=1/2$.
At each fixed time the unconditional pair law is exactly $\xi_i p_{i,\pi(i)}(j)$.
```

```{prf:example} Failure on every trajectory
:label: ex-reinforcement-learning-model-mismatch-stationary-failure
:nonumber:

With costs $(1,2)$, the full feature space and zero initialization, the one-transition
iteration does **not** converge to $v_\pi=(2,4)$ on either trajectory, for any step
sequence.
```

The unvisited coordinate remains zero. After the first observation the next pair is known,
so the conditional law above fails. The example does not address sampling from an ergodic
chain with additional visitation or mixing hypotheses.

## Ordinary linear TD(0) with redundant features

Let $H$ be a finite-dimensional real inner product space, $\phi_i\in H$ and
$(\Phi\theta)_i=\langle\phi_i,\theta\rangle$. Put $K=\operatorname{range}\Phi$,
$U=(\ker\Phi)^\perp$ and $F=\Pi\widehat T$. Use the same one-transition conditional law,
TD error $D$ and Robbins–Monro steps as above. The next update uses the **feature itself**,
not the weighted evaluation vector $g_i$.

```{prf:lemma} Ordinary parameter update
:label: lem-reinforcement-learning-model-mismatch-linear-step
:nonumber:

Starting from $\theta_0$, the iterates satisfy $\theta_n-\theta_0\in U$ and
$$
 \theta_{n+1}=\theta_n+a_nD(\Phi\theta_n,(I_n,J_n))\phi_{I_n}.
$$
```

Each $\phi_i$ is orthogonal to the kernel of $\Phi$. Thus only the component of the
parameter in $U$ can change. Neither a projection nor a Gram inverse occurs in the update.

```{prf:lemma} Mean parameter increment
:label: lem-reinforcement-learning-model-mismatch-linear-mean
:nonumber:

The mean of $D(\Phi\theta,(i,j))\phi_i$ under the pair law is
$$
 f(\theta)=\Phi^\top\Xi\big(F(\Phi\theta)-\Phi\theta\big),
 \qquad \Xi=\operatorname{diag}(\xi).
$$
```

Here $\Phi^\top\Xi$ is the adjoint of the feature map for the weighted inner product.
It takes $g_i$ to $\phi_i$, so applying it to the projected value increment gives the
ordinary parameter increment, sample by sample.

### Which parameter does TD select?

We now need only **restricted contraction**: $\|Fx-Fy\|_\xi\le k\|x-y\|_\xi$ for
$x,y\in K$ with $0\le k<1$. No condition is imposed on the behavior of $F$ outside $K$.

```{prf:lemma} Restricted fixed point
:label: lem-reinforcement-learning-model-mismatch-restricted-fixed
:nonumber:

Under restricted contraction, $F$ has a unique fixed point $u\in K$.
```

Indeed, $F\circ\Pi$ contracts on the whole space and has the same fixed points as $F$.

```{prf:theorem} Almost-sure parameter and value convergence
:label: thm-reinforcement-learning-model-mismatch-linear-limit
:nonumber:

Under restricted contraction, the conditional pair law and the step assumptions above,
from every deterministic $\theta_0$ there is a parameter $\theta_*$ representing $u$ such
that almost surely $\theta_n\to\theta_*$ and $\Phi\theta_n\to u$. Every $w$ with
$\Phi w=u$ satisfies
$$
 \|\theta_0-w\|^2=\|\theta_0-\theta_*\|^2+\|\theta_*-w\|^2.
$$
```

Thus the limit is the unique representative closest to the initialization. Starting at
zero selects the minimum-norm representative. To see the geometry, write any solution as
$w$ and add to it the orthogonal projection of $\theta_0-w$ onto $\ker\Phi$. This gives
$\theta_*$, the only representative in $\theta_0+U$. The following estimates show why
the stochastic iteration reaches it.

```{prf:lemma} Negative mean drift on the observable directions
:label: lem-reinforcement-learning-model-mismatch-linear-drift
:nonumber:

Under restricted contraction, for any representative $v$ of $u$ there are $m>0$ and
$L\in\mathbb R$ such that, whenever $\theta-v\in U$,
$$
 \langle\theta-v,f(\theta)\rangle\le -m\|\theta-v\|^2,
 \qquad \|f(\theta)\|\le L\|\theta-v\|.
$$
```

The first inner product is at most $-(1-k)\|\Phi(\theta-v)\|_\xi^2$ by the mean
identity and Cauchy–Schwarz. On $U$ the scaled feature map is injective, so its inverse
on its image is bounded. This is where the proof avoids assuming full column rank.

(lem-reinforcement-learning-model-mismatch-drift-step)=
**[A contractive auxiliary step](../reinforcement-learning-core/index.md#lem-reinforcement-learning-core-drift-step).**
For $m>0$ and real $L$ one can choose $\eta>0$ and $0\le q<1$ so that
$\langle h,y\rangle\le-m\|h\|^2$ and $\|y\|\le L\|h\|$ imply
$\|h+\eta y\|\le q\|h\|$.

Expand the squared norm and take $\eta=m/(1+m^2+L^2)$ and $q=\sqrt{1-\eta m}$.
The auxiliary step is used only in the proof.

(thm-reinforcement-learning-model-mismatch-affine)=
**[Sampled drift on an invariant affine space](../reinforcement-learning-core/index.md#thm-reinforcement-learning-core-affine).**
In finite-dimensional $H$, let $x_0\in v+U$ be deterministic, $U$ a linear subspace,
and $x_{n+1}=x_n+a_nY(x_n,Z_n)$. Let the observations have a fixed conditional law on
a finite set given the past, revealed by the next step. Suppose $Y(x,z)\in U$ and its
mean $f(x)$ satisfies the two drift inequalities above on $v+U$. If
$\|Y(x,z)-f(x)\|\le C(1+\|x-v\|)$ for all $x,z$, then with Robbins–Monro steps
$x_n\to v$ almost surely.

For the proof, project the displacement onto $U$ before forming the auxiliary target.
This extends the contraction toward zero to the whole space without changing the actual
recursion on $v+U$. In finite coordinates apply the
[change-of-norm theorem](#thm-reinforcement-learning-model-mismatch-equivalent) with
steps $a_n/\eta$. For linear TD the centered growth bound follows from the value-space
bound by applying the bounded linear maps $\Phi$ and $\Phi^\top\Xi$.

### What restricted contraction does not control

```{prf:corollary} Ordinary TD under the column condition
:label: cor-reinforcement-learning-model-mismatch-linear-error
:nonumber:

With the conditional sampling and steps above, the column condition and row bounds with
$k=c+\vartheta\|b\|_\xi<1$ yield an almost-sure parameter limit $\theta_*$ representing
$u$. For the same $\Delta$ and $r$ as in the projected estimate,
$$
 \|\Phi\theta_*-v_\pi\|_\xi\le
 \frac{k\Delta+\sqrt{\Delta^2+(1-k^2)r^2}}{1-k^2}.
$$
```

The column condition controls comparisons with $v_\pi$ even outside $K$. With only a
restricted contraction, a different estimate is available.

```{prf:theorem} Residual bound under restricted contraction
:label: thm-reinforcement-learning-model-mismatch-residual
:nonumber:

For any comparator $v$, set $z=\Pi v$ and $s=\|Fz-z\|_\xi$. Then
$$
 \|u-v\|_\xi^2\le\|v-z\|_\xi^2+\left(\frac{s}{1-k}\right)^2.
$$
```

Compare $u=Fu$ to $Fz$, both in $K$, to get $\|u-z\|_\xi\le s/(1-k)$. The other
component $v-z$ is orthogonal to $K$.

### A two-state family attaining the residual bound

For $0<p<1$ take $\xi=(p,1-p)$, discount $1/2$, costs $(1,2)$ for either action and no
uncertainty. The exploration action draws the next state from $\xi$ at both states.
The other action sends both states to zero. Use the same feature $(1,1)$ at each state,
so the representable values are constants and the two coefficients are redundant.
First evaluate the policy that always sends the process to zero.

```{prf:example} Contraction only on the feature range
:label: ex-reinforcement-learning-model-mismatch-restricted
:nonumber:

On $K$, $F$ is $1/2$-Lipschitz. If $p<1/4$, there is an $x$ with
$\|Fx-F0\|_\xi>\|x\|_\xi$.
```

Both coordinates of $Fx$ equal $2-p+x_0/2$. Taking $x=(1,0)$ gives an input norm
$\sqrt p$ but an output difference of norm $1/2$.

```{prf:example} One value and multiple parameters
:label: ex-reinforcement-learning-model-mismatch-redundant
:nonumber:

The true value is $(2,3)$. A prediction is a projected fixed point exactly when it is
constant $4-2p$. Besides the equal split $(2-p,2-p)$ there is another representative.
```

```{prf:theorem} Independent samples select the equal split
:label: thm-reinforcement-learning-model-mismatch-equal-split
:nonumber:

For **any** stationary deterministic policy in this family, draw independent pairs
with the specified law, initialize at zero and use $a_n=1/(n+1)$. Almost surely
$\theta_n\to(2-p,2-p)$ and both predicted values tend to $4-2p$.
```

Both actions act identically on constant continuation values. This explains why the
predicted limit is independent of the policy even though the true value is not.

```{prf:example} Exact approximation factor
:label: ex-reinforcement-learning-model-mismatch-ratio
:nonumber:

For the policy sending both states to zero let $e=\|u-v_\pi\|_\xi$ and
$r=\|v_\pi-\Pi v_\pi\|_\xi$. Then $e^2=1-p$, $r^2=p(1-p)>0$ and $e/r=1/\sqrt p$.
```

```{prf:corollary} No uniform approximation factor
:label: cor-reinforcement-learning-model-mismatch-amplification
:nonumber:

For every $B\ge0$ some member with $p<1/4$ satisfies $e>Br$, despite the same
restricted contraction factor $1/2$ and zero mismatch.
```

```{prf:example} Equality in the residual bound
:label: ex-reinforcement-learning-model-mismatch-residual-equality
:nonumber:

For this policy $s=(1-p)/2$ and $e^2=r^2+(s/(1-1/2))^2$.
```

```{prf:example} On-policy sampling cannot repair nonrepresentability
:label: ex-reinforcement-learning-model-mismatch-on-policy
:nonumber:

Switch to the exploration action at both states. Its transition kernel is the reference
kernel itself, but $v_\pi=(3-p,4-p)$. No sequence of constant predictions can converge
to this value, whatever the sampling scheme.
```

This last obstruction is independent of redundant parameters: a single scalar feature
representing constants has the same limitation. It is not a failure of convergence to
the projected solution.

## Nonlinear features: which loss is being differentiated?

At a fixed parameter let $v$ be the current value, $y=\widehat T v$ the target and $r=y-v$
the residual. Let $K$ be the range of the feature Jacobian $\Phi$ and $\Pi$ the weighted
projection onto $K$. By the [orthogonal decomposition](#lem-reinforcement-learning-model-mismatch-split),
$$
 \underbrace{\|v-\Pi y\|_\xi^2}_{\text{(119)}}=
 \underbrace{\|\Pi r\|_\xi^2}_{J}+\|v-\Pi v\|_\xi^2.
$$
The last term vanishes for a linear architecture but need not vanish for a nonlinear one.
In square-root-weighted coordinates write $B=\Xi^{1/2}\Phi$ and $R=\Xi^{1/2}r$.
Here $B^*$ denotes the adjoint, and $P$ projects onto the range of $B$.

(thm-reinforcement-learning-model-mismatch-moment)=
**[The moment formula represents the projected residual](../reinforcement-learning-core/index.md#thm-reinforcement-learning-core-moment).**
In finite-dimensional real inner product spaces, if $W=B^*B$ is invertible, put
$w=W^{-1}B^*R$. Then $Ww=B^*R$, $PR=Bw$, and
$J=\|PR\|^2=\langle B^*R,w\rangle$. This is (120).

```{prf:example} The two displayed losses disagree
:label: ex-reinforcement-learning-model-mismatch-losses
:nonumber:

Take two states, uniform transition rows and weights, costs $(0,1/2)$, discount $1/2$ and
no uncertainty. For $v(t)=(1+t^2,1+t)$ the Gram scalar $(4t^2+1)/2$ is always positive.
At $t=0$ the loss in (119) is $1/2$ and the moment expression in (120) is zero.
```

```{prf:example} A stationary update but not a stationary point of (119)
:label: ex-reinforcement-learning-model-mismatch-frozen
:nonumber:

For this example the derivative of (119) at zero is $-2$. Starting at $(t,w)=(0,0)$,
the fast and nonlinear GTD2 updates (124)–(125) leave the pair unchanged for every state,
next state and pair of step lengths.
```

The check uses the scalar formulas before the parameter projection. Any projection fixing
zero preserves the example. It is not a counterexample to minimizing the corrected $J$.

### Differentiating the support

```{prf:lemma} All maximizing rows agree on the derivative when it exists
:label: lem-reinforcement-learning-model-mismatch-active
:nonumber:

Along any differentiable value curve $v(s)$, if $\sigma_U(v(s))$ is differentiable at $t$,
then its derivative there equals $p^\top v'(t)$ for **every** maximizer $p\in U$ at $t$.
```

The difference between the support and any fixed maximizing pairing has a minimum at $t$.
Continuity of the support alone is not enough for this argument.

```{prf:lemma} A switching maximizing row
:label: lem-reinforcement-learning-model-mismatch-kink-support
:nonumber:

With uniform nominal row and offsets $(u,-u)$, $|u|\le 1/2$, the maximum pairing of the
translated rows with $(t,0)$ is $\max(t,0)$.
```

```{prf:example} A kink with linear features
:label: ex-reinforcement-learning-model-mismatch-kink
:nonumber:

Use these rows at both states, uniform weights and first cost 1. The feature column
$(1,0)$ is constant with Gram scalar $1/2$. For positive discount the resulting loss
$J(t)=(t-1-\vartheta\max(t,0))^2/2$ is not differentiable at zero.
```

The left and right derivatives are $-1$ and $\vartheta-1$. There is no model mismatch here.

### A corrected derivative and the two mean updates

(thm-reinforcement-learning-model-mismatch-moving)=
**[Moving subspaces without a feature basis](../reinforcement-learning-core/index.md#thm-reinforcement-learning-core-moving).**
Let $P_s$ project onto a varying subspace $K_s$ in a finite-dimensional real inner product
space. Suppose $R(s)$, $P_s R(s)$ and a curve $g(s)\in K_s$ are differentiable at $t$,
with $g(t)=P_t R(t)$. Then, evaluating the right side at $t$,
$$
 \frac{d}{ds}\|P_sR(s)\|^2\bigg|_{s=t}
 = 2\big(\langle R',g\rangle+\langle R-g,g'\rangle\big).
$$

Differentiate $\langle R(s)-P_sR(s),g(s)\rangle=0$ to eliminate the derivative of the fit.

(thm-reinforcement-learning-model-mismatch-feature)=
**[Directional form of the corrected Lemma 4.5](../reinforcement-learning-core/index.md#thm-reinforcement-learning-core-feature).**
Along a parameter line, assume $R(s)$ and $B(s)$ are differentiable at $t$ and
$B(s)^*B(s)$ is invertible in a neighborhood of $t$. The derivative formula above holds
for $K_s=\operatorname{range} B(s)$ and $g(s)=B(s)w$, keeping
$w=(B(t)^*B(t))^{-1}B(t)^*R(t)$ **fixed** while differentiating.

Differentiability of the projected residual now follows from the moment formula and
local inversion. The term $g'$ differentiates the features; for a Jacobian these are the
second derivatives of the value function.

Return to unscaled coordinates. Write $f=\Pi r=\Phi w$, let $h$ denote the directional
change of $\Phi w$ holding $w$ fixed, and let $u\in K$ be the directional change of $v$.
For state $i$ and next state $j$ write $d_{ij}$ for a TD error and $b_{ij}$ for a sampled
target derivative. For instance, with offset set $U_i$ and a differentiable support along
the line, use
$$
 d_{ij}=c_i+\vartheta(v_j+\sigma_{U_i}(v))-v_i,
 \qquad b_{ij}=\vartheta(u_j+\partial\sigma_{U_i}(v)).
$$

```{prf:theorem} Mean GTD2 and TDC directions at the fitted weight
:label: thm-reinforcement-learning-model-mismatch-directions
:nonumber:

Suppose the respective row means are $r_i$ and $z_i$. Average first over each supplied
next-state law, then over $i$ with weights $\xi_i$. Both
$$
 (u_i-b_{ij}) f_i-(d_{ij}-f_i)h_i,\qquad
 d_{ij}u_i-b_{ij}f_i-(d_{ij}-f_i)h_i
$$
have mean $-\langle z-u,f\rangle_\xi-\langle r-f,h\rangle_\xi$. When $z$ is the target
derivative, this is $-J'/2$ by the preceding formula.
```

Their mean difference vanishes because $r-f$ is orthogonal to $u$. This is an identity
at the fitted weight, not a claim that the fast recursion has already reached it.

```{prf:example} Missing factors can stop both printed parameter updates
:label: ex-reinforcement-learning-model-mismatch-updates
:nonumber:

In a one-state self-loop with cost and discount $1/2$, no uncertainty and $v(t)=t$, the
linear GTD2 direction in (115) and the nonlinear TDC direction in (126) both vanish at
$t=0$ for every fast weight. Yet the derivative of $(t-(1/2+t/2))^2$ there is $-1/2$.
```

## Projected directions and the printed convergence claims

Theorem 4.6 invokes convergence to a set of *stable* equilibria. For counterexamples it
can suffice to separate the iterates from **every** equilibrium, without deciding which
ones are stable. For a differentiable scalar loss $J$ on an interval $C$ use the
[one-sided velocity](../reinforcement-learning-core/index.md#thm-reinforcement-learning-core-velocity)
with $v=-J'/2$. An equilibrium is a feasible point where that velocity vanishes, or equivalently
where $J'(x)(y-x)\ge0$ for every $y\in C$ by the
[stationarity test](../reinforcement-learning-core/index.md#thm-reinforcement-learning-core-stationary).

```{prf:example} A boundary is not a two-sided derivative
:label: ex-reinforcement-learning-model-mismatch-boundary
:nonumber:

For nearest-point clipping onto $[0,1]$ at $x=1$ and $v=1$, the projected quotient
has right limit zero and left limit one, so the two-sided limit does not exist.
For $v=-1$ its right limit is $-1$: the inward velocity is not removed.
```

```{prf:example} A continuous field can acquire a jump
:label: ex-reinforcement-learning-model-mismatch-jump
:nonumber:

Project the constant field $1$ onto $[0,1]$ using the right quotient. The resulting
field is $1$ on $(0,1)$ and zero at $1$, and is not continuous there relative to the interval.
```

```{prf:lemma} Excluding a neighborhood of equilibria
:label: lem-reinforcement-learning-model-mismatch-gap-test
:nonumber:

If $x$ is interior and the derivative is continuous and nonzero there, some $\varepsilon>0$
separates $x$ from every equilibrium. Indeed, both directions are feasible at nearby
interior points, so stationarity there requires zero derivative.
```

### Why the objective and both factors matter

Use the [two-state loss example](#ex-reinforcement-learning-model-mismatch-losses) and
project the slow parameter onto $[-2,2]$. In each recursion below $a_n,b_n$ denote slow
and fast steps, respectively. All the failures hold for arbitrary steps, hence also for the
[separated power sequences](../reinforcement-learning-core/index.md#lem-reinforcement-learning-core-powers).

```{prf:lemma} Regularity of the example
:label: lem-reinforcement-learning-model-mismatch-regular
:nonumber:

The derivatives of the two state values are $2t,1$. The feature column has Euclidean
Lipschitz constant $2$ and the Gram scalar is at least $1/2$ everywhere.
```

```{prf:example} Nonlinear GTD2 versus the literal loss (119)
:label: ex-reinforcement-learning-model-mismatch-gtd-failure
:nonumber:

The loss in (119) is continuously differentiable in this example. Starting from $(0,0)$,
(124)–(125) stay there for every state-successor sequence. There exists $\varepsilon>0$
such that the slow iterate stays at least $\varepsilon$ from every projected equilibrium
of that loss at all times.
```

At zero the moment loss (120) is already zero. This argument therefore does **not**
refute convergence for the projected residual.

```{prf:example} Linear GTD2 (115) and nonlinear TDC (126)
:label: ex-reinforcement-learning-model-mismatch-missing-factors
:nonumber:

In the [one-state example](#ex-reinforcement-learning-model-mismatch-updates), start the slow
parameter at zero with arbitrary fast weight. For each of the two printed recursions, the
slow parameter stays zero for all time and is uniformly separated from every equilibrium
of $J(t)=(t-(1/2+t/2))^2$ on $[-2,2]$.
```

### Linear TDC: two different TD errors

In (116), the answer depends on which definition of $\widetilde d$ is used. Take two
states with costs $(1/2,0)$, discount $1/4$, and a policy whose nominal successor is always
state $1$ (states numbered $0,1$). The other action uses uniform rows. Use uniform
reference weights, $v_t=(t,0)$, $C=[1/4,5/4]$ and common exact offsets
$U=\{(u,-u):0\le u\le1/2\}$.

```{prf:lemma} A common exact uncertainty set
:label: lem-reinforcement-learning-model-mismatch-tdc-data
:nonumber:

The offsets form a convex set, $\beta=0$, and domination holds for every policy with
$\alpha=1/2$. The feature column $(1,0)$ spans the chosen space and has Gram scalar $1/2$.
```

```{prf:lemma} The actual projected error
:label: lem-reinforcement-learning-model-mismatch-tdc-loss
:nonumber:

For $t>0$ the offset support has derivative $1/2$, and the weighted projected loss satisfies
$$
 J(t)=\tfrac12(1/2-7t/8)^2,\qquad J'(t)=\tfrac{49}{64}(t-4/7).
$$
```

```{prf:lemma} Including both endpoints
:label: lem-reinforcement-learning-model-mismatch-tdc-equilibrium
:nonumber:

On $[1/4,5/4]$ the unique projected equilibrium is $4/7$.
```

```{prf:example} Linear TDC (116) with the local definition (108)
:label: ex-reinforcement-learning-model-mismatch-tdc-failure
:nonumber:

Using $\widetilde d=c+\vartheta v_t(j)+\sigma_U(v_t)-v_t(i)$ and starting at $(1,0)$,
the iterates remain $(1,0)$ for every sequence of sampled states with the specified
successor. They stay exactly $3/7$ from the equilibrium. The loss is $9/128$ instead of zero.
```

At state zero (108) gives $1/2+1/2-1=0$. In contrast, (48) discounts the support and
gives $1/2+1/8-1=-3/8$. The example is not a counterexample to (116) with (48).

## Even the corrected algorithms can reach an unstable equilibrium

Is fixing the objective, the discount and the missing pairing enough? **No.** In this
example there is no kink in the support, the moment loss has a unique zero strictly
inside the constraint interval, and the fitted mean directions really are its negative
half-gradient. Nevertheless, with probability at least $1/4$ both algorithms reach a
different interior equilibrium from zero and never leave. We prove instability using
actual solutions of the projected equation, separately from failure to minimize.

### Smooth data, signed proxy

Take states $0,1$, costs $9,0$, discount $1/2$ and the evaluated action with both
nominal rows $(0,1)$. Use independent uniform state draws and the actual nominal
successor $1$. For each row the common proxy offsets are
$\widehat U=\{(z,-z):0\le z\le2\}$. Put $t=\theta-4$ and let
$$
 v_\theta=(3+t,2-t^2),\qquad \phi_\theta=(1,-2t),\qquad H=(0,-2).
$$
The slow parameter is clipped to $[-1,9]$. The illustration uses a signed proxy; it is
not a claim about exact probability rows alone.

```{prf:example} The two transition laws
:label: ex-reinforcement-learning-model-mismatch-trap-data
:nonumber:

The evaluated successor is deterministic. The other action realizes the uniform reference
kernel. The true offsets are precisely those proxy offsets that preserve nonnegativity
and mass one after translation by the appropriate nominal row.
```

```{prf:lemma} A single active offset on the whole line
:label: lem-reinforcement-learning-model-mismatch-trap-support
:nonumber:

The support is $2(1+t+t^2)$, attained at $z=2$ since $1+t+t^2$ is strictly positive.
```

```{prf:lemma} Regularity and nonsingularity
:label: lem-reinforcement-learning-model-mismatch-trap-regular
:nonumber:

The proxy segment is convex, the support along the parameter is twice continuously
differentiable with derivative $2(1+2t)$, and $\phi_\theta,H$ are the first and second
value derivatives. The feature column has Euclidean Lipschitz constant $2$ and the Gram
scalar is $D(t)/2\ge1/2$, where $D(t)=1+4t^2$.
```

```{prf:lemma} The discounted TD errors
:label: lem-reinforcement-learning-model-mismatch-trap-td
:nonumber:

The one-transition errors are $d=(8+t^2/2,t+3t^2/2)$. This is also the vector
$\widehat T_\pi v_\theta-v_\theta$.
```

Write $F(t)=8-3t^2/2-3t^3$.

```{prf:lemma} The corrected objective, by orthogonal projection
:label: lem-reinforcement-learning-model-mismatch-trap-loss
:nonumber:

The moment $b=\mathbb E[d_i\phi_i]$ is $F(t)/2$. For weighted projection onto the
feature column, $J(\theta)=\|\Pi_\theta d\|_\xi^2=b^2/(D(t)/2)=F(t)^2/(2D(t))$.
```

```{prf:theorem} The exact solution is inside the interval
:label: thm-reinforcement-learning-model-mismatch-trap-zero
:nonumber:

There is a $v\in(5,6)$ such that $J(\theta)=0$ if and only if $\theta=v$, even on the whole line.
```

### A stationary point that repels solutions

```{prf:lemma} Derivative of the repaired loss
:label: lem-reinforcement-learning-model-mismatch-trap-slope
:nonumber:

$J'(\theta)=-t F(t)(35+9t+6t^2+24t^3)/D(t)^2$. In particular the derivative is
negative immediately to the right of $4$.
```

```{prf:example} A non-minimizing equilibrium
:label: ex-reinforcement-learning-model-mismatch-trap-nonminimum
:nonumber:

$J(4)=32$. The point $4$ is a projected equilibrium, but not a constrained local minimum.
```

Here a solution segment is a differentiable curve in the interval whose derivative at
every time equals the **right** projected velocity of $-J'/2$. Lyapunov stability requires
that for every $\varepsilon>0$ there is $\delta>0$ such that every segment starting within
$\delta$ ends within $\varepsilon$, regardless of duration.

```{prf:lemma} Constructing an escaping solution
:label: lem-reinforcement-learning-model-mismatch-escape-segment
:nonumber:

For an interval $[l,u]$, if $l<a<b<u$, $J'$ is continuous and $J'<0$ on $[a,b]$,
there is a solution segment from $a$ to $b$ in finite positive time.
```

Integrate the reciprocal of the positive velocity $-J'/2$ from $a$. The resulting
clock is strictly increasing; its inverse solves the equation. For differentiation at
both endpoints extend the velocity by its endpoint values outside $[a,b]$.

```{prf:theorem} Instability witnessed by solution segments
:label: thm-reinforcement-learning-model-mismatch-trap-escape
:nonumber:

For every $\delta>0$ there is a solution segment starting within $\delta$ of $4$
and ending exactly $1/2$ away from it.
```

```{prf:theorem} Separation from the stable set
:label: thm-reinforcement-learning-model-mismatch-trap-gap
:nonumber:

Every stable equilibrium on $[-1,9]$ is strictly farther than $1/2$ from $4$.
```

Indeed, the derivative excludes every other equilibrium in that neighborhood. The
escaping solutions exclude stability at $4$ itself.

### The stochastic updates hit the repeller

For observation $i$, use $m=\phi_i w$, $B=(\phi_1+2(1+2t))/2$, $h=(d_i-m)H_iw$.
Update $w$ by $b_nY$ and clip $\theta+a_nG$, using the common old pair, where
$$
 Y=(d_i-m)\phi_i,\qquad G_2=(\phi_i-B)m-h,\qquad G_C=d_i\phi_i-Bm-h.
$$

```{prf:lemma} The fitted drifts are correct
:label: lem-reinforcement-learning-model-mismatch-trap-drift
:nonumber:

At $w=F(t)/D(t)$, $\mathbb E Y=0$ and $\mathbb E G_2=\mathbb E G_C=-J'(\theta)/2$.
```

Use $a_n=1/[4(n+1)]$, $b_n=1/[2(n+1)^r]$ with $1/2<r<1$, from $(\theta_0,w_0)=(0,0)$.

```{prf:lemma} An invariant parameter after two draws
:label: lem-reinforcement-learning-model-mismatch-trap-hit
:nonumber:

If the first two draws are state zero then for both methods $\theta_n=4$ for every
$n\ge2$, whatever the remaining observations. For TDC the fast parameter also stays at $8$.
```

At the first draw $d_0=16$. Both fast weights become $8$. TDC moves directly to $4$;
GTD2's first slow step is zero and its second adds $32/8=4$. Thereafter the GTD2 slow
direction vanishes for either observation, even while its fast weight changes.

```{prf:example} Failure after all three formula repairs
:label: ex-reinforcement-learning-model-mismatch-trap-failure
:nonumber:

The two step sequences satisfy the Robbins–Monro and vanishing-ratio conditions. Under
the uniform product law the two-draw event has probability $1/4$. On that same event,
neither corrected method approaches the stable equilibria or the constrained local minima.
Here approaching a set means eventually being within every positive tolerance of some
member, which may depend on the time.
```

## What the corrected nonlinear methods do converge to

For the very same example we will prove almost-sure **point convergence** of both
parameters. This is compatible with the failure above: the limiting equilibrium can
be unstable. First we give a general replacement for Theorem 4.6 and the nonlinear
part of Corollary 4.7. It does not assume that the fast weight tracks its fit, that
the iterates are bounded, or that a limiting differential equation converges.

### Conditions on individual samples

Let $C$ be nonempty, compact and convex in a real inner product space, with nearest-point
map $\Gamma$. A finite observation $j$ has a fixed conditional law $p$ given the past.
At a parameter $x\in C$ the observation gives $(d,\phi,B,H)$: TD error, current feature,
derivative of the discounted target and Hessian of the current value. Put
$m_w=\langle\phi,w\rangle$ and use the simultaneous updates
$$
 \begin{aligned}
 Y&=(d-m_w)\phi, & h&=(d-m_w)Hw,\\
 G_2&=m_w(\phi-B)-h, & G_C&=d\phi-m_wB-h,\\
 x^+&=\Gamma(x+a_nG), & w^+&=w+b_nY.
 \end{aligned}
$$
The two choices of $G$ are GTD2 and TDC, respectively. A bar denotes averaging over $j$
at fixed parameters. In particular a fast fit $w_x$ means $\bar Y(x,w_x)=0$.

```{prf:lemma} The two slow directions differ by the fast sample
:label: lem-reinforcement-learning-model-mismatch-nonlinear-sample
:nonumber:

For **every** $w$ and observation, $G_C=G_2+Y$. Thus the fitted mean directions agree
but the sampled updates need not agree, even at the fit.
```

Here are the `Regular` hypotheses. For constants $L\ge0$, $m>0$ assume:

- $|d|,\|\phi\|,\|B\|,\|H\|_{\mathrm{op}}\le L$ for each parameter and observation.
- At the same observation and a second feasible parameter $y$, let $v=y-x$ and
  $\Delta d=d(y)-d(x)$, $\Delta\phi=\phi(y)-\phi(x)$. Require
  $|\Delta d|,\|\Delta\phi\|\le L\|v\|$ and
  $$
  |\Delta d-\langle B-\phi,v\rangle|\le L\|v\|^2,\qquad
  |\langle\Delta\phi,w\rangle-\langle Hw,v\rangle|\le L\|v\|^2\|w\|
  $$
  for every $w$, using the coefficients at $x$ on the right of each subtraction.
- The Gram quadratic form $Q_x(w)=\mathbb E_p m_w^2$ satisfies $Q_x(w)\ge m\|w\|^2$.

These are uniform bounds on the **samples**, not an assumed formula for the gradient
of the projected loss. In particular, a Lipschitz feature column alone does not give
the two Taylor estimates. A switching support can violate them.

### A loss calculation without differentiating an inverse

Consider the scalar score $q_x(w)=2d m_w-m_w^2$ at one observation, and let
$J(x)=Q_x(w_x)$.

```{prf:lemma} Completing the square at a fast fit
:label: lem-reinforcement-learning-model-mismatch-nonlinear-score
:nonumber:

For every $w$, $J(x)=\mathbb E_p q_x(w)+Q_x(w-w_x)$.
```

The cross term vanishes by the fast normal equation. Consequently one can evaluate
the score at a **frozen** weight and bound the cost of not refitting.

```{prf:lemma} A single-sample model at fixed weight
:label: lem-reinforcement-learning-model-mismatch-nonlinear-taylor
:nonumber:

Under the coefficient and Taylor bounds, for $\|w\|\le R$,
$$
 |q_y(w)-q_x(w)+2\langle G_2(x,w,j),y-x\rangle|
 \le L^2(6R+3R^2)\|y-x\|^2.
$$
```

```{prf:theorem} Regularity of the moving fit
:label: thm-reinforcement-learning-model-mismatch-nonlinear-fit
:nonumber:

Under `Regular`, given a fast fit at each feasible point,
$\|w_y-w_x\|\le A\|y-x\|$ with $A=2L^2(1+L^2/m)/m$.
```

In fact the mean fast update satisfies
$\langle w-w_x,\bar Y(x,w)\rangle=-Q_x(w-w_x)$, hence
$\|w-w_x\|\le\|\bar Y(x,w)\|/m$. Use $w=0$ to bound $\|w_x\|$ by $R=L^2/m$,
then $w=w_y$ to prove the Lipschitz estimate.

```{prf:theorem} Quadratic model for the fitted loss
:label: thm-reinforcement-learning-model-mismatch-nonlinear-model
:nonumber:

Let $f(x)=\bar G_2(x,w_x)=\bar G_C(x,w_x)$. Then
$$
 |J(y)-J(x)+2\langle f(x),y-x\rangle|
 \le \big[L^2(6R+3R^2)+(LA)^2\big]\|y-x\|^2.
$$
```

The second term pays for $Q_y(w_x-w_y)$. This identifies the negative half-gradient
in feasible directions, including at the boundary, without needing a smooth projector.

### Tracking, stationarity and point convergence

Use deterministic starts $x_0\in C$, $w_0$ arbitrary, and two Robbins–Monro step
sequences with $b_n>0$, $a_n/b_n\to0$ and the **additional** condition
$\sum_n a_n^2/b_n<\infty$. This holds for the [separated power steps](../reinforcement-learning-core/index.md#lem-reinforcement-learning-core-charge)
with $1/2<r<1$, also after positive constant rescaling. Write
$$
 Z=\{x\in C:\langle f(x),y-x\rangle\le0\text{ for all }y\in C\}.
$$

```{prf:theorem} Projected nonlinear GTD2 and TDC
:label: thm-reinforcement-learning-model-mismatch-nonlinear-limit
:nonumber:

Under `Regular`, existence of the fast fit and the sampling, constraint and clock
hypotheses above, for either update almost surely
$$
 w_n-w_{x_n}\to0,\qquad \sum_n b_n\|w_n-w_{x_n}\|^2<\infty,\qquad
 \operatorname{dist}(x_n,Z)\to0.
$$
If $Z$ is finite, almost surely $(x_n,w_n)\to(z,w_z)$ for some $z\in Z$.
```

The [projected two-clock proof](../reinforcement-learning-core/index.md#thm-reinforcement-learning-core-tracking)
first proves boundedness of the unprojected weight. This matters because the Hessian
term in the slow update can grow quadratically in $w$. On every ball of radius $U$
the slow directions are Lipschitz in $w$ with constant $L^2(3+2U)$. Thus the bias
from using the actual weight rather than the fit is controlled on each bounded path.

```{prf:corollary} When the stationary points are minimizers
:label: cor-reinforcement-learning-model-mismatch-nonlinear-convex
:nonumber:

If $J$ is convex on $C$, $Z$ is exactly the set of global minimizers over $C$.
```

Consequently a unique minimizer in the convex case gives point convergence. A unique
**zero** of a nonconvex loss does not suffice, as the example below confirms.

### Robust policy evaluation

For each state $i$, let $\phi_i$ and $H_i$ be the value gradient and Hessian, and
$u_i$ the derivative of the proxy support along the value parametrization. The
observations now are pairs $(i,j)$ with conditional law $\xi_i p_{i,\pi(i)}(j)$.

```{prf:lemma} Corrected robust samples
:label: lem-reinforcement-learning-model-mismatch-nonlinear-updates
:nonumber:

Use the discounted error (48), $B=\vartheta(\phi_j+u_i)$ and the current $\phi_i,H_i$.
The resulting fast update and both slow updates are exactly the directions above.
```

```{prf:theorem} Projection gives the fast fit and the loss
:label: thm-reinforcement-learning-model-mismatch-nonlinear-projection
:nonumber:

Choose a weight $w_x$ representing $\Pi_x(\widehat T_\pi v_x-v_x)$ in the feature
space at $x$. Then $\bar Y(x,w_x)=0$ and
$J(x)=\|\Pi_x(\widehat T_\pi v_x-v_x)\|_\xi^2$.
```

This fit exists by membership in the feature range. Its normal equation follows from
weighted orthogonality and the evaluated-action conditional mean of the sampled error.
The algorithm never computes the fit or a Gram inverse.

```{prf:theorem} Robust nonlinear replacement for Theorem 4.6 and Corollary 4.7
:label: thm-reinforcement-learning-model-mismatch-nonlinear-robust
:nonumber:

In finite-dimensional parameter space, impose `Regular` on the robust samples and
the stated constraint, sampling and clock conditions. For either corrected method,
almost surely the fast weight tracks the fit and the parameter approaches the zero
set of the right projected velocity of $f$. If that set is finite, both parameters
converge to a pair $(z,w_z)$ with zero projected velocity.
```

### Applying the theorem to the unstable example

Return to $[-1,9]$ with the two uniform observations, substituting the deterministic
successor into each sample. Use **the same** steps and zero start as before.

```{prf:example} The example meets the positive hypotheses
:label: ex-reinforcement-learning-model-mismatch-trap-regularity
:nonumber:

The sample bounds and Taylor inequalities hold with $L=100$, the Gram bound with
$m=1/2$, and the fit is $w_x=F(x-4)/D(x-4)$. Its fitted field is $-J'(x)/2$.
```

There are only finitely many projected equilibria: aside from the endpoints and $4$,
the derivative formula leaves only the unique zero of $F$ and at most one zero of the
strictly increasing cubic $35+9t+6t^2+24t^3$.

```{prf:example} Almost-sure point convergence on the counterexample
:label: ex-reinforcement-learning-model-mismatch-trap-limit
:nonumber:

For each corrected method almost surely the slow parameter converges to an equilibrium
$z$ of the projected equation and the fast weight converges to $w_z$.
```

```{prf:example} The limit on the two-draw event
:label: ex-reinforcement-learning-model-mismatch-trap-pair
:nonumber:

Almost surely on the event that the first two draws are state zero, **both** methods
converge to $(4,8)$. Even perfect tracking in the limit does not avoid the unstable point.
```

## A two-timescale replacement for linear GTD2 and TDC

The ordinary TD theorem required a contraction. We now drop that test, but require
nonsingular moment operators and an affine TD error. This gives a positive result for
both corrected recursions in Section 4.2, not just for their means at a fitted weight.

Each observation $j$ in a finite alphabet supplies a cost $c_j$ and vectors $\phi_j,r_j$
in a finite-dimensional real inner product space. Here $j$ can encode a whole transition.
Write $B_j=\phi_j-r_j$, $d_j=c_j-\langle r_j,\theta\rangle$ and $m_j=\langle\phi_j,w\rangle$.
Both algorithms use the same observation and the same **pre-update** parameters:
$$
 Y_j=(d_j-m_j)\phi_j,\quad G_{2,j}=m_jr_j,\quad G_{C,j}=G_{2,j}+Y_j,
 \qquad (\theta^+,w^+)=(\theta+a_n G_j,\ w+b_n Y_j).
$$
There is no projection of either parameter. In `LinearGTD.run`, `tdc = false` selects
GTD2 and `tdc = true` selects TDC.

```{prf:lemma} The difference is the fast update
:label: lem-reinforcement-learning-model-mismatch-gtd-difference
:nonumber:

Sample by sample, $G_{C,j}=d_j\phi_j-m_j B_j$. Thus the two slow directions differ by
$Y_j$, which need not have zero mean away from the fast fit.
```

Assume the conditional law given the history is $p$, the sample is observed by the
next step, and write $\mathbb E$ for averaging over $p$. Set
$$
 W=\mathbb E[\phi\phi^\top],\quad A=\mathbb E[\phi r^\top],\quad
 b=\mathbb E[c\phi],\quad M(\theta)=\mathbb E[d\phi]=b-A\theta.
$$
Suppose $A,W$ are invertible. No symmetry or positive definiteness is imposed on $A$.
Write $v=A^{-1}b$, $L=W^{-1}A$ and $w^*(\theta)=W^{-1}M(\theta)=-L(\theta-v)$.

```{prf:lemma} Uniform control from the Gram operator
:label: lem-reinforcement-learning-model-mismatch-gram-coercive
:nonumber:

There is $\mu>0$ with $\langle u,Wu\rangle\ge\mu\|u\|^2$ for all $u$.
```

If the quadratic form were zero, every positive-mass feature would be orthogonal
to $u$, hence $Wu=0$. Now use compactness on the unit sphere.

```{prf:lemma} Slow drifts off the fitted graph
:label: lem-reinforcement-learning-model-mismatch-gtd-drift
:nonumber:

In coordinates $x=\theta-v$, $e=w+Lx$, the GTD2 drift is $A^\top(e-Lx)$ and the
TDC drift is $A^\top(e-Lx)-We$.
```

```{prf:theorem} Joint convergence to the unique zero
:label: thm-reinforcement-learning-model-mismatch-gtd-limit
:nonumber:

Let $a_n,b_n$ be Robbins–Monro steps with $b_n>0$ and $a_n/b_n\to0$. Under the
conditional sampling and invertibility assumptions above, from any deterministic
initial pair, **either** corrected algorithm satisfies almost surely
$$
 \theta_n\longrightarrow v,\qquad w_n-w^*(\theta_n)\longrightarrow0,\qquad w_n\longrightarrow0.
$$
The moment loss $\langle M(\theta),W^{-1}M(\theta)\rangle$ is nonnegative and
vanishes exactly at $v$.
```

The tracking error obeys $e^+=e+b_nY+a_n LG$, with $\mathbb E Y=-We$. The last term
cannot be discarded: it records the movement of the fit. At $e=0$ the joint slow
contribution $f(x,e)=\langle x,\mathbb E G\rangle+\langle e,L\mathbb E G\rangle$ equals
$-\langle Lx,WLx\rangle$. For sufficiently small $m>0$, $f(x,0)+m\|x\|^2<0$ off zero.
On the compact part of the unit sphere where $f(x,e)+m\|x\|^2\ge0$, the denominator
$\|e\|^2$ is therefore bounded away from zero. By homogeneity,
$f(x,e)\le-m\|x\|^2+C\|e\|^2$ everywhere. The sample increments are affine with a
finite alphabet, so their squared norms grow at most linearly in the energy. The
[core two-clock theorem](../reinforcement-learning-core/index.md#thm-reinforcement-learning-core-coupled)
now applies. No boundedness of the iterates or summability of $a_n^2/b_n$ is assumed.

### Which robust problems does this cover?

Return to the weighted pair law $\xi_i p_{i,\pi(i)}(j)$ for the **evaluated** action.
Let $\Phi\theta(i)=\langle\phi_i,\theta\rangle$ and assume that on these values the
proxy support is linear: $\sigma_{\widehat U_{i,\pi(i)}}(\Phi\theta)=\langle u_i,\theta\rangle$
for every $i,\theta$. This includes nominal transitions and fixed offsets. It does not
cover arbitrary switching of active rows. For pair $(i,j)$ take its cost at $(i,\pi(i))$,
current feature $\phi_i$ and $r=\phi_i-\vartheta(\phi_j+u_i)$.

```{prf:lemma} The corrected robust samples
:label: lem-reinforcement-learning-model-mismatch-gtd-samples
:nonumber:

With $d$ from (48), $m=\langle\phi_i,w\rangle$ and $B=\vartheta(\phi_j+u_i)$, the
sample residual is $d$, the fast direction is $(d-m)\phi_i$, and the two slow directions
are $m(\phi_i-B)$ and $d\phi_i-mB$ respectively.
```

```{prf:lemma} The loss in value space
:label: lem-reinforcement-learning-model-mismatch-gtd-loss
:nonumber:

Put $K=\operatorname{range}\Phi$, $F=\Pi_K\widehat T_\pi$ and $z=F(\Phi\theta)-\Phi\theta$.
Then $M(\theta)=\Phi^\top\Xi z$ and $\langle M(\theta),W^{-1}M(\theta)\rangle=\|z\|_\xi^2$.
```

```{prf:corollary} Corrected linear robust gradient TD
:label: cor-reinforcement-learning-model-mismatch-gtd-robust
:nonumber:

Under the affine-support hypothesis, nonsingular $A,W$, conditional pair sampling and the
same step conditions, $F(\Phi\theta)=\Phi\theta$ exactly when $\theta=v$. From any initial
pair both methods converge almost surely to $(v,0)$.
```

### An expanding example where ordinary TD cannot follow

Let the features of two states be $1,2$ and the reference weights $9/10,1/10$.
Both evaluated rows go to the second state at cost one, with discount $9/10$ and no
uncertainty. Thus $r=\phi-9/5$ and the TD error is $1-r\theta$.

```{prf:example} A repelling projected fixed point
:label: ex-reinforcement-learning-model-mismatch-gtd-expansion
:nonumber:

Here $W=13/10$, $A=-17/25$ and $v=-55/34$. The weighted normal equation for the
new coefficient $t$ is equivalent to $t=11/13+(99/65)\theta$. Its slope exceeds one.
```

```{prf:example} Ordinary TD misses the solution on every path
:label: ex-reinforcement-learning-model-mismatch-gtd-ordinary
:nonumber:

From zero with harmonic steps, every ordinary TD iterate is nonnegative, regardless
of the observations. It cannot converge to $-55/34$.
```

```{prf:example} Recovery by either corrected method
:label: ex-reinforcement-learning-model-mismatch-gtd-recovery
:nonumber:

For independent draws with the given weights, $a_n=1/(n+1)$ and $b_n=1/(n+1)^r$,
$1/2<r<1$, GTD2 and TDC each converge almost surely to $(-55/34,0)$ from every
deterministic initial pair.
```

The negative coefficient is the solution of the **projected** equation. It is not
the true value, which is positive in both states.

:::{admonition} Stronger than the paper
:class: tip

- The [saddle](#thm-reinforcement-learning-model-mismatch-saddle) and
  [minimax identity](#thm-reinforcement-learning-model-mismatch-minimax) allow both
  strategies to use full state histories, not just time and the current state. The
  [maximizing](#thm-reinforcement-learning-model-mismatch-nature-response) and
  [minimizing](#thm-reinforcement-learning-model-mismatch-agent-response) responses work
  simultaneously from every start. The [coupled model](#ex-reinforcement-learning-model-mismatch-hull)
  quantifies the effect of dropping the joint row constraint.
- The [one-sided fixed-point comparison](#thm-reinforcement-learning-model-mismatch-order)
  does not need monotonicity of the proxy. This yields a [separate greedy-policy value bound](#thm-reinforcement-learning-model-mismatch-policy-loss)
  with one copy of the sup-norm table error in the numerator.
- The [supersolution comparison](#thm-reinforcement-learning-model-mismatch-sandwich) and
  [loss bound](#thm-reinforcement-learning-model-mismatch-supersolution-loss) remove the
  $1/(1-\vartheta)$ loss for Bellman supersolutions. For the
  [actual proxy-greedy policy](#cor-reinforcement-learning-model-mismatch-actual-policy), the
  relative Q-error coefficient improves by a factor $\vartheta$ over the proxy-table bound.
- The [sampled theorem](#thm-reinforcement-learning-model-mismatch-sampled-limit) gives the
  sharper policy bound for **all** sufficiently late greedy choices, even at ties. With
  [no mismatch](#cor-reinforcement-learning-model-mismatch-sampled-exact), their values are
  eventually exactly optimal. On fresh trajectories the
  [deployment bound](#cor-reinforcement-learning-model-mismatch-deployment) even permits
  switching among late tables using the history. The [general convergence result](#thm-reinforcement-learning-model-mismatch-oracle)
  needs only contraction toward the limit, no a priori iterate bound and no independence
  across coordinates.
- The [two-state family](#ex-reinforcement-learning-model-mismatch-nominal) quantifies the true
  policy loss from ignoring uncertainty even when the proxy introduces no mismatch.
- The [exact exploration shift](#ex-reinforcement-learning-model-mismatch-sarsa-shift) and
  [pathwise obstruction](#ex-reinforcement-learning-model-mismatch-paired) distinguish fixed
  exploration from mismatch. The [replacement mean bound](#thm-reinforcement-learning-model-mismatch-sarsa-bias)
  controls both errors, including the [greedy policy](#cor-reinforcement-learning-model-mismatch-sarsa-policy).
  The [sampled result](#thm-reinforcement-learning-model-mismatch-sampled-sarsa) and
  [almost-sure shift](#ex-reinforcement-learning-model-mismatch-sampled-shift) extend this
  comparison beyond fixed points.
- The [two-state SARSA example](#ex-reinforcement-learning-model-mismatch-exploration-gap)
  and [concrete sampled run](#cor-reinforcement-learning-model-mismatch-independent-loss)
  show that the greedy policy itself can be wrong, not only the learned table. At discount
  $1/4$ and zero mismatch the relative Q-loss can reach $\delta/48$; the
  [uniform upper bound](#thm-reinforcement-learning-model-mismatch-exploration-upper) is
  $\delta/2$. This gives the worst-case order in $\delta$ with bounded costs.
- The [one-row convergence theorem](#thm-reinforcement-learning-model-mismatch-visit-oracle)
  permits adaptive, arbitrarily sparse visits with local steps. A
  [global harmonic clock](#ex-reinforcement-learning-model-mismatch-global-clock) can fail.
  On communicating models [fixed exploration ensures visits](#thm-reinforcement-learning-model-mismatch-exploration-visits).
  The [same-path comparison](#thm-reinforcement-learning-model-mismatch-online-separation)
  separates the Q-learning and SARSA policies even when both learn from a single
  trajectory that covers every pair.
- The [TD counterexample](#thm-reinforcement-learning-model-mismatch-trace-divergence) uses
  positive trace weights. The [finite forward guarantee](#thm-reinforcement-learning-model-mismatch-forward-limit)
  gives a scale-invariant sufficient test and a bias bound independent of the normalized
  tail mass. The [sampled guarantee](#thm-reinforcement-learning-model-mismatch-sampled-forward)
  allows dependence across lags. The [stopped-episode theorem](#thm-reinforcement-learning-model-mismatch-episode-limit)
  instead uses [cancellation across consecutive transitions](#thm-reinforcement-learning-model-mismatch-episode-cancel).
  It covers [both trace rules](#thm-reinforcement-learning-model-mismatch-geometric-limit),
  including [all nominal trace parameters](#cor-reinforcement-learning-model-mismatch-nominal-episode)
  and [simulations from each state](#thm-reinforcement-learning-model-mismatch-batch-starts).
  The [exact cycle](#thm-reinforcement-learning-model-mismatch-cycle-failure) shows why
  even geometric eligibility at zero mismatch needs care: there is no limit for long
  traces, but [shortening them works](#thm-reinforcement-learning-model-mismatch-cycle-recovery).
  These are replacements, not proofs of the original claims.
- The [weighted estimate](#thm-reinforcement-learning-model-mismatch-weighted) uses
  $\alpha+\vartheta\|d\|_\xi$ instead of $\sqrt{2(\alpha^2+\vartheta^2 B^2)}$ and only needs
  domination for the selected actions. The [RMS bound](#lem-reinforcement-learning-model-mismatch-rms)
  and [comparison of moduli](#lem-reinforcement-learning-model-mismatch-paper-modulus) show why
  the contraction test is weaker. The [squared error estimate](#thm-reinforcement-learning-model-mismatch-projected-error)
  improves the [exact-case factor](#cor-reinforcement-learning-model-mismatch-exact-error)
  from $1/(1-\alpha)$ to $1/\sqrt{1-\alpha^2}$.
- The [column condition](#thm-reinforcement-learning-model-mismatch-columns) can hold
  [without domination](#ex-reinforcement-learning-model-mismatch-missing-edge). Under
  domination the [geometric-mean coefficient](#cor-reinforcement-learning-model-mismatch-geometric)
  is [sharp at zero mismatch](#ex-reinforcement-learning-model-mismatch-sharp). The
  [mixed error bound](#cor-reinforcement-learning-model-mismatch-mixed) retains a smaller
  amplification factor for approximation error even at nonzero mismatch.
- The [one-transition update](#lem-reinforcement-learning-model-mismatch-td-step)
  [converges almost surely](#thm-reinforcement-learning-model-mismatch-td-limit) under
  explicit conditional sampling. Its [limit error](#thm-reinforcement-learning-model-mismatch-sampled-projection)
  obeys the deterministic estimates. A [stationary counterexample](#ex-reinforcement-learning-model-mismatch-stationary-failure)
  distinguishes these assumptions from equality of the one-time marginals.
- [Ordinary linear TD](#thm-reinforcement-learning-model-mismatch-linear-limit) uses no
  Gram inverse and converges to the representative closest to the initialization, even
  for redundant features. It needs contraction only on the feature range. Under that
  weaker hypothesis the [residual bound](#thm-reinforcement-learning-model-mismatch-residual)
  is [attained](#ex-reinforcement-learning-model-mismatch-residual-equality), while the
  [ratio to best approximation](#ex-reinforcement-learning-model-mismatch-ratio) is
  [unbounded](#cor-reinforcement-learning-model-mismatch-amplification). The
  [column condition](#cor-reinforcement-learning-model-mismatch-linear-error) restores
  the explicit model and approximation bound.
- The [loss decomposition](#lem-reinforcement-learning-model-mismatch-split) quantifies the
  missing term in (119)–(120). The [moving-subspace derivative](#thm-reinforcement-learning-model-mismatch-moving)
  works without a feature basis or nonsingular Gram matrix when the required curves are
  differentiable. The [active-row identity](#lem-reinforcement-learning-model-mismatch-active)
  allows ties, and the [mean directions](#thm-reinforcement-learning-model-mismatch-directions)
  allow state-dependent laws and dependent estimates of the error and target derivative.
- The [one-sided velocity theorem](../reinforcement-learning-core/index.md#thm-reinforcement-learning-core-velocity)
  works on convex sets without assuming smooth boundary. The [stationarity test](../reinforcement-learning-core/index.md#thm-reinforcement-learning-core-stationary)
  suffices to separate the printed iterations from **all** equilibria in the examples.
- The [nonlinear example](#ex-reinforcement-learning-model-mismatch-trap-failure) still
  fails after correcting the equations. Its [solution segments](#thm-reinforcement-learning-model-mismatch-trap-escape)
  witness genuine instability, not just failure of local optimality.
- The [nonlinear replacement](#thm-reinforcement-learning-model-mismatch-nonlinear-limit)
  proves tracking and attraction to stationary points by a discrete argument. It gives
  [point convergence on the counterexample](#ex-reinforcement-learning-model-mismatch-trap-limit)
  and identifies [the unstable limit pair](#ex-reinforcement-learning-model-mismatch-trap-pair).
- For affine targets the [joint limit](#thm-reinforcement-learning-model-mismatch-gtd-limit)
  identifies a unique global zero and proves tracking without projecting either parameter.
  The [expanding example](#ex-reinforcement-learning-model-mismatch-gtd-recovery) separates
  this result from ordinary TD. This is a replacement under explicit moment assumptions,
  not a stronger theorem for general nonlinear targets.
:::

**Differences from the paper.** Nonempty compact row sets make attainment explicit. The
finite-dimensional discrepancy can equivalently be supplied through comparison witnesses.
The trajectory game explicitly assumes rectangular true rows and deterministic strategies
with public memory. The stationary Bellman evaluation equals the attained worst-case
expected return. We distinguish its first-action table from the learned proxy table.
Sampled training results use explicit conditional laws, a deterministic start and
deterministic step sequences. Tabular Q-learning and SARSA use either synchronous
updates or a single predictably selected pair with steps indexed by its own visit count.
Stopped TD uses one trajectory for all coordinates or a batch of coordinate-specific
paths. Its weights are chosen before the next transition; stopping may use the current state.
Both linear TD variants use one state-successor pair. The projected value update uses exact weighted
evaluation vectors; the ordinary parameter update uses only the sampled feature and TD error.
The [independent construction](#thm-reinforcement-learning-model-mismatch-product-law)
is one realization, not an independence assumption. For SARSA, deployment means taking
a greedy action without the training coin. The projected nonlinear replacement uses
uniform sample Taylor and Gram bounds and $\sum_n a_n^2/b_n<\infty$. The separate
unprojected linear result needs neither this extra summability nor a compact constraint.

## Coverage

The entry checks the cited Theorem 2.2 for rectangular uncertainty, not arbitrary coupled
matrices or randomized game strategies. It checks Lemma 3.2, synchronous sampled
Theorem 3.3 and the deterministic claims of Remarks 3.4–3.5 with the corrections above.
For Corollary 3.6 and Theorem 3.9 it checks counterexamples and replacement almost-sure
results for fixed exploration, finite forward traces and predictable traces on bounded
stopped paths. The latter freeze the table per episode and require overlap and divergent
effective clocks. The exact geometric counterexample applies to a shared rollout and
synchronous simulations from each state, not sequential updates of just the initial
state. The tabular Q-learning and SARSA extensions cover predictable
one-pair updates with local clocks, including an explicit
exploratory trajectory on a communicating model. They do not address stale tables,
training regret, unbounded stopping times or arbitrary eligibility processes.

Lemma 4.2, Theorem 4.3 and Corollary 4.4 cover deterministic projection for a fixed
policy. The sampled extensions cover the stated value-space update and ordinary
linear TD(0) with fresh conditional pairs, not sampled LSTD, LSPE, a general Markov-chain
sampling theorem or an outer policy-improvement loop. Section 4.2 covers a corrected
directional Lemma 4.5, finite-law mean identities and explicit checks of the printed
formulas. For Theorem 4.6 and Corollary 4.7 it covers right projected velocities,
stationarity and the indicated failures of the printed objectives or updates. The
nonlinear example refutes stable-set and local-minimum attraction even after the
formula repairs, and constructs escaping solutions, not a general ODE existence theorem.
The projected nonlinear result gives almost-sure tracking, stationary-set attraction
and, for finitely many stationary points, point convergence. It does not cover arbitrary
nonsmooth supports. The unprojected linear theorem assumes affine sample errors and
invertible moments. Executable simulators, oracle costs and experiments are outside
this coverage.

## Lean statements

```{literalinclude} ../../lean/Lemmata/RLModelMismatch/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/reinforcement-learning-model-mismatch.md
```

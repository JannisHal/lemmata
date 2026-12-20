---
title: Reinforcement Learning under Model Mismatch [formalization]
numbering:
  headings: false
---

```{include} ../_generated/provenance/reinforcement-learning-model-mismatch.md
```

:::{note}
This entry formalizes results of *Reinforcement Learning under Model Mismatch* by Aurko Roy,
Huan Xu, and Sebastian Pokutta [@roy2017reinforcement]: Lemma 3.2 and the fixed-point part
of Theorem 3.3, the deterministic content of Remarks 3.4–3.5, and the mean of the sampled
Q-update. Result numbers refer to arXiv v2.
:::

:::{admonition} Errata
:class: warning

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
:::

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

## What the simulator update computes in mean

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

These are finite-sum identities and bounds for a supplied table and nominal row law, not a
convergence result for a random sequence of tables.

```{prf:example} A signed proxy with nonzero fixed-point bias
:label: ex-reinforcement-learning-model-mismatch-signed-proxy
:nonumber:

Take two absorbing simulator states, one action, costs $(1,0)$, and discount $1/4$.
Both true offset sets are $\{0\}$. At state zero the proxy also allows offset
$(1/2,-1/2)$, yielding the signed row $(3/2,-1/2)$; at the other state it also uses only
$\{0\}$. The discrepancy is bounded by $1$, so the proxy contracts. The true and proxy
Q-tables are $(4/3,0)$ and $(8/5,0)$, with sup-norm error $4/15$.
```

:::{admonition} Stronger than the paper
:class: tip

- The [one-sided fixed-point comparison](#thm-reinforcement-learning-model-mismatch-order)
  does not need monotonicity of the proxy. This yields a [separate greedy-policy value bound](#thm-reinforcement-learning-model-mismatch-policy-loss)
  with one copy of the sup-norm table error in the numerator.
- The [supersolution comparison](#thm-reinforcement-learning-model-mismatch-sandwich) and
  [loss bound](#thm-reinforcement-learning-model-mismatch-supersolution-loss) remove the
  $1/(1-\vartheta)$ loss for Bellman supersolutions. For the
  [actual proxy-greedy policy](#cor-reinforcement-learning-model-mismatch-actual-policy), the
  relative Q-error coefficient improves by a factor $\vartheta$ over the proxy-table bound.
- The [two-state family](#ex-reinforcement-learning-model-mismatch-nominal) quantifies the true
  policy loss from ignoring uncertainty even when the proxy introduces no mismatch.
:::

**Differences from the paper.** Nonempty compact row sets make attainment explicit. The
finite-dimensional discrepancy can equivalently be supplied through comparison witnesses.
Stationary policy value means the fixed point of the true policy's Bellman map. We distinguish
its first-action table from the learned proxy table.

## Coverage

The entry checks the support calculation and discrepancy of Lemma 3.2, the deterministic
analysis behind Theorem 3.3, the finite-sum mean of its sampled target, and the deterministic
claims of Remarks 3.4–3.5 with the correction above. It does not
formalize the trajectory-based minimax theorem cited in Section 2, the stochastic
approximation convergence of Theorem 3.3, SARSA or TD, or the projected and nonlinear
methods and experiments of Sections 4 and 5. Neither the support functions nor the simulator
are implemented as executable oracles here.

## Lean statements

```{literalinclude} ../../lean/Lemmata/RLModelMismatch/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/reinforcement-learning-model-mismatch.md
```

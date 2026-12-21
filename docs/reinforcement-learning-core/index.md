---
title: "Reinforcement learning: the core"
numbering:
  headings: false
---

```{include} ../_generated/provenance/reinforcement-learning-core.md
```

A table can converge without the greedy actions ever settling down. In a finite discounted
model we can nevertheless prove that **every sufficiently late greedy policy is optimal**.
The guarantee concerns expected cost on new trajectories, not the cost of exploration.
We give two sampled proofs, one updating all state-action pairs and one visiting just one
pair at a time. Both use a common deterministic comparison and a stochastic approximation
argument which does not assume bounded iterates.

Import `Lemmata.RL.Main` and use the namespace `Lemmata.RL`. Start with `MDP` for a
finite model, `Backup` for a more general one-step evaluator, `Process` for an expected
return, `FiniteOracle` for a sampled iteration, or `Weights` for approximation.
For projected two-timescale updates see [`Tracking`](#thm-reinforcement-learning-core-tracking).
The [model mismatch formalization](../reinforcement-learning-model-mismatch/index.md)
uses these same interfaces for uncertain transitions. None of the results here requires
confidence regions or a mismatch parameter.

## Discounted costs and greedy choices

Write $S,A$ for finite sets of states and actions, with $A$ nonempty when taking minima.
An `MDP` supplies costs $c_i$, probability rows $p_i$ indexed by $i=(s,a)$, and discount
$0\le\vartheta<1$. Vectors and tables use the sup norm unless specified otherwise.
For $q:S\times A\to\mathbb R$ put $V_q(s)=\min_a q(s,a)$.
A selector $\pi:S\to A$ is greedy for $q$ when $q(s,\pi(s))=V_q(s)$ everywhere.

```{prf:lemma} Taking action minima
:label: lem-reinforcement-learning-core-minimum
:nonumber:

$\|V_q-V_u\|_\infty\le\|q-u\|_\infty$.
```

```{prf:lemma} Eventual inclusion of the greedy sets
:label: lem-reinforcement-learning-core-greedy-limit
:nonumber:

If tables converge to $u$, then beyond some index every policy greedy for the current
table is greedy for $u$.
```

Indeed, all strict pairwise orderings in the limit eventually hold at once, by finiteness.
A tie in the limit need not hold at any finite time.

The ordinary backup is $R(v)_i=c_i+\vartheta p_i^\top v$. More generally a `Backup` is
any monotone $R$ with $\|R(v)-R(w)\|_\infty\le\vartheta\|v-w\|_\infty$. Write
$Bq=R(V_q)$ and $T_\pi v(s)=R(v)_{s,\pi(s)}$. Monotonicity matters for the order
comparisons, not for the contraction argument.

```{prf:theorem} Contraction for control
:label: thm-reinforcement-learning-core-control
:nonumber:

$B$ is a contraction with modulus $\vartheta$.
```

```{prf:theorem} Contraction for evaluation
:label: thm-reinforcement-learning-core-evaluation
:nonumber:

For every stationary selector $\pi$, $T_\pi$ is a contraction with modulus $\vartheta$.
Write $v_\pi$ for its fixed point.
```

```{prf:theorem} Value iteration on tables
:label: thm-reinforcement-learning-core-iteration
:nonumber:

There is a unique fixed point $Q^*$ of $B$. For every starting table $q$, $B^n q\to Q^*$.
```

```{prf:theorem} Greedy policies of upper solutions
:label: thm-reinforcement-learning-core-sandwich
:nonumber:

Suppose $Bq=q$, $Bu\le u$ and $\pi$ is greedy for $u$. Then
$$
 V_q\le v_\pi\le V_u,\qquad q\le R(v_\pi)\le u.
$$
```

The two inequalities $V_q\le T_\pi V_q$ and $T_\pi V_u\le V_u$ persist under iteration.
Pass to the common limit and then apply $R$.

```{prf:theorem} Stationary selectors
:label: thm-reinforcement-learning-core-optimal
:nonumber:

Greedy selectors of $Q^*$ exist. Every stationary $\pi$ satisfies $V_{Q^*}\le v_\pi$;
equality holds for every greedy selector of $Q^*$.
```

## Trajectories and performance differences

A `Process` starts at $H_0=h$ in a countable discrete information space. At $H_n$ it
reads a fresh observation $j$ with probability $p_{H_n}(j)$ from a finite alphabet and
sets $H_{n+1}=b(H_n,j)$. The information may include the whole past. Draws are realized
on a product space indexed by time and information state; only one row is read per step.
For a potential $v$ write $Pv(h)=\sum_j p_h(j)v(b(h,j))$. Denote the stage cost by $g$.

```{prf:lemma} The row selected by the realized history
:label: lem-reinforcement-learning-core-path
:nonumber:

For bounded $v$, the conditional expectation of $v(H_{n+1})-Pv(H_n)$ given all draws
strictly before step $n$ is zero almost surely.
```

```{prf:theorem} Integrability and expected discounted cost
:label: thm-reinforcement-learning-core-discounted
:nonumber:

If $|g|\le G$, the infinite discounted return is integrable. Its expectation satisfies
$$
 J(h)=\mathbb E_h\!\left[\sum_{n\ge0}\vartheta^n g(H_n)\right]
     =\sum_{n\ge0}\vartheta^n\mathbb E_h[g(H_n)],\qquad
 |J(h)|\le G/(1-\vartheta).
$$
```

```{prf:theorem} Performance difference for a bounded potential
:label: thm-reinforcement-learning-core-performance
:nonumber:

For bounded $g,v$,
$$
 J(h)-v(h)=\lim_{N\to\infty}\sum_{n=0}^{N-1}\vartheta^n
 \mathbb E_h\!\left[g(H_n)+\vartheta Pv(H_n)-v(H_n)\right].
$$
```

The centered term has expectation zero even though the row is selected by the history.
The remaining potential differences telescope, leaving a terminal term bounded by
$\vartheta^N\|v\|_\infty$.

```{prf:corollary} Comparing the whole return
:label: cor-reinforcement-learning-core-payoff-order
:nonumber:

Under the same boundedness hypotheses, $g+\vartheta Pv\le v$ implies $J\le v$.
Reversing the one-step inequality gives $v\le J$.
```

For the ordinary model, choose $H_n$ to be the state, $b(s,j)=j$, the row of $(s,\pi(s))$,
and stage cost $c_{s,\pi(s)}$. Write $J_\pi$ for the resulting return.

```{prf:theorem} The cost of following a policy
:label: thm-reinforcement-learning-core-evaluation-return
:nonumber:

$J_\pi=v_\pi$ as functions of the initial state.
```

```{prf:theorem} Simultaneous attainment
:label: thm-reinforcement-learning-core-optimal-return
:nonumber:

If $\pi$ is greedy for $Q^*$, $J_\pi=V_{Q^*}$ and $J_\pi\le J_\sigma$ for every stationary
selector $\sigma$, simultaneously from all starts.
```

## Q-learning from observations

In round $n$ the current table and any selected row are known at $\mathcal F_n$.
For `RowSampling`, the next observations $X_{n,i}$ are known by $\mathcal F_{n+1}$ and
$\Pr(X_{n,i}=j\mid\mathcal F_n)=p_i(j)$. For `VisitSampling` just one index $I_n$ is
chosen measurably at $\mathcal F_n$, and one observation $X_n$ with conditional law
$p_{I_n}$ is revealed by $\mathcal F_{n+1}$. These are conditional statements, not claims
about one-time marginals. Write **Robbins–Monro steps** for a deterministic sequence
$a_n\ge0$ with $\sum_n a_n=\infty$ and $\sum_n a_n^2<\infty$.

```{prf:lemma} The one-sample target
:label: lem-reinforcement-learning-core-target
:nonumber:

Let $Y_i(q,j)=c_i+\vartheta V_q(j)$. Then $\sum_j p_i(j)Y_i(q,j)=(Bq)_i$.
```

```{prf:theorem} Synchronous Q-learning
:label: thm-reinforcement-learning-core-synchronous
:nonumber:

At every pair $i$ let $q_{n+1,i}=(1-a_n)q_{n,i}+a_nY_i(q_n,X_{n,i})$. Under
`RowSampling` and Robbins–Monro steps, from any deterministic table, almost surely
$q_n\to Q^*$ and eventually every greedy selector $\pi$ of $q_n$ satisfies
$J_\pi=V_{Q^*}\le J_\sigma$ for every stationary $\sigma$.
```

```{prf:lemma} One-pair Q-learning
:label: lem-reinforcement-learning-core-update
:nonumber:

Write $N_n(i)$ for the number of visits to $i$ strictly before round $n$. Starting at
$q_0$, the selected-pair recursion leaves $i\ne I_n$ unchanged. At $i=I_n$ it gives
$$
 q_{n+1,i}=(1-b)q_{n,i}+b Y_i(q_n,X_n),\qquad b=a_{i,N_n(i)}.
$$
```

```{prf:theorem} Asynchronous Q-learning
:label: thm-reinforcement-learning-core-asynchronous
:nonumber:

Under `VisitSampling`, suppose each row has its own Robbins–Monro sequence and is
visited infinitely often almost surely. Starting from any deterministic table, almost
surely $q_n\to Q^*$ and eventually **every** greedy policy of $q_n$ achieves the
optimal expected cost $V_{Q^*}$ against all stationary selectors.
```

Neither schedule needs a unique minimizing action. The one-pair guarantee imposes no
uniform lower bound on visiting frequencies. It does require a local clock: a global
harmonic step sequence can spend only a finite amount on a sparse subsequence.

## A finite stochastic approximation argument

The following results do not require a decision process. For a finite set of rows and
a finite observation alphabet, a `FiniteOracle` has target $Y_i(q,j)$, row means
$F_i(q)=\sum_j p_i(j)Y_i(q,j)$, and centered growth bound
$|Y_i(q,j)-F_i(q)|\le L(1+\|q\|_\infty)$. For Q-learning, $F=B$ and the next lemma
allows $L=2\vartheta$.

```{prf:lemma} Centering a single observation
:label: lem-reinforcement-learning-core-centered
:nonumber:

For a probability row $p$, $|v(j)-p^\top v|\le 2\|v\|_\infty$ for every $j$.
```

```{prf:theorem} Realizing the sampling law
:label: thm-reinforcement-learning-core-product-law
:nonumber:

For any given finite observation laws $p_i$, take the product probability measure over
all time-coordinate pairs $(n,i)$ and let $\mathcal F_n$ reveal precisely the draws before
$n$. The coordinate observations are independent and satisfy `RowSampling`.
```

For synchronous updates use the same relaxation as above, now for an arbitrary oracle.
For a candidate limit $v$ put $e_n=q_n-v$ and $B_n=\max(1+\|v\|,\max_{t\le n}\|e_t\|)$.
This scale is used only in the proof.

```{prf:lemma} Adaptation and integrability of the run
:label: lem-reinforcement-learning-core-history
:nonumber:

For each finite $n$, any real statistic of $(q_n,B_n)$ is $\mathcal F_n$-measurable and
integrable. It factors through the finite set of length-$n$ observation histories.
```

```{prf:lemma} Convergence of a centered series
:label: lem-reinforcement-learning-core-series
:nonumber:

Suppose $z_n$ is real, $\mathcal F_{n+1}$-measurable and conditionally centered given
$\mathcal F_n$. If $|z_n|\le c_n$ with $\sum_n c_n^2<\infty$, then $\sum_n z_n$ converges
almost surely.
```

```{prf:theorem} Pathwise convergence with normalized noise
:label: thm-reinforcement-learning-core-normalized
:nonumber:

In a real normed space, suppose $m_n$ converges, $B_n>0$,
$B_{n+1}=\max(B_n,\|e_{n+1}\|)$ and
$$
 e_{n+1}=(1-a_n)e_n+a_n w_n+B_n(m_{n+1}-m_n),\qquad \|w_n\|\le k\|e_n\|,
$$
where $0\le k<1$. If $0\le a_n\le1$ and $\sum_n a_n=\infty$, then $e_n\to0$.
```

Normalize each centered increment by $B_n$. Its absolute value is at most $2La_n$,
so the partial sums $m_n$ converge almost surely in each coordinate. In the normalized
recursion add the tail $\lim m-m_n$ to cancel the disturbance. Contraction makes the
normalized error vanish. A strict increase in $B_n$ would give normalized error of norm
one, so the scale eventually stops increasing.

```{prf:theorem} Almost-sure convergence of a finite sampled contraction
:label: thm-reinforcement-learning-core-oracle
:nonumber:

Under the conditional row laws, Robbins–Monro steps and centered growth bound, suppose
$\|F(q)-v\|_\infty\le k\|q-v\|_\infty$ for all $q$, with $0\le k<1$. Then
$q_n\to v$ almost surely from any deterministic initial table.
```

```{prf:theorem} Changing the norm of contraction
:label: thm-reinforcement-learning-core-equivalent
:nonumber:

With the same sampling, steps and growth hypotheses, it suffices to have
$\|L(F(q)-v)\|\le k\|L(q-v)\|$ for all $q$, where $L$ is a continuous linear
isomorphism with continuous inverse. The iterates still converge to $v$ almost surely.
```

### Local clocks and adaptive feedback

Write $d_{n,i}=\mathbf1_{I_n=i}a_{i,N_n(i)}$ for the actual step. Choose $I_n$ before
revealing the current observation.

```{prf:lemma} Selecting a row before seeing its draw
:label: lem-reinforcement-learning-core-selected
:nonumber:

Given `RowSampling` and such a choice $I_n$, the selected observation $X_{n,I_n}$
satisfies `VisitSampling`. No independence between rows is necessary.
```

```{prf:lemma} A feedback process on product draws
:label: lem-reinforcement-learning-core-feedback
:nonumber:

Starting from any fixed row and table, read the current row's product draw, update that
entry with its local step and choose the next row by any fixed function of the pre-update
table, row and draw. This process satisfies `VisitSampling` for the filtration of past draws.
```

```{prf:lemma} Local step sums
:label: lem-reinforcement-learning-core-visit-sum
:nonumber:

For every path, every $n,i$ and every $f$ with $f(0)=0$,
$$
 \sum_{t<n}f(d_{t,i})=\sum_{m<N_n(i)} f(a_{i,m}).
$$
```

```{prf:lemma} A bound on the realized sum of squares
:label: lem-reinforcement-learning-core-square-series
:nonumber:

For real $\mathcal F_{n+1}$-measurable increments $z_n$ centered given $\mathcal F_n$,
suppose $\sum_{t<n} z_t^2\le C$ for every $n$ on every path, with deterministic $C$.
Then $\sum_n z_n$ converges almost surely.
```

For the latter result the cross terms vanish by conditional centering. The variance of
the partial sum is therefore bounded by $C$, and martingale convergence applies. This
argument allows the first large step at a row to occur arbitrarily late.

```{prf:theorem} Pathwise contraction with separate clocks
:label: thm-reinforcement-learning-core-async-noise
:nonumber:

For finite tables suppose $0\le d_{n,i}\le1$, $\sum_n d_{n,i}=\infty$ for every $i$,
$m_n$ converges, $B_0>0$, $B_0\ge\|e_0\|_\infty$ and
$B_{n+1}=\max(B_n,\|e_{n+1}\|_\infty)$. If $0\le k<1$,
$\|w_n\|_\infty\le k\|e_n\|_\infty$ and
$$
 e_{n+1,i}=(1-d_{n,i})e_{n,i}+d_{n,i}w_{n,i}+B_n(m_{n+1,i}-m_{n,i}),
$$
then $e_n\to0$.
```

```{prf:theorem} Almost-sure convergence under predictable visits
:label: thm-reinforcement-learning-core-visit-oracle
:nonumber:

Use the finite targets, row means $F$ and centered growth bound from the
[synchronous result](#thm-reinforcement-learning-core-oracle). At each step
update only $I_n$, relaxing toward its sampled target by its local step. Assume
`VisitSampling`, local Robbins–Monro steps and $N_n(i)\to\infty$ almost surely for each
row. If $\|F(q)-v\|_\infty\le k\|q-v\|_\infty$ for all $q$ and $0\le k<1$, then
$q_n\to v$ almost surely from any deterministic starting table.
```

Use the clock identity first with $f(x)=x$ and then with $f(x)=x^2$. The first supplies
divergent cumulative steps, the second the uniform bound on the realized sum of squares.
One finite prefix suffices to discard all steps greater than one on any fully recurrent path.

```{prf:lemma} Observations at recurrent rows
:label: lem-reinforcement-learning-core-recurrent
:nonumber:

Under `VisitSampling`, if $p_i(j)>0$, then almost surely on paths visiting $i$ infinitely
often, the event $I_n=i, X_n=j$ occurs infinitely often.
```

### Adaptive observations and effective step sizes

A whole episode can update several coordinates by different amounts. Allow a recursion
with internal state $s_n$, fixed initial state and update $s_{n+1}=T_n(s_n,j_n)$.
The state may store the entire history. The observation $j_n$ is known at time $n+1$;
its finite conditional law at time $n$ is $p_n(s_n)$, not necessarily constant. The
table $x_n=u(s_n)$ is the part of the state whose convergence we want.

```{prf:theorem} Adaptive contraction without division by the effective mass
:label: thm-reinforcement-learning-core-adaptive
:nonumber:

Use a Robbins–Monro clock $a$ and assume $x_{n+1,i}=x_{n,i}+a_n g_{n,i}(s_n,j_n)$.
For every $n,s,i,j$, with $x=u(s)$, assume $|g_{n,i}(s,j)|\le L(1+\|x\|_\infty)$.
Suppose there are $0\le k<1$, a common target $v$, and masses
$0\le D_{n,i}(s)\le B$ such that
$$
 \left|D_{n,i}(s)(x_i-v_i)+\sum_j p_n(s)_j g_{n,i}(s,j)\right|
 \le D_{n,i}(s) k\|x-v\|_\infty.
$$
If almost surely $\sum_n a_n D_{n,i}(s_n)=\infty$ for every coordinate, then
$x_n\to v$ almost surely.
```

The mass can vanish and need not be bounded below on positive steps. Center the
**unscaled** increment $g$ first. After normalizing by the running error scale,
the noise is bounded by $4La_n$ even if the mass is tiny. Only the mean is rewritten
as a relaxation with step $a_nD_{n,i}$, taking zero input when the mass vanishes.
The [separate clocks theorem](#thm-reinforcement-learning-core-async-noise) now applies
after a finite prefix. In [stopped TD](../reinforcement-learning-model-mismatch/index.md#thm-reinforcement-learning-model-mismatch-episode-limit)
the effective mass counts expected fresh eligibility, not the whole trace.

### Invariant affine subspaces

```{prf:lemma} A contractive auxiliary step
:label: lem-reinforcement-learning-core-drift-step
:nonumber:

For $m>0$ and real $L$ one can choose $\eta>0$ and $0\le q<1$ so that
$\langle h,y\rangle\le-m\|h\|^2$ and $\|y\|\le L\|h\|$ imply
$\|h+\eta y\|\le q\|h\|$.
```

```{prf:theorem} Sampled drift on an invariant affine space
:label: thm-reinforcement-learning-core-affine
:nonumber:

In finite-dimensional $H$, let $x_0\in v+U$ be deterministic, $U$ a linear subspace,
and $x_{n+1}=x_n+a_nY(x_n,Z_n)$. Let the observations have a fixed conditional law on
a finite set given the past, revealed by the next step. Suppose $Y(x,z)\in U$ and its
mean $f(x)$ satisfies the two drift inequalities above on $v+U$. If
$\|Y(x,z)-f(x)\|\le C(1+\|x-v\|)$ for all $x,z$, then with Robbins–Monro steps
$x_n\to v$ almost surely.
```

The inequalities are applied with $h=x-v$ and $y=f(x)$. The auxiliary step is used to
build a contraction in the proof; it does not cap the training steps.

## Weighted value approximation

A `Weights` object supplies just $\xi_i>0$ with $\sum_i\xi_i=1$. No auxiliary Markov
chain is needed. Write $\langle x,y\rangle_\xi=\sum_i\xi_i x_i y_i$ and
$\xi_{\min}=\min_i\xi_i$ for nonempty $S$. Let $\Pi$ denote weighted orthogonal
projection onto a linear subspace $K$.

```{prf:lemma} Weighted coordinates
:label: lem-reinforcement-learning-core-norm
:nonumber:

Scaling coordinate $i$ by $\sqrt{\xi_i}$ gives a Euclidean representation of the norm:
$\|x\|_\xi^2=\sum_i\xi_i x_i^2$.
```

```{prf:lemma} Signed pairing in the weighted norm
:label: lem-reinforcement-learning-core-pairing
:nonumber:

$|u^\top v|\le (\|u\|_\xi/\xi_{\min})\|v\|_\xi$ for any two real vectors.
```

```{prf:lemma} Nonexpansive projection
:label: lem-reinforcement-learning-core-nonexpansive
:nonumber:

$\|\Pi v-\Pi w\|_\xi\le\|v-w\|_\xi$.
```

```{prf:lemma} Orthogonal decomposition
:label: lem-reinforcement-learning-core-split
:nonumber:

For arbitrary $v,t$, including $v\notin K$,
$$
 \|v-\Pi t\|_\xi^2=\|\Pi(t-v)\|_\xi^2+\|v-\Pi v\|_\xi^2.
$$
```

Put $g_i=\Pi(e_i/\xi_i)$ for the coordinate vector $e_i$.

```{prf:lemma} Representing state evaluation
:label: lem-reinforcement-learning-core-impulse
:nonumber:

$g_i\in K$ and $\langle g_i,x\rangle_\xi=x_i$ for every $x\in K$.
```

```{prf:theorem} Contraction only where values are representable
:label: thm-reinforcement-learning-core-restricted
:nonumber:

Suppose $F$ maps all inputs into $K$ and $\|Fx-Fy\|_\xi\le k\|x-y\|_\xi$ for
$x,y\in K$ with $0\le k<1$. Then $F$ has a unique fixed point $u\in K$, and
$F^n x\to u$ from every starting input.
```

Apply the contraction theorem to $F\circ\Pi$. After one ordinary step, all inputs
already lie in $K$ and projection changes nothing.

```{prf:theorem} Comparing with an arbitrary value vector
:label: thm-reinforcement-learning-core-residual
:nonumber:

Under the same assumptions, for $z=\Pi v$ and $s=\|Fz-z\|_\xi$,
$$
 \|u-v\|_\xi^2\le\|v-z\|_\xi^2+\left(\frac{s}{1-k}\right)^2.
$$
```

This controls the error by a residual **on** the feature range. It does not by itself
bound the ratio to best approximation.

```{prf:theorem} Choosing parameters with redundant features
:label: thm-reinforcement-learning-core-representative
:nonumber:

For $(\Phi\theta)_i=\langle\phi_i,\theta\rangle$ in finite-dimensional real parameter
space and $u\in\operatorname{range}\Phi$, there is a representative $v$ with $\Phi v=u$ and
$\theta_0-v\perp\ker\Phi$. For every $w$ with $\Phi w=u$,
$\|\theta_0-w\|^2=\|\theta_0-v\|^2+\|v-w\|^2$.
```

### Moving feature spaces

Use Euclidean coordinates, after the square-root scaling if necessary. Let $B$ be the
feature map, $P$ the orthogonal projection onto its range and $R$ the residual vector.

```{prf:theorem} The moment formula represents the projected residual
:label: thm-reinforcement-learning-core-moment
:nonumber:

In finite-dimensional real inner product spaces, if $W=B^*B$ is invertible, put
$w=W^{-1}B^*R$. Then $Ww=B^*R$, $PR=Bw$, and
$J=\|PR\|^2=\langle B^*R,w\rangle$.
```

```{prf:theorem} Moving subspaces without a feature basis
:label: thm-reinforcement-learning-core-moving
:nonumber:

Let $P_s$ project onto a varying subspace $K_s$ in a finite-dimensional real inner product
space. Suppose $R(s)$, $P_s R(s)$ and a curve $g(s)\in K_s$ are differentiable at $t$,
with $g(t)=P_t R(t)$. Then, evaluating the right side at $t$,
$$
 \frac{d}{ds}\|P_sR(s)\|^2\bigg|_{s=t}
 = 2\big(\langle R',g\rangle+\langle R-g,g'\rangle\big).
$$
```

```{prf:theorem} Differentiating a full-rank fit
:label: thm-reinforcement-learning-core-feature
:nonumber:

Along a parameter line, assume $R(s)$ and $B(s)$ are differentiable at $t$ and
$B(s)^*B(s)$ is invertible in a neighborhood of $t$. The derivative formula above holds
for $K_s=\operatorname{range} B(s)$ and $g(s)=B(s)w$, keeping
$w=(B(t)^*B(t))^{-1}B(t)^*R(t)$ **fixed** while differentiating.
```

Differentiate the orthogonality identity $\langle R-PR,g\rangle=0$. When the features are
gradients, their variation contributes a Hessian term. Differentiability of a nonlinear
target is a separate hypothesis.

## Projected directions and step scales

For a convex feasible set $C$ in a real Hilbert space, a nearest-point map $\Gamma$ and
$x\in C$, let $T_C(x)$ be the closure of directions $w$ for which $x+hw\in C$ for all
sufficiently small $h>0$.

```{prf:theorem} The right projected velocity
:label: thm-reinforcement-learning-core-velocity
:nonumber:

There is a nearest point $w$ to $v$ in $T_C(x)$ and
$$
 \lim_{h\downarrow0}\frac{\Gamma(x+hv)-x}{h}=w.
$$
```

```{prf:theorem} The stationarity test
:label: thm-reinforcement-learning-core-stationary
:nonumber:

The right projected velocity vanishes if and only if $\langle v,y-x\rangle\le0$ for every
$y\in C$.
```

The relevant set is the feasible cone, not just the tangent space to a boundary. This
one-sided result does not require the projected field to be continuous.

```{prf:lemma} Two step sequences
:label: lem-reinforcement-learning-core-powers
:nonumber:

For $1/2<r<1$, $a_n=1/(n+1)$ and $b_n=1/(n+1)^r$ both satisfy the Robbins–Monro
conditions, $b_n>0$, and $a_n/b_n\to0$.
```

## Coupled stochastic updates

A changing fast target needs a second error coordinate. We first give a scalar energy
argument that handles both coordinates without assuming boundedness. A `SampleRun` is a
deterministic initial state followed by $x_{n+1}=T_n(x_n,j_n)$. The observation has
fixed conditional law $p$ on a finite alphabet given the past, and is known at the next
step. The internal state can belong to any set. Write $\bar f_n(x)=\sum_j p_j f_n(x,j)$.

```{prf:lemma} Descent with convergent cumulative perturbations
:label: lem-reinforcement-learning-core-descent
:nonumber:

Let $x_n,z_n$ be nonnegative real numbers and $y_n$ a convergent sequence. If eventually
$x_{n+1}+z_n\le x_n+y_{n+1}-y_n$, then $x_n$ converges and $\sum_n z_n<\infty$.
```

Indeed, $x_n-y_n$ is eventually decreasing and bounded below; its decrease pays for $z_n$.

```{prf:lemma} Centering a finite recursion
:label: lem-reinforcement-learning-core-noise
:nonumber:

If $|f_n(x,j)|\le d_n$ for all states and observations and $\sum_n d_n^2<\infty$, then
$\sum_n(f_n(x_n,j_n)-\bar f_n(x_n))$ converges almost surely.
```

```{prf:theorem} A one-sided energy estimate
:label: thm-reinforcement-learning-core-energy
:nonumber:

Suppose $V,\ell_n\ge0$, $\sum_n|c_n|<\infty$, $\sum_n d_n^2<\infty$ and
$|G_n(x,j)|\le d_n(1+V(x))$. Suppose eventually for every $x,j$,
$$
 V(T_n(x,j))\le V(x)+G_n(x,j)+c_n(1+V(x)),\qquad
 \bar G_n(x)\le-\ell_n(x).
$$
Then almost surely $V(x_n)$ converges to a finite limit and $\sum_n\ell_n(x_n)<\infty$.
```

Apply the centering lemma with $f=G/(1+V)$. The inequality $\log t\le t-1$ gives the
descent estimate for $\log(1+V)$ with decrement $\ell_n/(1+V)$. Only **after** proving
that $V(x_n)$ converges do we remove that denominator.

```{prf:theorem} Two clocks and a moving fast fit
:label: thm-reinforcement-learning-core-coupled
:nonumber:

Let $x=(u,e)$ be two errors in a real inner product space, and $V=\|u\|^2+\|e\|^2$.
Both $a,b$ are Robbins–Monro sequences with $b_n>0$ and $a_n/b_n\to0$. Use the same
observation in
$$
 u^+=u+a_nG,\qquad e^+=e+a_nR+b_nY.
$$
For some $C\ge0,m>0$ assume $\|G\|^2+\|R\|^2+\|Y\|^2\le C(1+V)$ and
$$
 \langle u,\bar G\rangle+\langle e,\bar R\rangle\le -m\|u\|^2+C\|e\|^2,
 \qquad \langle e,\bar Y\rangle\le-m\|e\|^2.
$$
Then almost surely $u_n\to0$ and $e_n\to0$.
```

The first-order contribution to the change in $V$ is eventually at most $-ma_nV$
in conditional mean: $a_n(C+m)\le mb_n$ absorbs the adverse tracking term. The
remaining cost is at most $2C(a_n^2+b_n^2)(1+V)$. Thus $V$ converges and
$\sum_n a_n V_n<\infty$, forcing the limit to vanish. The
[linear GTD2 and TDC application](../reinforcement-learning-model-mismatch/index.md#thm-reinforcement-learning-model-mismatch-gtd-limit)
uses $e=w-w^*(\theta)$, so $R$ accounts for the change in the fitted weight.

## Projected slow steps with an unprojected fast weight

The previous argument needs negative drift towards a specified slow solution. What if
there are several stationary points, possibly including local maxima? Consider
$$
 \theta^+=\Gamma(\theta+a_n G(\theta,w,j)),\qquad
 w^+=w+b_n Y(\theta,w,j),
$$
with the **same** observation in both updates. Only $\theta$ is constrained. We prove
that $w$ tracks a moving fit and $\theta$ approaches a stationary set. The proof uses
the discrete updates, not an assumption about the behavior of a limiting flow.

### Boundedness before localization

```{prf:theorem} Drift outside a bounded level
:label: thm-reinforcement-learning-core-outer-drift
:nonumber:

In a `SampleRun` with a Robbins–Monro clock $b$, suppose $V\ge0$ and
$$
 V(x^+)\le V(x)+b_n G(x,j)+B b_n^2(1+V(x)),\quad |G(x,j)|\le B(1+V(x)).
$$
If $\bar G(x)\le0$ whenever $V(x)\ge R$, almost surely $\sup_n V(x_n)<\infty$.
The hypotheses need hold only in a region containing all runs.
```

Normalize by $1+V$ again. Above $R$, the logarithm minus a convergent perturbation
cannot increase. From below $R$, even a single upward jump is bounded uniformly. This
proves boundedness without a deterministic bound shared by all trajectories.

```{prf:theorem} Descent within a region
:label: thm-reinforcement-learning-core-local-descent
:nonumber:

Let $V,L\ge0$. In a region $S$, assume $G$ is uniformly bounded and
$$
 V(x^+)+a_n L(x)\le V(x)+a_n(G(x,j)-\bar G(x))+c_n(x).
$$
For a Robbins–Monro sequence $a$, almost surely on paths confined to $S$ with
$\sum_n |c_n(x_n)|<\infty$, the energy converges and $\sum_n a_nL(x_n)<\infty$.
```

For the noise proof set $G$ to zero outside $S$, leaving the recursion untouched. This
does not condition the samples on a future event. We can now use a countable family of
regions $\|w\|^2\le N$ and choose $N$ separately on each bounded path.

### Comparing with a nearby regularized solution

A `ProjectedLoss` consists of a continuous nonnegative objective $J$ on a nonempty
compact convex set $C$ in a real inner product space, a nearest-point map $\Gamma$,
a field $f$ and $L\ge0$ satisfying
$$
 |J(y)-J(x)+2\langle f(x),y-x\rangle|\le L\|y-x\|^2 \quad (x,y\in C).
$$
Thus $f$ plays the role of the negative half-gradient. Put $\rho=L+2$ and let $z(x)$
be a minimizer of $J(u)+\rho\|u-x\|^2$ over $C$, with minimum value $E(x)$. This
auxiliary minimization occurs only in the proof. Write
$S=\{x\in C:\langle f(x),y-x\rangle\le0\text{ for every }y\in C\}$.

```{prf:lemma} Displacement detects stationarity
:label: lem-reinforcement-learning-core-prox-zero
:nonumber:

For $x\in C$, $z(x)=x$ if and only if $x\in S$.
```

```{prf:lemma} Descent pairing
:label: lem-reinforcement-learning-core-prox-slope
:nonumber:

For $x\in C$, $\langle x-z(x),f(x)\rangle\le-\|x-z(x)\|^2$.
```

```{prf:lemma} Envelope change after projection
:label: lem-reinforcement-learning-core-envelope
:nonumber:

For every direction $g$ and real step $a$,
$$
 E(\Gamma(x+ag))\le E(x)+2\rho a\langle x-z(x),g\rangle+\rho a^2\|g\|^2.
$$
```

Use the old minimizer as a competitor after the step. Projection cannot increase the
distance to this feasible point. This keeps the leading term linear in the sample;
there is no interchange of projection and expectation.

```{prf:theorem} From summable displacements to attraction
:label: thm-reinforcement-learning-core-approach
:nonumber:

Let $x_n\in C$, $a$ be a Robbins–Monro clock and $\|x_{n+1}-x_n\|\le B a_n$.
If $\sum_n a_n\|x_n-z(x_n)\|^2<\infty$, then for each $\varepsilon>0$ every
sufficiently late $x_n$ lies within $\varepsilon$ of some point of $S$.
```

Compactness implies that small displacement forces proximity to $S$: a limiting
pair with vanishing displacement solves the same minimization with center equal to
minimizer. Starting at any late time, the distance traveled before the next small
displacement is bounded by the remaining weighted sum divided by a fixed threshold,
times $B$. This excludes excursions between good subsequences.

### The joint conclusion

Write $w^*(\theta)$ for the fit and $e=w-w^*(\theta)$. The `Tracking` assumptions
on $C$ are a bounded Lipschitz fit, $\|Y\|\le B(1+\|w\|)$ and, for $m>0$,
$$
 \langle e,\bar Y\rangle\le-m\|e\|^2.
$$
On every bounded weight ball there must be a uniform $K$ with
$\|G\|\le K$ and $\|\bar G-f(\theta)\|\le K\|e\|$. In particular $G$ may grow
quadratically with the unprojected weight.

```{prf:lemma} Tracking cost for power steps
:label: lem-reinforcement-learning-core-charge
:nonumber:

For $a_n=1/(n+1)$ and $b_n=1/(n+1)^r$ with $r<1$, $\sum_n a_n^2/b_n<\infty$.
```

```{prf:theorem} Almost-sure tracking and attraction to stationary points
:label: thm-reinforcement-learning-core-tracking
:nonumber:

Under `Tracking`, take a deterministic start in $C\times H$, the finite conditional
sampling law above and two Robbins–Monro clocks with $b_n>0$, $a_n/b_n\to0$ and
$\sum_n a_n^2/b_n<\infty$. Almost surely
$$
 w_n-w^*(\theta_n)\longrightarrow0,\qquad
 \sum_n b_n\|e_n\|^2<\infty,\qquad \operatorname{dist}(\theta_n,S)\longrightarrow0.
$$
```

First use exterior drift for $\|w\|^2$. The fit is bounded, so the negative quadratic
drift dominates the linear growth of the correction from $e$ to $w$. On each bounded
region the change in the fit is $O(a_n)$. In the expansion of $\|e^+\|^2$, pay for its
cross term with $m b_n\|e\|^2$ and a multiple of $a_n^2/b_n$. Local descent gives
convergence of $\|e_n\|^2$ and finite accumulated tracking cost, hence zero limit.

For $E(\theta_n)$ the conditional bias contributes at most
$\rho a_n(\|\theta-z(\theta)\|^2+K^2\|e\|^2)$. The first term consumes only half
the descent; the second is summable because eventually $a_n\le b_n$. The resulting
summable displacements give attraction as above.

```{prf:corollary} Finitely many stationary points
:label: cor-reinforcement-learning-core-point-limit
:nonumber:

If in addition $S$ is finite, almost surely there is a $z\in S$ such that
$(\theta_n,w_n)\to(z,w^*(z))$.
```

Vanishing jumps prevent switching between separated neighborhoods of a finite set.

```{prf:theorem} The convex case
:label: thm-reinforcement-learning-core-convex-min
:nonumber:

For convex $J$ on $C$, membership in $S$ is equivalent to minimizing $J$ over $C$.
```

The [nonlinear gradient TD application](../reinforcement-learning-model-mismatch/index.md#thm-reinforcement-learning-model-mismatch-nonlinear-limit)
derives the fit, quadratic model and drift estimates from the sample coefficients.
Its [unstable limit](../reinforcement-learning-model-mismatch/index.md#ex-reinforcement-learning-model-mismatch-trap-pair)
shows why stationarity cannot generally be replaced by local optimality.

## Randomized policies and occupancy measures

A **randomized stationary policy** chooses at each state $s$ an action from a probability row
$\pi(s,\cdot)$ on $A$. Its transition rows are $P_\pi(s,s')=\sum_a\pi(s,a)\,p_{s,a}(s')$, and
the occupancy measure of a start row $\rho$ counts discounted visits. Sutton, McAllester,
Singh and Mansour [@sutton1999policy] and Kakade and Langford [@kakade2002approximately]
introduced the identities of this section.

```{prf:definition} Randomized policy
:label: def-reinforcement-learning-core-randomized-policy
:nonumber:

A table $\pi:S\to A\to\mathbb R$ is a *policy* if $\pi(s,\cdot)$ is a probability row for every
state $s$.
```

```{prf:definition} Policy evaluation
:label: def-reinforcement-learning-core-policy-evaluation
:nonumber:

$T_\pi v(s)=\sum_a\pi(s,a)\,R(v)_{s,a}$, with the ordinary backup $R$.
```

```{prf:definition} Value of a policy
:label: def-reinforcement-learning-core-policy-value
:nonumber:

For a policy $\pi$, $V^\pi$ is the fixed point of the contraction $T_\pi$.
```

```{prf:definition} Action values
:label: def-reinforcement-learning-core-policy-q
:nonumber:

$Q^\pi=R(V^\pi)$, that is $Q^\pi(s,a)=c_{s,a}+\vartheta\,p_{s,a}^\top V^\pi$.
```

```{prf:definition} Advantage
:label: def-reinforcement-learning-core-advantage
:nonumber:

$A^\pi(s,a)=Q^\pi(s,a)-V^\pi(s)$. For a policy, $\sum_a\pi(s,a)A^\pi(s,a)=0$.
```

```{prf:definition} Expected cost
:label: def-reinforcement-learning-core-expected-cost
:nonumber:

$J_\rho(\pi)=\langle\rho,V^\pi\rangle$ for a start row $\rho$.
```

```{prf:definition} Occupancy measure
:label: def-reinforcement-learning-core-occupancy
:nonumber:

$D^\pi_\rho(s)=\sum_{t\ge0}\vartheta^t(\rho P_\pi^t)(s)$.
```

```{prf:lemma} The occupancy equation
:label: lem-reinforcement-learning-core-occupancy-equation
:nonumber:

For a policy $\pi$ and a probability row $\rho$,
$D^\pi_\rho(s')=\rho(s')+\vartheta\sum_sD^\pi_\rho(s)P_\pi(s,s')$.
```

```{prf:lemma} The mass of the occupancy measure
:label: lem-reinforcement-learning-core-occupancy-mass
:nonumber:

For a policy $\pi$ and a probability row $\rho$, $\sum_sD^\pi_\rho(s)=1/(1-\vartheta)$.
```

```{prf:theorem} Performance difference for policies
:label: thm-reinforcement-learning-core-policy-performance-difference
:nonumber:

For a policy $\pi'$, any table $\pi$ and a probability row $\rho$,
$$
 J_\rho(\pi')-J_\rho(\pi)=\sum_sD^{\pi'}_\rho(s)\sum_a\pi'(s,a)A^\pi(s,a).
$$
```

The difference $V^{\pi'}-V^\pi$ satisfies $w=\vartheta P_{\pi'}w+\sum_a\pi'(\cdot,a)A^\pi(\cdot,a)$,
and $\sum_sD^{\pi'}_\rho(s)(\vartheta P_{\pi'}w-w)(s)=-\langle\rho,w\rangle$ by telescoping. No
property of $\pi$ is used.

```{prf:definition} Optimal values
:label: def-reinforcement-learning-core-optimal-values
:nonumber:

$V^\ast=V_{Q^\ast}$, where $Q^\ast$ is the optimal table.
```

```{prf:proposition} Optimal values bound every policy
:label: prop-reinforcement-learning-core-optimal-bound
:nonumber:

For every policy $\pi$, $V^\ast\le V^\pi$.
```

```{prf:proposition} An optimal policy
:label: prop-reinforcement-learning-core-optimal-policy
:nonumber:

Some policy has the value $V^\ast$: a deterministic policy that is greedy for $Q^\ast$, read
as a randomized policy.
```

```{prf:definition} Optimal expected cost
:label: def-reinforcement-learning-core-optimal-cost
:nonumber:

$J^\ast_\rho=\langle\rho,V^\ast\rangle$.
```

## The policy gradient theorem

Write $\nabla J_\mu(\pi)(s,a)=D^\pi_\mu(s)\,Q^\pi(s,a)$. This is the gradient of $J_\mu$ in
the policy itself, the direct parametrization.

```{prf:definition} Policy gradient
:label: def-reinforcement-learning-core-policy-gradient
:nonumber:

$\nabla J_\mu(\pi)(s,a)=D^\pi_\mu(s)\,Q^\pi(s,a)$.
```

```{prf:lemma} The first-order remainder
:label: lem-reinforcement-learning-core-first-order
:nonumber:

For policies $\pi,\pi'$ and a probability row $\mu$,
$$
 J_\mu(\pi')-J_\mu(\pi)-\langle\nabla J_\mu(\pi),\pi'-\pi\rangle
 =\sum_s\big(D^{\pi'}_\mu(s)-D^\pi_\mu(s)\big)\sum_a(\pi'-\pi)(s,a)\,Q^\pi(s,a).
$$
```

```{prf:lemma} The occupancy measure is Lipschitz in the policy
:label: lem-reinforcement-learning-core-occupancy-lipschitz
:nonumber:

If $\sum_a|\pi'(s,a)-\pi(s,a)|\le\delta$ at every state, then
$\sum_s|D^{\pi'}_\mu(s)-D^\pi_\mu(s)|\le\vartheta\delta/(1-\vartheta)^2$.
```

```{prf:proposition} Smoothness
:label: prop-reinforcement-learning-core-smoothness
:nonumber:

For policies $\pi,\pi'$ and a probability row $\mu$,
$$
 \big|J_\mu(\pi')-J_\mu(\pi)-\langle\nabla J_\mu(\pi),\pi'-\pi\rangle\big|
 \le\frac{\vartheta\,|A|\,\|c\|_\infty}{(1-\vartheta)^3}\,\|\pi'-\pi\|_2^2 .
$$
So $J_\mu$ is $L$-smooth on the policies with $L=2\vartheta|A|\|c\|_\infty/(1-\vartheta)^3$.
```

The remainder of the first lemma is at most the change of the occupancy measure times
$\delta\,\|Q^\pi\|_\infty\le\delta\,\|c\|_\infty/(1-\vartheta)$, and Cauchy–Schwarz gives
$\delta^2\le|A|\,\|\pi'-\pi\|_2^2$. No second derivative is needed.

```{prf:theorem} The policy gradient theorem
:label: thm-reinforcement-learning-core-policy-gradient
:nonumber:

Let $\theta\mapsto\pi_\theta$ be a family of policies on a normed space whose coordinates
$\theta\mapsto\pi_\theta(s,a)$ are differentiable at $\theta_0$ with derivatives
$d\pi(s,a)$. Then $\theta\mapsto J_\mu(\pi_\theta)$ is differentiable at $\theta_0$ with derivative
$\sum_{s,a}D^{\pi_{\theta_0}}_\mu(s)\,Q^{\pi_{\theta_0}}(s,a)\,d\pi(s,a)$.
```

```{prf:definition} Softmax policy
:label: def-reinforcement-learning-core-softmax
:nonumber:

$\pi_\theta(s,a)=e^{\theta(s,a)}/\sum_be^{\theta(s,b)}$ for logits $\theta:S\to A\to\mathbb R$.
```

```{prf:definition} Coordinate functionals
:label: def-reinforcement-learning-core-coordinate
:nonumber:

$e_{s,a}(\theta)=\theta(s,a)$, a continuous linear functional on tables.
```

```{prf:lemma} The derivative of the softmax policy
:label: lem-reinforcement-learning-core-softmax-derivative
:nonumber:

The coordinate $\theta\mapsto\pi_\theta(s,a)$ has the derivative
$\pi_\theta(s,a)\big(e_{s,a}-\sum_b\pi_\theta(s,b)\,e_{s,b}\big)$.
```

```{prf:corollary} The softmax policy gradient
:label: cor-reinforcement-learning-core-softmax-gradient
:nonumber:

In the logits, $J_\mu(\pi_\theta)$ has the gradient
$\partial J_\mu/\partial\theta(s,a)=D^{\pi_\theta}_\mu(s)\,\pi_\theta(s,a)\,A^{\pi_\theta}(s,a)$.
```

## Convergence of policy gradient methods

The expected cost is not convex in the policy, but it is gradient dominated
[@agarwal2021theory]. Fix an optimal policy $\pi^\ast$ and a start row $\mu$ with
$D^{\pi^\ast}_\rho\le\kappa\mu$.

```{prf:theorem} Gradient domination
:label: thm-reinforcement-learning-core-gradient-domination
:nonumber:

For every policy $\pi$ and probability rows $\mu,\rho$,
$$
 J_\rho(\pi)-J^\ast_\rho\le\kappa\sum_sD^\pi_\mu(s)\Big(V^\pi(s)-\min_aQ^\pi(s,a)\Big).
$$
```

```{prf:lemma} The Frank–Wolfe gap at a greedy policy
:label: lem-reinforcement-learning-core-greedy-gap
:nonumber:

If the deterministic policy $\sigma$ is greedy for $Q^\pi$, then
$\langle\nabla J_\mu(\pi),\pi-\sigma\rangle=\sum_sD^\pi_\mu(s)\big(V^\pi(s)-\min_aQ^\pi(s,a)\big)$.
```

The right side of gradient domination is therefore the gradient pairing with a greedy
deterministic policy, a Frank–Wolfe gap of $J_\mu$.

```{prf:corollary} Stationary policies are optimal
:label: cor-reinforcement-learning-core-stationary-optimal
:nonumber:

If $\mu$ has full support and $\langle\nabla J_\mu(\pi),u-\pi\rangle\ge0$ for every policy
$u$, then $V^\pi=V^\ast$.
```

```{prf:definition} Projected policy gradient run
:label: def-reinforcement-learning-core-projected-pg-run
:nonumber:

Policies $\pi_t$ in which every $\pi_{t+1}$ is a Euclidean projection of
$\pi_t-\eta\nabla J_\mu(\pi_t)$ onto the policies.
```

```{prf:theorem} Projected policy gradient descent
:label: thm-reinforcement-learning-core-projected-pg
:nonumber:

Let $L\ge2\vartheta|A|\|c\|_\infty/(1-\vartheta)^3$, $L\gt0$, and run projected policy gradient
descent with step $1/L$ from $\mu$. For every $T\ge1$ there is $t\lt T$ with
$$
 J_\rho(\pi_t)-J^\ast_\rho\le\kappa\Big(\frac{\sqrt{|A|}\,\|c\|_\infty}{(1-\vartheta)^2}
   +L\sqrt{2|S|}\Big)\sqrt{\frac{2\,(J_\mu(\pi_0)-J^\ast_\mu)}{LT}} .
$$
```

Each step decreases $J_\mu$ by at least $\tfrac L2\|\pi_{t+1}-\pi_t\|_2^2$. A short step bounds
the Frank–Wolfe gap by the variational inequality of the projection, the gradient norm
$\sqrt{|A|}\|c\|_\infty/(1-\vartheta)^2$ and the diameter $\sqrt{2|S|}$ of the policies.

The natural policy gradient method [@kakade2001natural] in the softmax parametrization is the
multiplicative weights update below, written for costs.

```{prf:definition} Kullback–Leibler divergence
:label: def-reinforcement-learning-core-kl
:nonumber:

$\mathrm{KL}(p\,\|\,q)=\sum_ap(a)\log(p(a)/q(a))$.
```

```{prf:lemma} Gibbs' inequality
:label: lem-reinforcement-learning-core-gibbs
:nonumber:

$\mathrm{KL}(p\,\|\,q)\ge0$ for a probability row $p$ and a positive probability row $q$.
```

```{prf:definition} Natural policy gradient step
:label: def-reinforcement-learning-core-npg-step
:nonumber:

$\pi'(s,a)=\pi(s,a)\,e^{-\eta A^\pi(s,a)}/Z(s)$ with
$Z(s)=\sum_b\pi(s,b)\,e^{-\eta A^\pi(s,b)}$.
```

```{prf:theorem} The natural policy gradient method
:label: thm-reinforcement-learning-core-npg
:nonumber:

Let $\eta\gt0$, let $\pi_0$ be a positive policy and $\pi_{t+1}$ the natural policy gradient
step from $\pi_t$. For every probability row $\rho$ and $T\ge1$,
$$
 J_\rho(\pi_T)-J^\ast_\rho\le\frac{\sum_sD^{\pi^\ast}_\rho(s)\,\mathrm{KL}(\pi^\ast(s)\,\|\,\pi_0(s))}{\eta T}
   +\frac{2\,\|c\|_\infty}{(1-\vartheta)^2T}.
$$
The costs $J_\nu(\pi_t)$ decrease in $t$ for every start row $\nu$.
```

```{prf:corollary} From the uniform policy
:label: cor-reinforcement-learning-core-npg-uniform
:nonumber:

From $\pi_0(s,a)=1/|A|$,
$J_\rho(\pi_T)-J^\ast_\rho\le\dfrac{\log|A|}{\eta(1-\vartheta)T}+\dfrac{2\|c\|_\infty}{(1-\vartheta)^2T}$,
independent of the number of states.
```

The proof follows [@agarwal2021theory]. By Jensen's inequality $Z\ge1$. The performance
difference lemma at the next policy, with Gibbs' inequality, gives the monotone
improvement. At the optimal policy, $\sum_a\pi^\ast(s,a)A^{\pi_t}(s,a)$ telescopes in the
divergences $\mathrm{KL}(\pi^\ast(s)\,\|\,\pi_t(s))$, up to $\log Z_t(s)/\eta$. These terms are
paid for by the decrease of $J_\nu$ for $\nu=(1-\vartheta)D^{\pi^\ast}_\rho$.

In practice the advantages are estimated. The same step with an arbitrary table $q$ in place
of $A^\pi$ is a multiplicative weights update.

```{prf:definition} The normalizer of the multiplicative weights step
:label: def-reinforcement-learning-core-mw-norm
:nonumber:

$Z_q(s)=\sum_b\pi(s,b)\,e^{-\eta q(s,b)}$.
```

```{prf:definition} The multiplicative weights step
:label: def-reinforcement-learning-core-mw-step
:nonumber:

$\pi'(s,a)=\pi(s,a)\,e^{-\eta q(s,a)}/Z_q(s)$ for a table $q$.
```

```{prf:lemma} Functions of the state do not change the step
:label: lem-reinforcement-learning-core-mw-shift
:nonumber:

For every $b:S\to\mathbb R$, the tables $q$ and $q(s,a)-b(s)$ give the same step.
```

```{prf:theorem} Natural policy gradient with inexact advantages
:label: thm-reinforcement-learning-core-inexact-npg
:nonumber:

Let $\eta\gt0$, let $\pi_0$ be a positive policy and $\pi_{t+1}$ the step from $\pi_t$ with a
table $q_t$ such that $|q_t(s,a)-A^{\pi_t}(s,a)|\le\varepsilon$ for all $(s,a)$. For every
probability row $\rho$ and $T\ge1$,
$$
 \frac1T\sum_{t\lt T}\big(J_\rho(\pi_t)-J^\ast_\rho\big)\le
 \frac{\sum_sD^{\pi^\ast}_\rho(s)\,\mathrm{KL}(\pi^\ast(s)\,\|\,\pi_0(s))}{\eta T}
   +\frac{2\,\|c\|_\infty}{(1-\vartheta)^2T}+\frac{2\varepsilon}{(1-\vartheta)^2}.
$$
```

```{prf:corollary} Inexact action values from the uniform policy
:label: cor-reinforcement-learning-core-inexact-npg-q
:nonumber:

If instead $|\hat Q_t(s,a)-Q^{\pi_t}(s,a)|\le\varepsilon$, the steps use the tables $\hat Q_t$ and
$\pi_0(s,a)=1/|A|$, then the average gap over the first $T$ policies is at most
$\dfrac{\log|A|}{\eta(1-\vartheta)T}+\dfrac{2\|c\|_\infty}{(1-\vartheta)^2T}+\dfrac{2\varepsilon}{(1-\vartheta)^2}$.
```

Each use of the performance difference lemma in the exact proof loses $\varepsilon$ per
state. Jensen's inequality gives only $\log Z_t\ge-\eta\varepsilon$, so a step may increase the
cost, by at most $2\varepsilon/(1-\vartheta)$; therefore the bound is for the average and not
for the last policy. An error in $\hat Q_t$ is the same error in $\hat Q_t-V^{\pi_t}$, which gives
the same step.

## Sampled policy gradients

The gradient $D^\pi_\mu(s)\,Q^\pi(s,a)$ can be sampled from a simulator. Draw a state $s$ from
the normalized occupancy measure $(1-\vartheta)D^\pi_\mu$, an action $a$ uniformly, a successor
$s_1$ from $p_{s,a}$, a state $s_2$ from $(1-\vartheta)D^\pi_{\delta_{s_1}}$ and an action $a_2$
from $\pi(s_2,\cdot)$. A state with the law $(1-\vartheta)D^\pi_\rho$ is the state of the chain at
an independent geometric time, so two trajectories of random length produce one observation.
Its law depends on the current policy. The update is a projected stochastic gradient step in the
Euclidean space of tables.

```{prf:definition} Tables as vectors
:label: def-reinforcement-learning-core-policy-vectors
:nonumber:

Tables $S\to A\to\mathbb R$ are points of the Euclidean space $\mathbb R^{S\times A}$.
```

```{prf:definition} The table of a vector
:label: def-reinforcement-learning-core-table-of-vector
:nonumber:

$\operatorname{tab}(x)(s,a)=x_{(s,a)}$.
```

```{prf:definition} The vector of a table
:label: def-reinforcement-learning-core-vector-of-table
:nonumber:

$\operatorname{vec}(\pi)_{(s,a)}=\pi(s,a)$.
```

```{prf:definition} The policy set
:label: def-reinforcement-learning-core-policy-set
:nonumber:

The vectors whose table is a policy, a compact convex set.
```

```{prf:definition} Projection onto the policies
:label: def-reinforcement-learning-core-policy-projection
:nonumber:

A chosen nearest-point map $\Gamma$ onto the policy set.
```

```{prf:lemma} The projection is a nearest-point map
:label: lem-reinforcement-learning-core-policy-projection
:nonumber:

$\Gamma(u)$ is a policy and $\|u-\Gamma(u)\|\le\|u-z\|$ for every policy $z$.
```

```{prf:definition} Point masses
:label: def-reinforcement-learning-core-point-mass
:nonumber:

$\delta_s(s')=1$ if $s'=s$ and $0$ otherwise.
```

```{prf:lemma} The occupancy measure at a geometric time
:label: lem-reinforcement-learning-core-geometric-time
:nonumber:

$(1-\vartheta)D^\pi_\rho(s)=\sum_{t\ge0}(1-\vartheta)\vartheta^t(\rho P_\pi^t)(s)$.
```

```{prf:lemma} Values from occupancy measures
:label: lem-reinforcement-learning-core-value-occupancy
:nonumber:

For a policy $\pi$, $V^\pi(s_1)=\sum_sD^\pi_{\delta_{s_1}}(s)\sum_a\pi(s,a)\,c_{s,a}$.
```

```{prf:definition} The continuation law
:label: def-reinforcement-learning-core-continuation-law
:nonumber:

$k^\pi_{s,a}(s_1,s_2,a_2)=p_{s,a}(s_1)\,(1-\vartheta)D^\pi_{\delta_{s_1}}(s_2)\,\pi(s_2,a_2)$.
```

```{prf:definition} The sampling law
:label: def-reinforcement-learning-core-sampling-law
:nonumber:

$P^\pi_\mu(s,a,s_1,s_2,a_2)=(1-\vartheta)D^\pi_\mu(s)\,\dfrac1{|A|}\,k^\pi_{s,a}(s_1,s_2,a_2)$.
```

```{prf:definition} The sampled return
:label: def-reinforcement-learning-core-sampled-return
:nonumber:

$\hat q=c_{s,a}+\dfrac{\vartheta}{1-\vartheta}\,c_{s_2,a_2}$.
```

```{prf:definition} The sampled direction
:label: def-reinforcement-learning-core-sampled-direction
:nonumber:

$g=-\dfrac{|A|}{1-\vartheta}\,\hat q\;e_{(s,a)}$, with the unit vector $e_{(s,a)}$.
```

```{prf:lemma} The sampling law is a probability row
:label: lem-reinforcement-learning-core-sampling-law
:nonumber:

For a policy $\pi$ and a probability row $\mu$, $P^\pi_\mu$ is a probability row on
$S\times A\times S\times S\times A$.
```

```{prf:lemma} The sampled direction is bounded
:label: lem-reinforcement-learning-core-sample-bound
:nonumber:

$\|g\|\le|A|\,\|c\|_\infty/(1-\vartheta)^2$.
```

```{prf:lemma} The sampled direction is unbiased
:label: lem-reinforcement-learning-core-unbiased-sample
:nonumber:

For a policy $\pi$, $\sum_jP^\pi_\mu(j)\,g(j)=-\nabla J_\mu(\pi)$.
```

Given $(s,a)$, the continuation has total mass one, and its expected cost
$\sum k^\pi_{s,a}\,c_{s_2,a_2}$ is $(1-\vartheta)\,p_{s,a}^\top V^\pi$ by the previous lemma.
Hence the conditional mean of $\hat q$ is $Q^\pi(s,a)$.

The convergence argument holds for every `ProjectedLoss`; the policy gradient objective is
one instance.

```{prf:theorem} Projected stochastic gradient descent with adaptive sampling
:label: thm-reinforcement-learning-core-sampled-approach
:nonumber:

Let $a$ be a Robbins–Monro clock and $x_{n+1}=\Gamma(x_n+a_nG(x_n,j_n))$ with $x_0\in C$. The
finite observation $j_n$ has the conditional law $p_n(x_n,\cdot)$ given the past, a probability
row whenever $x_n\in C$. Suppose $\|G\|\le B$ on $C$ and $\sum_jp_n(x,j)\,G(x,j)=2f(x)$ for
$x\in C$. Then almost surely, for every $\varepsilon>0$, every sufficiently late $x_n$ lies within
$\varepsilon$ of some point of $S$.
```

Apply the envelope estimate with the sampled direction. Its centered part has the bound
$8\rho RBa_n$, where $R$ bounds the norms on $C$, so its series converges almost surely. Its
mean is at most $-4\rho a_n\|x_n-z(x_n)\|^2$ by the descent pairing. The descent lemma gives
$\sum_na_n\|x_n-z(x_n)\|^2<\infty$, and attraction follows.

```{prf:theorem} Sampled policy gradient descent
:label: thm-reinforcement-learning-core-sampled-pg
:nonumber:

Let $\mu$ be a probability row with $\mu(s)\gt0$ for every state and $a$ a Robbins–Monro clock.
Start from a policy and update $\pi_{n+1}=\Gamma(\pi_n+a_n\,g(j_n))$, where $j_n$ has the
conditional law $P^{\pi_n}_\mu$ given the past. Then almost surely $V^{\pi_n}\to V^\ast$.
```

The expected cost $J_\mu-J^\ast_\mu$ is a `ProjectedLoss` on the policy set, with the field
$-\tfrac12\nabla J_\mu$ and the smoothness constant $\vartheta|A|\|c\|_\infty/(1-\vartheta)^3$.
Stationary points are optimal because $\mu$ has full support. Near an optimal policy the
smoothness bound controls $V^{\pi_n}$. Hence $J_\rho(\pi_n)\to J^\ast_\rho$ for every start
distribution $\rho$.

## Coverage

These are mathematical models, not executable simulators. The stochastic approximation
results are almost-sure limit statements without finite-time bounds; the policy gradient
results give finite-time rates for exact gradients. The table theorems use conditional observations;
the weighted estimates do not assume those observations arise from a stationary path.
The projected two-timescale theorem uses compact slow constraints and an extra
summability condition. It does not assert existence of solutions to a projected
differential equation or attraction to stable equilibria. The projected policy gradient
method uses exact gradients and exact projections, and the projections and minimizers are
hypotheses on the given points. The natural policy gradient method also allows advantages or
action values with a uniform error. Sampled policy gradients are covered for one estimator, built from a
finite observation whose conditional law is assumed. Its realization by trajectories of
geometric length is described but not formalized, and the sampled method has no rate.

## Lean statements

```{literalinclude} ../../lean/Lemmata/RL/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/reinforcement-learning-core.md
```

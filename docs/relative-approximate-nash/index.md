---
title: The Complexity of Relative Approximate Nash Equilibria
numbering:
  headings: false
---

```{include} ../_generated/provenance/relative-approximate-nash.md
```

:::{note}
This entry formalizes the empirical list bound of Main Theorem 1, the support bounds
of Main Theorems 2 and 3, and the reservation lemma (Lemma 3.1). Numbers refer to the
forthcoming manuscript *The Complexity of Relative Approximate Nash Equilibria*.
:::

An *additive* $\varepsilon$-approximate Nash equilibrium lets each player gain at most
$\varepsilon$ by deviating. A *relative* one limits the gain to an $\varepsilon$
fraction of the player's best-response payoff $V_i$. This remains meaningful even
when payoffs are small and is invariant under positive rescaling of each player's payoffs.

The *support* of a mixed strategy is the set of actions it plays with positive probability.
For payoffs in $[0,1]$, sampling an exact equilibrium gives small supports for additive
approximation [@lipton2003playing]. How large must the supports be for relative
approximation? @babichenko2016almost posed this question for positive bimatrix games.
The bounds below allow zero payoffs as well.

Consider a two-player game with nonnegative payoffs and $n\ge1$ actions per player.
The table concerns relative $\varepsilon$-approximate equilibria for $0<\varepsilon<1/3$.
Here $m$ is a positive integer.

| Which equilibria? | Support of each player |
|---|---|
| In every game, some equilibrium | At most $m+1$ if $m\ge 2^{34}\dfrac{\ln(1+n\varepsilon^3)}{\varepsilon^3}$ |
| In some win–lose game, every equilibrium | At least $\dfrac{\ln(1+n\varepsilon^3)}{921600\,\varepsilon^3}$ |

The extra action in the upper bound lets a player reserve probability for an outcome
that benefits the opponent. In the lower bound the same game forces **both players**
to use at least the stated number of actions.

```{prf:definition} Relative approximate equilibrium
:label: def-relative-approximate-nash

Let $u_i(x)$ be player $i$'s expected payoff when the players draw independently at $x$.
Write $V_i(x)=\max_a u_i(a,x_{-i})$ for the best-response payoff. For nonnegative
payoffs a profile $x$ of mixed strategies is a relative
$\varepsilon$-approximate Nash equilibrium if $(1-\varepsilon)\,u_i(a,x_{-i})\le u_i(x)$ for
every player $i$ and every action $a$ of $i$.
```

For $0\le\varepsilon\le1$ this means that every player's regret is at most $\varepsilon V_i(x)$.
For payoffs in $[0,1]$ this also implies the additive guarantee. The converse can fail.
A player earning zero when their best response pays $1/n$ meets the additive bound
$1/n$ and fails every relative bound below one.

## Main results

```{prf:theorem} Two players, upper bound
:label: thm-relative-approximate-nash-two-upper

Consider a bimatrix game with nonnegative payoffs and at most $n$ actions per player.
Let $0<\varepsilon\le1$.
For every positive integer $m$ satisfying
$2^{34}\ln(1+n\varepsilon^3)\le m\varepsilon^3$,
there is a relative $\varepsilon$-approximate Nash equilibrium in which
each player uses at most $m+1$ actions.
```

```{prf:theorem} Two players, lower bound
:label: thm-relative-approximate-nash-two-lower

Let $n\ge1$, $\varepsilon,\delta\ge0$, $\varepsilon+\delta>0$ and $3\varepsilon+4\delta<1$.
Put $u=\max\{(\varepsilon+\delta)^3,(\varepsilon+\delta)\delta\}$.
There is an $n\times n$ game with payoffs in $\{0,1\}$ and at most one winner per outcome
such that in every profile satisfying
$V_i(x)-u_i(x)\le\varepsilon V_i(x)+\delta$ for both players,
**each** player uses at least $\ln(1+nu)/(921600\,u)$ actions.
```

Setting $\delta=0$ gives the two-player lower bound in the table.
For $n\ge2$, Corollary C.3 covers two further ranges.

- If $1/3\le\varepsilon<1/2$, some game forces the **larger** support to be at least
  $\ln(1+n\varepsilon^3)/(864\,\varepsilon^3)$ in every relative equilibrium.
- If $1/2\le\varepsilon<1$, every game admits a relative equilibrium with one player
  using a single action and the other using at most two. Some games rule out both
  players using a single action.

```{prf:theorem} More players, upper bound
:label: thm-relative-approximate-nash-multi-upper

Let $k\ge2$ players have nonnegative payoffs and at most $n$ actions each. Let $0<\varepsilon\le1$.
Put $u=\varepsilon^{k+1}/(8k^2(4(k-1))^{k-1})$.
For every positive integer $m$ with $2^{34}\ln(1+knu)\le mu$,
there is a relative $\varepsilon$-approximate Nash equilibrium in which each player
uses at most $m+k-1$ actions.
```

```{prf:theorem} More players, lower bound
:label: thm-relative-approximate-nash-multi-lower

Let $k\ge3$, $n\ge1$ and $0<\varepsilon<1/3$. Put
$d_*=\max\{1/\varepsilon,\min\{\varepsilon^{-(k-1)},\log_2(2n)\}\}$ and
$u=\varepsilon^2/d_*$.
There is a $k$-player game with $n$ actions per player and payoffs in $[0,1]$
in which two specified players each use at least $\ln(1+nu)/(c\,u)$ actions
in every relative $\varepsilon$-approximate Nash equilibrium.
Here $c=2^{42}$ if $\varepsilon<1/4096$ and $c=921600\cdot4096^{k-2}$ otherwise.
```

The number of labels in the lower-bound construction depends on how many actions
the extra players have available. If $\log_2(2n)\ge\varepsilon^{-(k-1)}$, the formula
gives $u=\varepsilon^{k+1}$. If $\log_2(2n)\le 1/\varepsilon$, it gives
$u=\varepsilon^3$.

```{prf:theorem} Empirical strategies
:label: thm-relative-approximate-nash-lists

For $k\ge2$ players with nonnegative payoffs, at most $n$ actions each and
$0<\varepsilon<1$, if a positive integer $T$ satisfies
$64\ln(4k(n+1))\le T\varepsilon^2(\varepsilon/(2(k-1)))^{k-1}$ then
there are $T$ pure profiles whose empirical marginals, played independently, form a relative
$\varepsilon$-approximate Nash equilibrium.
```

Players may repeat actions in their lists. Each player draws an independent uniform
index and plays their own action at that index. Using the same index for all players
would generally correlate their play.

## How the proofs work

### Why reserve probability?

```{prf:lemma} Reservation
:label: lem-relative-approximate-nash-reserve

Fix nonnegative payoffs, a mixed profile $b$ and $0\le t\le1$. There is a
mixed profile $p$ such that, for $x=(1-t)p+tb$, every action used by $p_i$ is
a best response to $x_{-i}$. Then $x$ is a relative $t$-approximate Nash equilibrium.
```

In the manuscript's Lemma 3.1, player $i$'s payoff is computed by independently replacing
each opponent $j$'s action with a draw from $b_j$ with probability $t$. Kakutani's
theorem gives an equilibrium $p$ of this auxiliary game. Player $i$ faces $x_{-i}$, so
the free part contributes $(1-t)V_i(x)$ and the reserve contributes a nonnegative amount.

Scale each nonzero payoff table to have maximum one. Choose a maximizing outcome $a^i$
for each player $i$. Player $j$ splits the reserve equally among $a^i_j$ for $i\ne j$.
Independence gives probability at least $v=\left(\frac{t}{k-1}\right)^{k-1}$ that all
opponents play their parts of $a^i$. Thus $V_i(x)\ge v$ for each nonzero table.

### Short lists and small supports

**Product sampling (Lemma 3.4).** Take $t=\varepsilon/2$ and draw $T$ actions
independently from each $x_i$. The $T^k$ combinations in the product of empirical
distributions share many draws. Give each list an independent uniform cyclic shift and
pair entries by position. For any fixed shifts, the $T$ resulting profiles are independent.
Averaging over the shifts recovers the product average. Jensen's inequality transfers
the exponential moment bound to this average.

A payoff in $[0,1]$ has variance at most its mean. For each player we track the actual
payoff and the payoff from every pure deviation. The list-length condition makes the
probability of an error greater than $\varepsilon V_i(x)/4$ at most
$1/(2k(n+1))$ for each of these quantities. There are at most $k(n+1)$ of them,
so with positive probability all estimates hold together. The two errors in the
regret comparison use the half of the error budget left by reservation.
The factor $\varepsilon^2 v$ in the bound on $T$ combines the required accuracy
with the payoff guarantee from the reserve.

**Sparsification (Lemmas 4.2 and A.1).** To bound the number of distinct actions,
we can adjust their weights. Change one free strategy $p_j$ at a time. Each opponent's
pure deviation payoff is linear in $p_j$. With $s$ positive weights, leave those above
$4/s$ fixed. If the total mass is at most two, at least half the weights are available
to change.

A partial colouring [@lovett2015constructive] makes some of these weights zero and
doubles others. Each step leaves at most $15s/16$ positive weights. We control the
change in every deviation payoff and in the total mass, then normalize at the end.
The surviving actions were all best responses before these changes. Restoring the
reserve adds at most $k-1$ actions per player. The direct two-player proof uses
$t=\varepsilon/2$ and the general relative proof uses $t=\varepsilon/4$.

### Forcing large supports

**The cycle (Lemmas B.1, C.1 and C.2).** Take $L\ge2$ labels arranged on a cycle,
with $0<\varepsilon L\le1/32$. Each player chooses a label and one of $2h$ local
actions, where $h\ge1$. Matching labels lead to a binary game. Player two also wins if player
one's label immediately follows theirs.

At a match the players share one unit. Adding their regrets cancels this transfer.
If a label carries at least a quarter of player one's peak probability, its successor
must meet the same threshold. Starting at a heaviest label gives this bound everywhere.

Let $G_g$ be the sum of the two regrets within label $g$. Either player can optimize
all local actions without changing label probabilities. Lemma C.1 turns these deviations
into $\sum_g G_g\le(10/3)\varepsilon L$. Set $b=10\varepsilon$. A skew-symmetric sign
matrix makes $G_g\ge5\varepsilon$ whenever either local support has at most
$\ln(1+hb^2)/(64b^2)$ actions. At most $2L/3$ labels can incur that much regret.
At the remaining labels both supports exceed this threshold. Actions at different
labels are distinct, so the support counts add.

**Guards and monitors (Lemmas D.1–D.3).** Players one and two play a local game when
they meet at an unmarked label. Player two can instead guard a label and earn a
reward for an unmarked match with player one. This deters concentration.
Each of the $k-2$ extra players is a monitor paid for being first to mark a guard match.

Write $\Gamma$ for the probability of guarding and $M_j$ for the probability of a
guard match missed by the first $j$ monitors. Monitor $j$ earns $M_{j-1}-M_j$ in
expectation. For $1\le j\le k-2$, this monitor could mark every label that player
one chooses with probability above $6\cdot4^{k-2-j}/L$. Comparing with this deviation gives

$$
M_j\le\varepsilon M_{j-1}+\frac{6\cdot4^{k-2-j}}{L}\,\Gamma.
$$

For $0<\varepsilon<1/4096$, $L\ge128$ and $L\varepsilon^{k-1}\le1$, iterating the
inequality and considering deviations to guarding give $\Gamma\le5\varepsilon$.
Player two thus spends at least $1-5\varepsilon$ of their probability on regular play.

Each of the first two players can copy the other's conditional distribution over
regular labels and optimize locally. Player two keeps the same guard probabilities.
Weighting the first comparison by $1-\Gamma$ and adding the second cancels the
payments for open labels and guards. This limits how much probability either player
can put on labels with sparse local play. With $h$ local actions per label, each of
the two players needs at least $L/2048$ times the local support threshold above,
now with $b=4096\varepsilon$.

The last monitor may mark any set of at most $\lfloor L/6\rfloor$ labels. Could a shorter
list of sets work? Lemma 6.1 gives a limit for this strategy. Suppose each set in a
family $\mathcal F$ contains at most $L/4$ labels. Suppose that for every pair of label
distributions, some set makes the probability of an independent match outside it at most
$D/L$. Then $2^{\lfloor L/(4D)\rfloor}\le\lvert\mathcal F\rvert^2$ for $1\le D\le L/4$.

## Formalization

:::{note}
**Conventions in Lean.**

- *Support budgets.* The integer $m$ in the two upper bounds is called `k`
  in `TwoPlayerUpper` and `K` in `MultiUpper`. In the text $k$ counts players.
- *The condition.* A relative equilibrium is checked against every pure deviation,
  $(1-\varepsilon)\,u_i(a,x_{-i})\le u_i(x)$. Since $1-\varepsilon\ge0$, this is the
  condition with the best-response payoff $V_i$.
- *Payoff arrays.* In the two-player statements the first argument of each payoff array is the
  action of the player who receives the payoff, so player two's array is transposed relative to
  the bimatrix convention.
- *Two-player lower bound.* It is stated with relative error $\varepsilon$ and additive error
  $\delta$ together, as in Theorem 4.1. Setting $\delta=0$ gives Main Theorem 2 for
  $\varepsilon<1/3$. The range $1/3\le\varepsilon<1/2$ is Corollary C.3.
- *More players.* In the lower bound the player set is `Role s` with $k=s+2$, and the two
  designated players are `none` and `some none`.
- *Existence of equilibria.* Kakutani's theorem is proved in `FixedPoint/`, adapted under its
  MIT license from [harfe's formalization](https://github.com/harfe/fixed-point-theorems-lean4).
:::

## Coverage

The seven statements shown here are the equilibrium definition, the upper and lower
support bounds for two and for more players, the empirical list bound and the
reservation lemma. The multiplayer lower bound uses real payoffs in $[0,1]$.

The accompanying Lean files also prove the payoff-floor bounds (Theorem 4.1),
lower bounds on list length (Corollary 1.2), the large-error results (Corollary C.3)
and the counting inequality for monitors (Lemma 6.1).

## The formal statements at a glance

```{literalinclude} ../../lean/Lemmata/RelativeNash/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/relative-approximate-nash.md
```

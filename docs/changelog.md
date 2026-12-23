---
numbering:
  headings: false
title: Changelog
---

What changed in the archive that a reader should know about: new entries, corrections to
published entries, and changes to what "checked" means. Routine edits are not listed; every
entry shows its own last change and links to the exact commit.

Newest first. Add an item in the same pull request as the change it describes.

## 2026-12-23

- **New entry:** [Logarithmic oracle complexity for convex minimization with linear oracles](logarithmic-linear-oracle-complexity/index.md).
  Two algorithms return certified feasible solutions for nonsmooth convex minimization
  with logarithmic dependence on the requested accuracy. One uses first-order access
  on an enclosing ball; the other makes only feasible first-order queries.

## 2026-12-22

- **New entry:** [Inapproximability of metric and graphic TSP: exponential LP and SDP lower bounds](tsp-formulation-bounds/index.md).
  Common LP and real SDP lower bounds reach $1.022088$ for symmetric metrics,
  $1.008994$ for sparse binary metrics and $1.015855$ and $1.010570$ for full
  distances in bridgeless subcubic and cubic graphs. Separate bounds apply to
  every common distance cap of at least two. A diamond reduction compares
  subcubic and cubic graphic tours.

## 2026-12-21

- [Reinforcement learning: the core](reinforcement-learning-core/index.md) now covers the
  natural policy gradient method with estimated advantages or action values. With a uniform
  error $\varepsilon$ the average gap over $T$ steps is at most the exact bound plus
  $2\varepsilon/(1-\vartheta)^2$, where $\vartheta$ is the discount. A single step may increase
  the cost, so the bound is for the average and not for the last policy.

- Three gaps closed in the Riemannian entries.
  [Accelerated Riemannian optimization: handling constraints with a prox to bound geometric penalties [formalization]](riemannian-acceleration-prox/index.md)
  now checks Remark 19: star convexity and star smoothness at the projection suffice for the warm start,
  and the printed upper bound with $d(x,p)$ is refuted by a convex quadratic on $[0,1]$.
  [Strong convexity of sets in Riemannian manifolds [formalization]](strongly-convex-sets-riemannian/index.md)
  now proves that oracle answers, minimizers and Frank–Wolfe runs exist on compact sets with
  continuous logarithms, so Theorem 7.1 applies there without these hypotheses.
  [Riemannian optimization: the core](riemannian-optimization-core/index.md) now points to the
  entries that prove the comparison inequalities for spheres, and existence and minimax
  results on compact sets.

- [Reinforcement learning: the core](reinforcement-learning-core/index.md) now also covers
  sampled policy gradients. One observation is drawn from occupancy measures of the current
  policy and gives an unbiased, bounded estimate of the policy gradient. With Robbins–Monro
  steps, projected stochastic policy gradient descent converges almost surely to the
  optimal values. The convergence argument holds for every compact constrained objective
  with a quadratic model and adaptive finite sampling.

- [Reinforcement learning: the core](reinforcement-learning-core/index.md) now covers
  policy gradients. For randomized policies it proves the performance difference lemma
  and the policy gradient theorem for every differentiable parametrization, with the
  softmax gradient $D^\pi(s)\pi(s,a)A^\pi(s,a)$. The expected cost is smooth with an
  explicit constant and gradient dominated, so stationary policies are optimal. Projected
  policy gradient descent reaches $\varepsilon$-optimal policies at the rate $O(1/\sqrt T)$, and
  the natural policy gradient method at the dimension-free rate $O(\log|A|/T)$.

- [Strong convexity of sets in Riemannian manifolds [formalization]](strongly-convex-sets-riemannian/index.md)
  now covers Theorem 9.1 in all cases. On the sphere this includes the degenerate case where $v$ is
  a multiple of $\log_x x_0$, where the minimum lies on the line through $x$ and $x_0$. In
  hyperbolic space it covers the exit time from a ball in closed form,
  $\log((c + \sqrt{c^2 + b^2 - a^2})/(a - b))$, and the reduction of the oracle to a plane.

- [Convergence and trade-offs in Riemannian gradient descent and Riemannian proximal point [formalization]](riemannian-gd-proximal-point/index.md)
  now covers Lemma 10 and Proposition 31 in every curvature. Both are false as printed. A
  continuous function on $\mathbb{R} \times [0, 1]$ with a unique maximizer refutes the
  generalized Danskin theorem without convexity. On a cap of the sphere, the Moreau envelope of
  a short arc has no gradient at a point with two projections. In their place, Danskin's theorem
  holds with uniform first-order expansions. The gradient formula holds for a unique proximal
  point and a continuous logarithm, which holds on caps.
  [Accelerated methods for Riemannian min-max optimization ensuring bounded geometric penalties [formalization]](riemannian-min-max-acceleration/index.md)
  extends the uniform sampling of Theorem 34 to every curvature bound under these conditions.

- [Accelerated methods for Riemannian min-max optimization ensuring bounded geometric penalties [formalization]](riemannian-min-max-acceleration/index.md)
  proves that projected gradient descent implements the inexact proximal point method of
  [Convergence and trade-offs in Riemannian gradient descent and Riemannian proximal point [formalization]](riemannian-gd-proximal-point/index.md)
  in nonpositive curvature, after $(1+\zeta_D)\zeta_R\ln(2/C)$ steps. This is the second half of
  Proposition 8 of that paper, which its coverage now lists as covered.

- [Accelerated Riemannian optimization: handling constraints with a prox to bound geometric penalties [formalization]](riemannian-acceleration-prox/index.md)
  now covers the gradient methods of the appendix: the projection onto balls, metric-projected
  gradient descent, whose printed rate $1-2\mu(2-\zeta_D)/L$ fails on the real line and is
  corrected to $1-\mu(2-\zeta_D)/L$, gradient descent with step $1/L$, the minimization of the
  smoothness model with the factor $1-\mu/L$ (the paper states $1-\mu/(2L)$ and its proof gives
  $1-\mu/(4L)$), the warm start, and an explicit, computable number of steps for the
  proximal subproblems of Riemacon. The Lean boxes of Lemma 7, Lemma 9 and the small-ball
  diameter now show the whole statement.

- [Convergence and trade-offs in Riemannian gradient descent and Riemannian proximal point [formalization]](riemannian-gd-proximal-point/index.md)
  and [Implicit Riemannian optimism with applications to min-max problems [formalization]](riemannian-implicit-optimism/index.md)
  now prove that the points the methods take as given exist on compact sets: proximal points
  and projections for lower semicontinuous objectives, composite steps in nonpositive
  curvature, and saddle points of convex-concave functions by the geodesic Sion theorem.

- [Convergence and trade-offs in Riemannian gradient descent and Riemannian proximal point [formalization]](riemannian-gd-proximal-point/index.md)
  now covers Proposition 30 on the Karcher mean, whose printed proof needs the uniqueness of
  the minimizer, the reduction to strong convexity of Remark 13, and the example of
  Remark 16: on the sphere the projection onto a short great-circle arc is not nonexpansive
  and the Moreau envelope of the arc is not geodesically convex.

- **New entry:** [Strong convexity of sets in Riemannian manifolds [formalization]](strongly-convex-sets-riemannian/index.md)
  formalizes arXiv:2312.03583: the equivalence of strong convexity and the scaling inequality
  in Hilbert spaces, four notions of strongly convex sets in geodesic spaces and their
  relations (without the curvature assumption of the printed proof), strong convexity of
  sublevel sets with explicit moduli for balls of the sphere and of hyperbolic space, and
  linear convergence of Riemannian Frank–Wolfe. Counterexamples refute Lemma 5.1 and the
  exit-time formula of Proposition 9.3; Proposition 6.3 and Theorem 7.2 are corrected, the
  latter without a gradient bound, and the linear minimization oracle over a spherical cap
  is reduced to a plane.

- [Spaces of constant curvature](constant-curvature-spaces/index.md) now covers positive
  curvature. The unit sphere of an arbitrary real inner product space, with the angular
  distance, gets its logarithm, exponential map and parallel transport. Every closed cap of
  radius less than $\pi/2$ is a geodesic space of the core and satisfies its three comparison
  inequalities for the curvature $1$, with the constant $D \cot D$ for every $D < \pi$. Caps
  have no exponential map, and the logarithms they do have are characterized exactly. By
  scaling the inequalities hold for every positive curvature and for products of caps with
  hyperbolic spaces. The Lean box of the hyperbolic ambient transport now shows the whole
  definition.

## 2026-12-20

- [Reinforcement Learning under Model Mismatch [formalization]](reinforcement-learning-model-mismatch/index.md)
  proves almost-sure convergence for bounded stopped TD episodes, including every-visit
  and restart traces, under an overlap test on the transition rows. In a
  [three-state example](reinforcement-learning-model-mismatch/index.md#thm-reinforcement-learning-model-mismatch-cycle-failure)
  both methods fail even with zero mismatch and full visitation. Shortening the
  trace restores convergence without changing the model or the steps. The
  [core](reinforcement-learning-core/index.md#thm-reinforcement-learning-core-adaptive)
  allows adaptive observation laws and coordinate steps with no positive lower bound.

- [Reinforcement learning: the core](reinforcement-learning-core/index.md) proves
  fast tracking and attraction to stationary points for projected two-timescale updates.
  The [model mismatch formalization](reinforcement-learning-model-mismatch/index.md)
  applies this to corrected nonlinear GTD2 and TDC. Both parameters converge when the
  stationary set is finite, including in the example with an unstable limit.

- [Reinforcement Learning under Model Mismatch [formalization]](reinforcement-learning-model-mismatch/index.md)
  shows that even corrected nonlinear GTD2 and TDC can reach an unstable interior
  equilibrium from zero with probability at least one quarter. Actual solution segments
  witness instability of the projected flow, separately from failure to minimize.

- [Reinforcement Learning under Model Mismatch [formalization]](reinforcement-learning-model-mismatch/index.md)
  proves almost-sure convergence of corrected linear GTD2 and TDC for affine targets,
  via a [two-clock energy estimate](reinforcement-learning-core/index.md#thm-reinforcement-learning-core-coupled).
  On an expanding example both converge to a parameter that ordinary TD from zero
  cannot approach on any path.

- **New entry:** [Reinforcement learning: the core](reinforcement-learning-core/index.md)
  proves ordinary Q-learning convergence, with all pairs or one visited pair at a time,
  and optimality of every sufficiently late greedy policy for expected trajectory costs.
  The core collects the general sampling, trajectory and approximation results developed
  for the model mismatch entry. The latter now uses the core and links to the moved proofs.

- [Reinforcement Learning under Model Mismatch [formalization]](reinforcement-learning-model-mismatch/index.md)
  corrects the projected direction in (127) and gives examples where printed updates
  stay away from all projected equilibria. For linear TDC the distinction between the
  TD errors in (48) and (108) matters.

- [Reinforcement Learning under Model Mismatch [formalization]](reinforcement-learning-model-mismatch/index.md)
  extends sampled Q-learning and corrected SARSA to one visited pair at a time.
  Local step sizes work even with arbitrarily sparse visits; a global harmonic clock
  can fail. On a communicating model, fixed exploration guarantees all visits. With
  zero mismatch and the same training trajectory, Q-learning can recover the optimum
  while SARSA eventually selects a strictly worse policy almost surely.
  The formalization now credits both Sebastian Pokutta and Aurko Roy.

- [Reinforcement Learning under Model Mismatch [formalization]](reinforcement-learning-model-mismatch/index.md)
  proves almost-sure convergence of ordinary linear TD(0) with fresh pairs, even for
  redundant features. The limit is the closest parameter to the initialization among
  those representing the projected solution. A two-state family attains the residual
  bound and shows why contraction on representable values alone cannot control the
  approximation factor. Even on-policy sampling need not recover the true value.

- [Reinforcement Learning under Model Mismatch [formalization]](reinforcement-learning-model-mismatch/index.md)
  replaces edge-by-edge domination by a bound on total incoming mass for weighted
  projection. Under domination the exact-model Bellman coefficient $\sqrt{\vartheta\alpha}$
  is sharp. Without a smallness test the bound in Corollary 4.4 can be negative.
  A one-transition projected TD update converges almost surely with fresh conditional
  samples; a stationary trajectory can miss a state forever.

- [Reinforcement Learning under Model Mismatch [formalization]](reinforcement-learning-model-mismatch/index.md)
  proves the trajectory minimax result cited as Theorem 2.2 for separately selectable
  transition rows, including full state histories. A coupled example gives cost $1/4$
  instead of the row-wise prediction $1/2$. The sampled Q-learning value guarantee now
  allows switching among sufficiently late greedy actions on fresh trajectories.

- [Reinforcement Learning under Model Mismatch [formalization]](reinforcement-learning-model-mismatch/index.md)
  proves almost-sure convergence of synchronous sampled Q-learning in Theorem 3.3 and an
  eventual guarantee for every greedy selector. The same proof gives corrected sampled
  SARSA and finite forward TD results. With independent draws and harmonic steps, a
  two-state example shows that fixed exploration can select a strictly suboptimal policy
  at zero mismatch. At discount $1/4$ the worst-case policy error is linear in exploration.

- [Reinforcement Learning under Model Mismatch [formalization]](reinforcement-learning-model-mismatch/index.md)
  separates the nonlinear losses in (119)–(120), proves a corrected directional form of
  Lemma 4.5 and checks the corresponding mean GTD2 and TDC directions. Examples show
  nondifferentiability and fixed updates at nonstationary points of the printed objectives.

- [Reinforcement Learning under Model Mismatch [formalization]](reinforcement-learning-model-mismatch/index.md)
  identifies the exploration term missing from Corollary 3.6 and gives a divergent trace
  example for Theorem 3.9. The replacement guarantees concern the SARSA mean operator and
  finite normalized forward mean updates, not general sampled trace convergence.

- [Reinforcement Learning under Model Mismatch [formalization]](reinforcement-learning-model-mismatch/index.md)
  adds Lemma 4.2, Theorem 4.3 and Corollary 4.4 for deterministic fixed-policy projection.
  The improved contraction uses a weighted root-mean-square row discrepancy, and orthogonality
  gives a sharper error bound when the uncertainty sets agree.

- [Reinforcement Learning under Model Mismatch [formalization]](reinforcement-learning-model-mismatch/index.md)
  bounds the true value and Q-factors of a proxy-greedy policy using the Bellman supersolution
  inequality. It proves Remark 3.4's zero-discrepancy criterion and corrects Remark 3.5 with a
  two-state example of arbitrarily large absolute policy loss as costs scale.

- [Implicit Riemannian optimism](riemannian-implicit-optimism/index.md) gives a counterexample
  to the whole-space reading of Theorem 5 even when every proximal problem has a solution.
  A local plain gradient implementation stays within $3R$ and costs, up to logarithms,
  $N+\zeta_R\sqrt N$ gradient calls for convex-concave games and $N+\zeta_R\sqrt{L/\mu}$
  in the strong case, with a full-gap stopping test. Theorem 7 now holds for every positive
  step size with coefficient $5\mu/12$ instead of $\mu/4$. The entry also repairs the strong
  round count, exhibits the Corollary 24 failure and restores three projected-gradient
  statement displays.

- **Extension and corrections:** [Accelerated methods for Riemannian min-max optimization ensuring bounded geometric penalties [formalization]](riemannian-min-max-acceleration/index.md)
  now derives the inner solves and counts partial-gradient and projection queries for
  alternating best responses, RAMMA and RAMMA-WC. A quadratic example disproves the outer
  accuracy implication. Corrected tolerances and shifts yield saddle and uniform-sampling
  guarantees, with one fewer power of the curvature penalty in both RAMMA rates under
  the stated gradient bounds. Eight earlier Lean displays now show the full proposition.

- **New entry:** [Rotation-invariant 2-simplicial attention and Match3 expressivity](simplicial-attention-match3/index.md)
  formalizes Section 5 and Theorem 1 (Appendix A) of arXiv:2507.02754 (Sarrus' rule, $SO(3)$
  invariance of determinant attention, non-invariance of coordinate-wise trilinear attention, and
  exact $\mathsf{Match3}$ expressivity) together with $O(m)$ conjugation invariance, matrix-RoPE
  relative-position dependence, reductions, and $\mathsf{Match3}$ expressivity for the
  $\cos/\sin$-gated matrix-trace trilinear form and learnable attention sinks.

## 2026-12-19

- **New entry:** [Reinforcement Learning under Model Mismatch [formalization]](reinforcement-learning-model-mismatch/index.md)
  checks the true and proxy tabular Bellman contractions and the Q-table bias bound from
  Roy, Xu and Pokutta (Lemma 3.2 and the fixed-point part of Theorem 3.3). It proves that the
  proxy table dominates the true one and bounds the value loss of a greedy stationary policy.
  The mean sampled update is checked; almost-sure convergence of the sampled process is not.

- **New entry:** [Association schemes and 2-dimensional Weisfeiler–Leman polynomial factoring](wl-polynomial-factoring/index.md)
  formalizes the algebraic and association-scheme core of arXiv:1406.3672: the leading-coefficient
  zero-divisor criterion over split algebras, transpose closure of $2$-Sylow root-difference
  relations, exact root multiplicities for polynomial matrix multiplication, closed subsets and
  partitions of association schemes, the singleton-closure primitivity criterion, and primitivity
  of Schurian schemes. The entry records why Lemma 3.26 needs the neighborhoods to be classes of
  their own vertices, not just a partition. The Lean results are unchanged.

## 2026-12-18

- [Nearly logarithmic communication for clique versus stable set](clique-stable-set/index.md)
  adds the $n^{13}$ separator theorem for perfect graphs and the strict
  $9/(8n^{12})$ mass bound. It also gives the explicit $2^{18}LJ^2$ communication
  bound and the construction times for exact extended formulations. Here $L$ is
  the binary length of $n$ and $J$ that of $L$.

## 2026-12-14

- Lean now proves the [first harmonic estimate](grothendieck-lower-bounds/dyadic-rotations.md#lem-grothendieck-lower-bounds-dyadic-first-moment)
  in the order-three Grothendieck argument from the even moments through degree 138.
  The published bounds on $K_G(3)$ are unchanged.

- [Spanning tree extension complexity](spanning-tree-xc-lower-bound/index.md#three-log) now loses
  only three logarithms: every extension of the spanning tree polytope of $K_n$ has more than
  $n^3/(10^{430}(\ln n)^3)$ inequalities once $\ln\ln n\ge500000$. The same holds on every row
  size between $n/16$ and $n/8$ after deleting rows tight on up to $s/4$ given trees, and
  transfers through clique minors. A [second proof guide](spanning-tree-xc-lower-bound/three-log.md)
  describes the refinement. The near-cubic bound with seven logarithms remains, from $\ln n\ge10^4$.

- **Updated entry:** [Tighter Bounds for Maximum-Ratio Augmentation](tighter-mra-bounds/index.md)
  cites arXiv:2612.18537 and uses the title printed in the preprint. The permanent identifier,
  result numbering and Lean formalization are unchanged.

## 2026-12-12

- **New entry:** [Exact tensor rank of two cross products with a common vector](batched-cross-product-rank/index.md)
  determines when sharing one input saves a bilinear multiplication. Over a field
  of characteristic different from two, the rank is nine if $3s^2+1=0$ has a
  solution in the field and ten otherwise.

- **New entry:** [Nearly logarithmic communication for clique versus stable set](clique-stable-set/index.md)
  shows that on perfect graphs Alice's clique and Bob's stable set can be tested for disjointness with
  $O(\log n\,(\log\log n)^2)$ bits, which gives exact extended formulations of the stable-set polytope
  with $n^{O((\log\log n)^2)}$ inequalities. It also checks an $O(\log^{3/2} n)$-bit protocol for graphs
  without induced $C_5$, $C_7$ and $\overline{C_7}$, and an $O_H(\log^2 n/\log\log n)$-bit prediction
  protocol for graphs omitting a fixed induced graph $H$. An arXiv version of the accompanying
  manuscript is forthcoming.

- [Spanning tree extension complexity](spanning-tree-xc-lower-bound/index.md#near-cubic)
  now has an unrestricted lower bound of $\Omega(n^3/(\ln n)^7)$. The
  [numerical proof](spanning-tree-xc-lower-bound/near-cubic.md) works at every row size
  $n/16\le s\le n/8$, even after deleting all rows tight on any of up to
  $\lfloor s/4\rfloor$ chosen trees. Clique minors give $\Omega(N^{3/2}/(\ln N)^7)$
  on subcubic crossbars. The previous double-broom and covering results remain available.

- [Bounds for finite-order Grothendieck constants](grothendieck-lower-bounds/index.md)
  narrows the interval to $1.44356675<K_G(3)<1.445215237167$.
  [Paired rotations](grothendieck-lower-bounds/paired-rotations.md)
  improve the lower bound. [Profile-dependent latitudes](grothendieck-lower-bounds/profile-latitudes.md)
  refine the upper bound of Marseille Team Maths and give two limits for
  degree-13 kernels. Both pages include reproduction instructions.

- [Bounds for finite-order Grothendieck constants](grothendieck-lower-bounds/index.md)
  raises the lower bound to $K_G(3)>1.44270670523>1/\ln 2$. The
  [companion proof](grothendieck-lower-bounds/logarithmic-threshold.md)
  gives a finite counterexample to the conjectured equality, the spherical
  argument and a reproducible cyclic search. Lean proves the prefix lemmas,
  the logarithmic comparison and the final implications under the stated
  score estimates.

- **Updated entry:** [Superquadratic extension complexity of the spanning tree polytope](spanning-tree-xc-lower-bound/index.md) sharpens the unrestricted lower bound to $\binom n2(\ln n-O(\ln\ln n))$ and determines the leading term of the fractional covering number of the subtour slack matrix. A single row size already forces the same leading lower bound for integral covers and nonnegative rank, even on trees of radius at most two. The [companion proof](spanning-tree-xc-lower-bound/sharp.md) explains the distinction.

## 2026-12-11

- **Updated entry:** [Accelerated methods for Riemannian min-max optimization ensuring bounded geometric penalties [formalization]](riemannian-min-max-acceleration/index.md) now checks the weakly convex Moreau first-order remainder and the two-thirds proximal residual guarantee for RAMMA-WC with supplied saddle certificates (Theorems 13 and 34). No cost of the inner solves is asserted.

- **Updated entry:** [Accelerated methods for Riemannian min-max optimization ensuring bounded geometric penalties [formalization]](riemannian-min-max-acceleration/index.md) now checks RAMMA’s saddle-accuracy certificates from the innermost regularized game through the two accelerated envelope calls and final response. The result assumes the supplied inner certificates; it does not assert their oracle cost.

- **Updated entry:** [Accelerated methods for Riemannian min-max optimization ensuring bounded geometric penalties [formalization]](riemannian-min-max-acceleration/index.md) now checks relative projected proximal accuracy, alternating best response, and the saddle regularization reduction. Its weighted distance contraction is $1/2$; a checked numerical counterexample and corrected shifts clarify the weak-coupling condition used by RAMMA.

- **Updated entry:** [Accelerated methods for Riemannian min-max optimization ensuring bounded geometric penalties [formalization]](riemannian-min-max-acceleration/index.md) now checks corrected extragradient (Algorithm 3 and Proposition 5), including the iterate radii, the squared-distance contraction, and the gap of the uniform probe average against comparators within the comparison radius.

- **Updated entry:** [Accelerated methods for Riemannian min-max optimization ensuring bounded geometric penalties [formalization]](riemannian-min-max-acceleration/index.md) now checks the generalized geodesic minimax theorem (Theorem 3, Corollary 4 and Lemma 19). Compact anchor levels give an attained saddle point without requiring both domains to be compact or every inner slice to attain its optimum.

- **Updated entry:** [Accelerated methods for Riemannian min-max optimization ensuring bounded geometric penalties [formalization]](riemannian-min-max-acceleration/index.md) now gives an explicit projected-step budget for the smooth Riemacon-SC subroutine (Corollary 8). It bounds the regularizer's smoothness by the radius from the proximal center, which need not be feasible, and checks the combined inner and outer accuracy guarantee.

- **Updated entry:** [Superquadratic extension complexity of the spanning tree polytope](spanning-tree-xc-lower-bound/index.md) now checks the transfer through graph minors and the $\Omega(N\log N)$ lower bounds for once-subdivided cliques and subcubic crossbars. It also derives the bound for random regular graphs from cited clique-minor results and explains which linear-size questions these examples answer.

- **Updated entry:** [The optimal T⁻⁴ rate for linear-oracle optimization over strongly convex sets](linear-oracle-strongly-convex-sets/index.md) now cites arXiv:2612.16902. The result numbering and Lean formalization are unchanged.

- **New entry:** [Tighter Bounds for Maximum-Ratio Augmentation](tighter-mra-bounds/index.md) formalizes Deza and Pokutta's superlinear lower bounds, the dimension-only upper bound, and the product, grid and weak-oracle results. An interactive stage explorer shows why maximizing ties cannot skip the endpoints in the arithmetic construction.

- **Updated entry:** [Accelerated methods for Riemannian min-max optimization ensuring bounded geometric penalties [formalization]](riemannian-min-max-acceleration/index.md) now checks the absolute-accuracy version of strongly convex Riemacon (Algorithm 4, Lemmas 20 and 21, and Theorem 7). It retains the paper's tolerance and iteration budget with a corrected transport argument and an explicit accumulated error bound. The rate assumes accurate proximal solves; it does not count the gradient or projection calls inside them.

- **Updated entry:** [Implicit Riemannian optimism with applications to min-max problems [formalization]](riemannian-implicit-optimism/index.md) now checks the projected-gradient alternative in Corollaries 2 and 4. The relative proximal test uses observed trial displacements; finite stopping budgets use the gradient at each proximal center, not a global gradient bound or the distance to a saddle point.

## 2026-12-10

- **Updated entry:** [Accelerated methods for Riemannian min-max optimization ensuring bounded geometric penalties [formalization]](riemannian-min-max-acceleration/index.md) now covers projected Riemannian gradient descent (Proposition 6 and Lemma 25). It gives the stronger per-round contraction $1-\min\{1,\eta\mu/\zeta_R\}$, budgets based on the initial gap or distance, and a trial-radius bound from the initial gradient. The errata separate the displacement before projection from the length of the projected step and explain why a restricted objective Lipschitz constant is not an ambient gradient bound.

- **New entry:** [Accelerated methods for Riemannian min-max optimization ensuring bounded geometric penalties [formalization]](riemannian-min-max-acceleration/index.md) starts with Lemmas 11, 36 and 40: sensitivity of best responses, strong convexity and concavity of the value functions, and explicit conversions between duality gaps and distances. It corrects the slice-attainment argument of Lemma 36, with a counterexample to inferring attainment at all slices from compact superlevels on one slice.

- **Errata:** [Accelerated Riemannian optimization: handling constraints with a prox to bound geometric penalties [formalization]](riemannian-acceleration-prox/index.md) now puts the proof correction for Proposition 3 in its Errata box and notes two slips in the paper: the restart logarithm in the proof of Theorem 4 and the missing square root in the curvature bound after Theorem 6. The page lists the checked strengthenings separately. The Lean statements and proofs are unchanged.

- **New entry:** [Accelerated Riemannian optimization: handling constraints with a prox to bound geometric penalties [formalization]](riemannian-acceleration-prox/index.md) formalizes Riemacon's inexact proximal updates, Lyapunov inequality and accelerated rates, including strong convexity via restarts and the convex rate on hyperbolic space. It repairs the cancellation of the carried energy in the proof of Proposition 3 without changing the statement. It also checks the radius and accuracy of the boosted outer loop given accurate ball solves.

- **Updated entry:** [Implicit Riemannian optimism with applications to min-max problems [formalization]](riemannian-implicit-optimism/index.md) now checks the composite implementations of RIOD and RIODA (Corollaries 2, 4 and 6). It gives finite, explicit step budgets using only gradients at the secondary points, and proves that all inner iterates of unconstrained RIODA stay within $5R$ of a saddle point, in both the convex-concave and strongly convex-concave cases. The page also records corrections to the precision and radius estimates in the proof of Corollary 6.

- **Updated entry:** [Implicit Riemannian optimism with applications to min-max problems [formalization]](riemannian-implicit-optimism/index.md) now covers the min-max method RIODA on problems without constraints: Proposition 9 (the points of a step stay near a saddle point, with the constants 3/2 and 33/16 in place of 9/4 and 41/16) and Theorem 5, for convex-concave and for strongly convex-concave functions, with the precision of Algorithm 2 for this case. The played points stay in the balls of radius 3R around the saddle point, where the paper has 8R, and 4 L R^2 / epsilon rounds are enough for convex-concave functions. Theorem 5 is also stated for two hyperbolic spaces without a hypothesis on the geometry. Four new errata items: Theorem 5 assumes the properties of the function only on a ball but takes the exact solutions over the whole manifolds; its number of rounds for strongly convex-concave functions is one short in the proof (it is proved here for epsilon <= L R^2 / 4, and with one more round in general); two constants in its proof; and a step in the proof of Proposition 9.
- **Updated entry:** [Implicit Riemannian optimism with applications to min-max problems [formalization]](riemannian-implicit-optimism/index.md) now covers the min-max method RIODA on constrained problems: Lemma 8 (the reduction of a min-max problem to two online problems) and Theorem 3, with the rounds 8 L R^2 / epsilon for convex-concave functions and (17 L / mu) log(4 L R^2 / epsilon) for strongly convex-concave ones, a bound against all comparators on bounded sets, the method with exact updates (every eta <= 1/L, contraction factor 1/(1 + mu eta)), and Theorem 3 for problems on two hyperbolic spaces without a hypothesis on the geometry. Three new errata items: the precision of Algorithm 2 has epsilon/6 and epsilon/4 where 6/epsilon and 4/epsilon are needed (the entry uses the corrected precision), and two steps in the proof of Theorem 3 do not give the stated constants as written; the statements hold and are proved.
- **New entry:** [Implicit Riemannian optimism with applications to min-max problems [formalization]](riemannian-implicit-optimism/index.md) formalizes the regret bounds of the optimistic online method RIOD of Roux, Martínez-Rubio and Pokutta, for geodesic spaces with nonpositive upper curvature bound: Theorem 1 (regret) and Theorem 7 (dynamic regret) with the precision of Algorithm 1 for inexact updates, the inequality of one round, and better bounds for exact updates. Three errata items: the proof of Theorem 7 uses mu eta <= 1, which is not assumed (it is a hypothesis in the entry); one display has Delta^{-1} for Delta; and the last step of the proof needs a finer splitting of a squared distance than the one displayed.
- **Updated entry:** [The optimal T⁻⁴ rate for linear-oracle optimization over strongly convex sets](linear-oracle-strongly-convex-sets/index.md): no code accompanies the manuscript, so the page and the module comments no longer refer to one; the comment on the mixing step of Proposition C.1 now says that the result is unconditional, as the page states.
- **Updated entries:** [Convergence and trade-offs in Riemannian gradient descent and Riemannian proximal point](riemannian-gd-proximal-point/index.md) now states Theorem 1 and Proposition 2 for hyperbolic space itself, of every dimension and every negative curvature, without a hypothesis on the geometry: the run of gradient descent exists, stays in the ball of radius phi R zeta_R and has the rate of Proposition 2. It uses the hyperbolic spaces of [Spaces of constant curvature](constant-curvature-spaces/index.md), where the comparison inequalities are theorems. The page of [Riemannian optimization: the core](riemannian-optimization-core/index.md) now points to that entry.
- **Updated entry:** [Spaces of constant curvature](constant-curvature-spaces/index.md) now has the scaling of a geodesic space: multiplying all distances by s divides the curvature bounds of the three comparison inequalities by s squared. This gives the hyperbolic spaces of every negative curvature, a model space with the inequalities for the bounds kappa, kappa for every kappa <= 0 and every dimension, and the inequalities for products of hyperbolic and Euclidean spaces.
- **Updated entry:** [Spaces of constant curvature](constant-curvature-spaces/index.md) now proves, for hyperbolic space of every dimension, the three comparison inequalities that the entries on Riemannian optimization take as hypotheses: the upper cosine inequality with the constant zeta at the distance of the starting point (the trigonometric distance bound of Zhang and Sra, proved here by bounding the second derivative of the squared distance along a geodesic), the lower cosine inequality, and the Hessian bound for the transported logarithm, for all curvature bounds kappa_min <= -1 <= kappa_max. The trigonometric distance bound is also stated for real numbers, for the hyperbolic plane of every negative curvature.
- **New entry:** [Spaces of constant curvature](constant-curvature-spaces/index.md) constructs hyperbolic space of curvature -1 in the hyperboloid model, over an arbitrary real inner product space, as a geodesic space in the sense of the core on Riemannian optimization: the distance, the logarithm, the exponential map, the geodesics and the parallel transport are given by explicit formulas in the ambient Minkowski space, the tangent space at every point is identified with the inner product space itself by a Lorentz boost, and the eight laws of a geodesic space are proved, together with the hyperbolic law of cosines. The comparison inequalities for this space and the spaces of other curvatures follow in later parts.
- **New entry:** [The optimal T⁻⁴ rate for linear-oracle optimization over strongly convex sets](linear-oracle-strongly-convex-sets/index.md) formalizes the manuscript of the same name: for curvature and diameter fixed independently of the horizon, an algorithm with error $O(T^{-4})$ after $T$ gradient evaluations and linear minimizations, a matching distributional lower bound for randomized methods, the resulting oracle complexity, a slow trajectory of exact fully-corrective Frank–Wolfe, and the optimal rate $T^{-(q+2)/(q-1)}$ on uniformly convex sets.
- **Errata:** [Convergence and trade-offs in Riemannian gradient descent and Riemannian proximal point](riemannian-gd-proximal-point/index.md) now covers the composite method (Proposition 5), the reduction of the criteria of the inexact proximal point method to an accuracy in distance (Lemma 14), and the implementation of an inexact step by the composite method with a number of gradient steps that depends on the curvature and the tolerance only (first half of Proposition 8). Three new errata items. Proposition 5 is stated for every modulus mu of strong convexity of the sum, but its proof needs mu <= 2L, and for mu much larger than L the claimed number of iterations fails (example on the real line); the entry proves the contraction factor 1 - min(mu/(4L), 1/2) for every mu. The numbers of iterations in the proofs of Propositions 5 and 8 have L/(4 mu) where 4L/mu is meant. The constant of Lemma 14 has delta_{3R} where the criterion of the algorithm has delta_{5R}.
- **Updated entry:** [Convergence and trade-offs in Riemannian gradient descent and Riemannian proximal point](riemannian-gd-proximal-point/index.md) now covers the Moreau envelope: it is (zeta_D/eta)-smooth with the gradient -(1/eta) log_x prox(x) (Theorem 11, under the upper cosine inequality alone); and for nonpositive curvature this field is the gradient of the envelope in the sense of a two-sided first-order bound (Lemma 10 in a quantitative form) and is (1 + zeta_D)/eta-Lipschitz (Proposition 18). The proximal point method is gradient descent on the envelope. One new errata item: a missing factor 1/eta in a display of the proof of Theorem 11.
- **Updated entry:** [Convergence and trade-offs in Riemannian gradient descent and Riemannian proximal point](riemannian-gd-proximal-point/index.md) now covers saddle point problems on a product of two geodesic spaces: Proposition 6 (the exact proximal point method does not move away from a saddle point) and Theorem 7 (the inexact method), with the bound 3R^2/(2 eta N) for the gap of the average against the saddle point and the contraction in the strongly convex-concave case. New, for nonpositive curvature and a bounded set of comparators: the average of the iterates is an epsilon-saddle point, with an explicit epsilon. This is the property that Theorem 7 of the paper states and that its proof does not establish.
- **Updated entry:** [Riemannian optimization: the core](riemannian-optimization-core/index.md) now has products of geodesic spaces and saddle functions, for min-max problems: the product of two geodesic spaces with the distance whose square is the sum of the squares, the three comparison inequalities for a product of two spaces that satisfy them, saddle points and epsilon-saddle points, saddle subgradients with the gap inequality, saddle proximal points (not farther from the point than a saddle point, and with the optimality condition), and Jensen's inequality for geodesic averages in two variables. Also new: the transported logarithm is Lipschitz with the constant max(zeta_D, -delta_D) for any curvature bounds.
- **Updated entry:** [Convergence and trade-offs in Riemannian gradient descent and Riemannian proximal point](riemannian-gd-proximal-point/index.md) now covers the proximal point method: Proposition 6 (the exact method never moves away from a minimizer), with the rate of the last iterate, and Theorem 7 (the inexact method with relative errors), proved for variational inequalities on a geodesic space and specialized to minimization, with the explicit bound 3R^2/(2 eta N) for the average of the iterates. Three new errata items: the proof of Proposition 6 needs delta_{2R} >= 0 in positive curvature, which is not among the hypotheses; for saddle point problems the proof of Theorem 7 bounds the gap against the saddle point only, which is not the stated epsilon-saddle point property; and three displays of that proof have a sign slip.
- **New entry:** [Convergence and trade-offs in Riemannian gradient descent and Riemannian proximal point](riemannian-gd-proximal-point/index.md) formalizes the results on gradient descent of the paper of Martínez-Rubio, Roux and Pokutta (arXiv 2403.10429): the iterates of Riemannian gradient descent with step size 1/L stay in the ball of radius phi R zeta_R around the minimizer (Theorem 1), with the rates that follow (Proposition 2); the step size 1/(zeta L) and the radius sqrt(3/2) R (Theorem 3); and the subgradient method (Theorem 4). One general theorem covers all step sizes. The errata box has four items. The main one: the statement of Theorem 1 for hyperbolic space (radius phi R) rests on a bound for the initial gap that is quoted with the constant phi where its source has 8; the entry proves the radius c R from a hypothesis on the initial gap instead.
- **Updated entry:** [Riemannian optimization: the core](riemannian-optimization-core/index.md): Jensen's inequality for geodesic averages now asks only that the points up to the index of the average lie in the set, which is a stronger statement than before, and the uniform case is a statement of its own. New: the comparison inequalities are monotone in the curvature bounds, so a space with curvature in an interval has curvature in every larger interval.

- **Errata and strengthenings:** Four earlier formalizations now give their paper corrections in Errata boxes: [Alternating linear minimization](alternating-linear-minimization/index.md), [Blended pairwise conditional gradients](blended-pairwise-conditional-gradients/index.md), [Flexible block-iterative analysis for Frank–Wolfe](frank-wolfe-block-iterative/index.md), and [Linear convergence of Frank–Wolfe over product polytopes](frank-wolfe-product-polytopes/index.md). The last entry also illustrates why the gradient PL condition does not imply quadratic growth for a constrained minimum. The block-iterative entry and [Curvature-dependent lower bounds for Frank–Wolfe](frank-wolfe-curvature-lower-bounds/index.md) now highlight statements proved with weaker hypotheses. No Lean statements or proofs changed.

## 2026-12-09

- **Updated entry:** [Riemannian optimization: the core](riemannian-optimization-core/index.md) now has the convex analysis that the entries on single papers share: geodesically convex sets, geodesic convexity and smoothness of functions through first-order inequalities with a field of (sub)gradients, Lipschitz gradients, proximal points, projections and geodesic averages. It proves, among others, that the squared distance is zeta-smooth and delta-strongly convex, first-order optimality, quadratic growth, that a Lipschitz gradient gives smoothness (without integration, by cutting the geodesic into pieces), Jensen's inequality for geodesic averages, both directions of the optimality condition of the proximal problem, and, for nonpositive curvature, the quadrilateral inequality and that the proximal map and the projection do not increase distances. Spaces with an exponential map are a separate class, and runs of explicit methods exist on them.
- **New entry:** [Riemannian optimization: the core](riemannian-optimization-core/index.md) fixes the setting of the entries on Riemannian optimization that are to follow: geodesic spaces with tangent spaces, a logarithm and a parallel transport, the geometric constants zeta and delta, and three comparison inequalities for the squared distance, which are theorems of Riemannian geometry that Mathlib does not have yet and are therefore named hypotheses. It proves them for Euclidean space, and it derives from them the lemmas that move an analysis from one tangent space to the next (moving hyperplanes and moving quadratics), by algebra.

## 2026-12-07

- [Sharp open-loop Frank–Wolfe rates at a nonstationary optimum](nonstationary-open-loop-frank-wolfe/index.md) gives the harmonic phase transition and matching planar examples. Lean checks the primal rates, the log-adaptive dual certificate and the critical quartic coefficient.

## 2026-12-06

- [Sharp Frank–Wolfe rates on uniformly convex balls](sharp-frank-wolfe-rates/index.md) now presents the lower bounds, the harmonic and log-adaptive equivalents, and the weak-growth upper bound on one page, with a table of rates and their hypotheses.

## 2026-12-05

- [Facet hitting in matroid base polytopes and pyramids](aprile-facet-hitting/index.md) gives explicit grid, diamond-chain and cographic constructions, and a 0/1 pyramid separation.

## 2026-12-04

- **Updated entry:** [A counterexample to Das’s unitary Zumkeller conjecture](das-unitary-zumkeller/index.md), with additions made by the maintainers on merging: the obstruction in general (if m is odd and 2^k exceeds the sum of the unitary divisors of m, then 2^k m is not unitary half-Zumkeller, and it is unitary Zumkeller exactly if m is), the resulting family of counterexamples, among them 2^k times 15015 for every k from 15 on and for no smaller k, and a computer search showing that 492,011,520 is the smallest counterexample. The page now shows the definitions behind the formal statements.

## 2026-12-03

- **New entry:** [A counterexample to Das’s unitary Zumkeller conjecture](das-unitary-zumkeller/index.md) verifies that 492,011,520 is unitary Zumkeller but not unitary half-Zumkeller.
- Jointly bounding the rounding errors in five comparison matrices gives $K_G(3)>1.44063580573550098488089437$ with a $1202\times321$ integer witness. The entry includes the Lean witness, the exhaustive classical verifier, and ceilings for the comparison and spherical-harmonic constructions. Averaging the published finite-model residual also gives $K_G(3)<1.450259749626$ on the 406-direction grid. [Bounds for finite-order Grothendieck constants](grothendieck-lower-bounds/index.md)
- **Updated entries:** Fifteen more pages now have a box "Stronger than the paper" (or "Stronger than the book") before the note on differences, listing the statements that are proved in a stronger form than in the source: better constants or rates, weaker hypotheses, or larger classes of objects. The entries are [Alternating linear minimization](alternating-linear-minimization/index.md), [Conditional gradient methods: away-step, fully-corrective and pairwise Frank–Wolfe](away-step-frank-wolfe/index.md), [Conditional gradient methods: smoothness, scaling and linear rates](conditional-gradient-basics/index.md), [Affine-invariant accelerated rates for Frank–Wolfe with open-loop step-sizes](frank-wolfe-affine-invariant-open-loop/index.md), [The approximate Carathéodory problem via Frank–Wolfe](frank-wolfe-approximate-caratheodory/index.md), [Beyond short steps in Frank–Wolfe algorithms](frank-wolfe-beyond-short-steps/index.md), [Acceleration of Frank–Wolfe algorithms with open-loop step-sizes](frank-wolfe-open-loop-acceleration/index.md), [Linear convergence of Frank–Wolfe over product polytopes](frank-wolfe-product-polytopes/index.md), [Restarting Frank–Wolfe under Hölderian error bounds](frank-wolfe-restarting/index.md), [Lower bounds for Frank–Wolfe on strongly convex sets](frank-wolfe-strongly-convex-lower-bound/index.md), [Frank–Wolfe over uniformly convex sets](frank-wolfe-uniformly-convex-sets/index.md), [Greedy adapts to sharpness](greedy-submodular-sharpness/index.md), [An information diffusion Fano inequality](information-diffusion-fano/index.md), [Oracle complexity of nonsmooth convex optimization via information theory](nonsmooth-oracle-complexity/index.md) and [Splitting the conditional gradient algorithm](splitting-conditional-gradient/index.md). No statement changes.
- **Updated entries:** The pages of eleven entries on extended formulations now have a box "Stronger than the paper", placed before the note on differences from the paper. It lists the statements that are proved in a stronger form than in the paper: better bounds or constants, weaker hypotheses, or larger classes of objects. The entries are [Common information and unique disjointness](common-information-unique-disjointness/index.md), [Average case polyhedral complexity of the maximum stable set problem](average-case-stable-set/index.md), [An algebraic approach to symmetric extended formulations](algebraic-symmetric-extended-formulations/index.md), [On the existence of 0/1 polytopes with high semidefinite extension complexity](semidefinite-extension-complexity-01-polytopes/index.md), [Exponential lower bounds for polytopes in combinatorial optimization](exponential-lower-bounds-polytopes/index.md), [Approximation limits of linear programs (beyond hierarchies)](approximation-limits-linear-programs/index.md), [The extension complexity of the knapsack polytope](knapsack-extension-complexity/index.md), [The matching polytope does not admit fully-polynomial size relaxation schemes](matching-relaxation-schemes/index.md), [The matching problem has no small symmetric SDP](matching-symmetric-sdp/index.md), [Affine reductions for LPs and SDPs](affine-reductions-lp-sdp/index.md) and [Strong reductions for extended formulations](strong-reductions-extended-formulations/index.md). No statement changes.
- **Updated entry:** [Common information and unique disjointness](common-information-unique-disjointness/index.md) now has Corollary 5.3 for a uniformly random submatrix with R rows and C columns of a matrix with the shifted pattern of unique disjointness: the expected nonnegative rank is at least (R/2^n)(C/2^n) 2^(n/(8 rho)).
- **Updated entry:** [Common information and unique disjointness](common-information-unique-disjointness/index.md) now has the statements for sets of a fixed size in the range of the paper: Lemma 5.8 and Corollaries 5.10, 5.11 and 5.13 for every size k up to n/2, with the explicit error term (4k - n)^2/n + ln((n+1)(2k+1)) nats, which is O(log n) for k = n/4 + O(sqrt n). They rest on a lower bound for binomial coefficients, 2^n exp(-(2m - n)^2/n) at most (n+1) C(n, m), proved from the largest term of a binomial expansion. **Errata:** for the endpoint epsilon = 1 the proof in the paper gives the error term O(log n), not O(1).
- **Updated entries:** [Average case polyhedral complexity of the maximum stable set problem](average-case-stable-set/index.md) and [Common information and unique disjointness](common-information-unique-disjointness/index.md) now refer to each other for Theorem 2.13 of the first paper, which is Corollary 5.10 of the second: the robustness of the nonnegative rank of unique disjointness on sets of a fixed size when rows and columns are deleted. The statement is formalized in the second entry; the proofs of the first entry do not use it.
- **Errata:** [Common information and unique disjointness](common-information-unique-disjointness/index.md) now has the two general theorems of Section 5 of the paper on submatrices of a nonnegative matrix, and two items in its errata box. Theorem 5.6 (removal of rows and columns) is false as printed: for the diagonal matrix with one entry 3/4 and 2048 entries 1/8192 and the submatrix of the entry 3/4, inequality (14) fails, and this failure is a formal statement of the entry. The theorem is formalized with the logarithms of the numbers of removed rows and columns in place of the entropies of the row and the column. Theorem 5.2 (random submatrices) holds for the distribution of the submatrix given the event of the condition, which is how it is formalized; for the printed distribution it can fail when the condition contains an event, and Corollary 5.3 uses it in this way. The corollaries of the section are not affected; the entry derives them from its bound for submatrices.
- **Updated entry:** [Common information and unique disjointness](common-information-unique-disjointness/index.md) now covers the applications of the robustness results to extended formulations (Corollaries 5.11 to 5.13 of the paper): for a family ℬ of vertices of the correlation polytope and a family 𝒜 of inequalities of its relaxation, every polyhedron between the convex hull of the vertices and the dilate by ρ of the relaxation by the inequalities has extension complexity at least p · 2^(n/(8ρ)) − 1, with p the mass of the two families. Hence removing fractions α and β of the vertices and inequalities of every size, or of a fixed size, costs the factor 1 − α − β.
- **Updated entry:** [Common information and unique disjointness](common-information-unique-disjointness/index.md) now derives the statements of Section 5 of the paper on the removal of rows and columns from its bound for submatrices. If at most a fraction α of the rows and β of the columns of every size are removed from a shift of unique disjointness, the nonnegative rank stays at least (1 − α − β) · 2^(n/(8ρ)); the paper has the factor 2^(−(α+β)n)/3 (Corollary 5.7, which is also formalized as printed). The same holds for rows and columns of a fixed size k, with the further factor C(n,k)·C(n−k,k)/2^(n+2k), which for n = 4k is at least 1/((n+1)(n/2+1)) (Lemma 5.8 and Corollary 5.10). The entry also has the average over a family of submatrices (Corollary 5.3, for the uniform average) and the bound 4^(n−1) for the number of entries of a submatrix without disjoint pairs (Observation 5.5).
- **Updated entry:** [Common information and unique disjointness](common-information-unique-disjointness/index.md) now has a bound for arbitrary submatrices of unique disjointness, the first part of Section 5 of the paper on robustness: a nonnegative matrix on a family 𝒜 of row sets and a family ℬ of column sets, with entries ρ ≥ 1 on disjoint pairs and ρ − 1 on pairs with exactly one common element, has nonnegative rank at least p · 2^(n/(8ρ)), where p is the probability that the row lies in 𝒜 and the column in ℬ under the condition of unique disjointness. The statement is not in the paper; it comes from the argument of its Lemma 5.8, applied to an arbitrary submatrix, and contains Theorems 4.1 and 4.4 as the case p = 1.
- **Updated entry:** [An algebraic approach to symmetric extended formulations](algebraic-symmetric-extended-formulations/index.md) now covers weakly symmetric extensions (Definition 2.9 and Proposition 2.10 of the paper) and the quadratic lower bound for matroids (Corollary 6.10). If a finite group acts on an extension and, through a surjective homomorphism, on the polytope, then the points of the extension that are fixed by the kernel form a symmetric extension with at most as many inequalities. For matroids, the quadratic lower bound holds for the independent set polytope, with independent sets for which an exchange fails as the points; the conditions of the paper that the group preserves the matroid and that the sets are flats are not needed. With this the entry covers the paper except for one description of the polytope of Section 4.
- **Updated entry:** [An algebraic approach to symmetric extended formulations](algebraic-symmetric-extended-formulations/index.md) now covers the lower bound for the matching polytope (Theorem 5.3 of the paper): for n at least 10 and ℓ between 1 and n/2, every symmetric extension, for the alternating group, of the polytope of the matchings with ℓ edges of the complete graph on n vertices has at least C(n, ⌊(ℓ − 1)/2⌋) inequalities. The entry also has the two facts on perfect matchings behind the proof: two perfect matchings of a set that agree on a small set of vertices are conjugate by an even permutation fixing that set, and the number of perfect matchings with prescribed partners, as a fraction of all perfect matchings with the same number of edges between two sets, is a polynomial in that number. One item was added to the errata box: the proof in the paper does not cover ℓ at most 2.
- **Updated entries:** The perfect matchings of a set of vertices, as maps on all vertices, moved from [the entry on symmetric SDPs for matching](matching-symmetric-sdp/index.md) into [Extended formulations: the core](extended-formulations-core/index.md), with their existence, the extension by an edge and the parity of the crossing edges. No exported statement changed.
- **Updated entry:** [The matching problem has no small symmetric SDP](matching-symmetric-sdp/index.md) now covers the second result of the paper, on the metric traveling salesperson problem: a symmetric SDP of size r with C(r+1, 2) below C(2n, k) within a factor on 2n vertices shows that the sum of squares relaxation of level 4k - 5 is within the same factor on n vertices (Theorem 4.1, without hypothesis), with the proposition that symmetric functions on tours are juntas and the lemma on the doubled instance. The paper states the level 2k - 1, which its proof does not give; this and two smaller points are in the errata box.
- **Updated entry:** [The matching problem has no small symmetric SDP](matching-symmetric-sdp/index.md) now covers the algebraic part of the section on the traveling salesperson problem: a polynomial of degree d that vanishes on all tours, the bijections from n vertices to n positions, is a combination of the tour constraints with terms of degree at most 2d - 1 (Theorem 4.4), with the lemma on a new cell and the corollary on symmetrized polynomials. The errata box has two new items on the proofs in that section.
- **Updated entries:** Final review of how the entries on extended formulations share material, after the two moves into [the core](extended-formulations-core/index.md) listed below. The entry on [approximation limits of linear programs](approximation-limits-linear-programs/index.md) now calls the exported theorem of the entry on common information and unique disjointness instead of an internal lemma; one lemma of the entry on [affine reductions](affine-reductions-lp-sdp/index.md) and one of the entry on [symmetric formulations of the spanning-tree polytope](spanning-tree-symmetric-ef/index.md) that repeated lemmas of the core are gone. No exported statement changed.
- **Updated entries:** The bundled form of a nonnegative factorization, a family of rank-one summands, and its relation to the nonnegative rank moved from [the spanning-tree slack matrix entry](spanning-tree-min-split/index.md) into [Extended formulations: the core](extended-formulations-core/index.md). The entries on [LP hardness for problems in P](lp-hardness-in-p/index.md) and on [common information and hyperplane separation](common-information-hsb/index.md), which imported the spanning-tree entry only for this, now import the core alone. No exported statement changed.
- **Updated entries:** The slack matrix of the matching problem and the matching problem on odd sets moved from [the matching polytope entry](matching-relaxation-schemes/index.md) into [Extended formulations: the core](extended-formulations-core/index.md), together with the relation between the two: the nonnegative rank of the slack matrix is at most the formulation complexity plus one. The entries on strong reductions, LP hardness in P and symmetric semidefinite programs for matching now take these objects from the core. No exported statement changed.
- **Updated entry:** [Average case polyhedral complexity of the maximum stable set problem](average-case-stable-set/index.md) now contains the uniform model of the paper: Lemma 3.2, Main Theorem 3.1 and Corollary 3.3, for a random family of graphs on the subsets of an n-element set. With probability at least 1 - 2^(-2^n) every problem of the uniform model with relative error ρ has formulation complexity at least 2^((n - k)/(8 (1 + ρ) s)) - 1, where k is n/4 rounded up and 4 n^2 ≤ 2^s. The proof does not use the robustness theorem for unique disjointness that the paper quotes. An erratum for the proof of Corollary 3.3 was added.
- [Bounds for finite-order Grothendieck constants](grothendieck-lower-bounds/index.md) raises the order-three lower bound to $K_G(3)>1.4406341981605324897358640445$ with a 1202-row integer witness. Lean verifies the vector objective and an attaining signing and derives the theorem from the classical upper bound. An integer certificate proves that upper bound. An independent Rust implementation reproduced the maxima on the supplied high-region records. It did not check the completeness of the record list or the complementary bound.

## 2026-12-02

- **Updated entry:** [Average case polyhedral complexity of the maximum stable set problem](average-case-stable-set/index.md) now contains Corollary 4.5, the five special edge probabilities, which completes Section 4 of the paper. The last display is proved with the natural logarithm of 3/2 in the exponent; an erratum for the proof of the corollary was added.
- **Updated entry:** [Average case polyhedral complexity of the maximum stable set problem](average-case-stable-set/index.md) now contains Main Theorem 4.4, the lower bounds on the formulation complexity of the stable set problem of the binomial random graph in three ranges of p, with explicit quantifiers in place of the asymptotic notation. In the first range the constant c may be any number below the square root of 2. An erratum for the proof of the theorem was added.
- **Updated entry:** [Average case polyhedral complexity of the maximum stable set problem](average-case-stable-set/index.md) now contains Lemma 4.1 (the induced subgraphs of the subdivided clique have average degree at most 2 + 1/(ℓ + 1)), the lower bound for the binomial random graph for an arbitrary subdivision (the first display of the proof of Main Theorem 4.4), the bound of the formulation complexity from below by the number of vertices, and Theorem 4.6 in explicit form: for every natural number r ≥ 4 ln n / p the formulation complexity of the stable set problem of G(n, p) exceeds (n + 1)^r with probability at most n^(-(r + 1)). An erratum for the proof of Lemma 4.1 was added.
- **Updated entry:** [Average case polyhedral complexity of the maximum stable set problem](average-case-stable-set/index.md) now contains the second moment lemma of the paper (Lemma 4.3) for the binomial random graph of Mathlib: a graph with v vertices all of whose induced subgraphs have average degree at most d is an induced subgraph of G(n, p) with probability at least 1 - g^2 e^g / 2, where g = v^2 p^(-d/2) (1 - p)^(-v/2) / n. The hypothesis p ≤ 1/2 of the paper is not needed. An erratum for the proof of the lemma was added.
- **New entry:** [Average case polyhedral complexity of the maximum stable set problem](average-case-stable-set/index.md) formalizes the reduction behind the lower bounds of Braun, Fiorini and Pokutta for random graphs: a graph that contains a subdivision of the complete graph on t vertices as an induced subgraph has a stable set problem of formulation complexity at least (3/2)^t - 2. The probabilistic statements of the paper are not formalized yet.
- **Updated entries:** [Extended formulations: the core](extended-formulations-core/index.md) now contains the vertex cover problem and the independent set problem of a graph, with their optima and formulation complexities. They were moved from [No small linear program approximates vertex cover within a factor 2 − ε](vertex-cover-linear-programs/index.md), which keeps its statements.
- **New entry:** [On the existence of 0/1 polytopes with high semidefinite extension complexity](semidefinite-extension-complexity-01-polytopes/index.md) formalizes the two existence theorems of Briët, Dadush and Pokutta with explicit constants: 0/1 polytopes in dimension n with semidefinite extension complexity of the order 2^(n/4) / n^(1/4), and polygons with d integral vertices and semidefinite extension complexity of the order (d / log d)^(1/4). The proof is a counting argument that needs no rescaling theorem: PSD factorizations are normalized by traces, and polytopes are described by one separating function for every point outside.
- **Updated entry:** [Symmetric formulations of the spanning-tree polytope](spanning-tree-symmetric-ef/index.md) now compares its symmetric linear programs with the symmetric extensions of [Extended formulations: the core](extended-formulations-core/index.md), in which the group also permutes the inequalities: an extension of the core is such a program, such a program has the same image as an extension of the core on a subset of its inequalities, and so every symmetric extension of the spanning-tree polytope for the symmetric group has at least C(n, 3) inequalities for n ≥ 13.
- **Updated entries:** [Extended formulations: the core](extended-formulations-core/index.md) now contains incidence vectors of graphs, the spanning tree polytope with the action of the permutations of the vertices, the bound on the number of edges of a forest inside a set, and the validity of the subtour inequalities. The objects were moved from [Symmetric formulations of the spanning-tree polytope](spanning-tree-symmetric-ef/index.md), which keeps its statements and now states its former definition of the polytope as a proposition; [An algebraic approach to symmetric extended formulations](algebraic-symmetric-extended-formulations/index.md) now takes them from the core.
- **Updated entries:** [Extended formulations: the core](extended-formulations-core/index.md) now contains the entropy mass of a vector and the formula for the information of a seed in terms of the rank-one terms of a factorization. They were moved from [Information-theoretic approximations of the nonnegative rank](information-theoretic-nonnegative-rank/index.md), which keeps its statements; [Common information and hyperplane separation are incomparable](common-information-hsb/index.md) now takes the formula from the core.
- **Updated entries:** [Extended formulations: the core](extended-formulations-core/index.md) now contains vertex covers and independent sets of a graph. They were moved from [No small linear program approximates vertex cover within a factor 2 − ε](vertex-cover-linear-programs/index.md), which keeps its statements; [Affine reductions for LPs and SDPs](affine-reductions-lp-sdp/index.md) now takes them from the core.
- **Updated entry:** [The matching problem has no small symmetric SDP](matching-symmetric-sdp/index.md) now has the main theorem of the paper. Without any hypothesis: a symmetric SDP formulation of the perfect matching problem on n vertices whose size d satisfies (d+1 choose 2) less than (n choose k) yields a sum of squares refutation of degree 4k − 5 of the matching constraints of every odd clique on at most n/2 vertices. With the degree lower bound of Grigoriev for such refutations as a hypothesis, the size of the formulation is exponential in n. The entry also proves that its count of the degree of a derivation agrees with the one of the paper.
- **Updated entry:** [The matching problem has no small symmetric SDP](matching-symmetric-sdp/index.md) now covers the theorem on low-degree derivations (Theorem 3.9 of the paper): a polynomial of degree d in the edge variables that vanishes on all perfect matchings of a complete graph on an even number of vertices is a combination of the matching constraints in which every term has degree at most 2d − 1. The case of degree one is proved directly, without Edmonds' description of the perfect matching polytope.
- **New entry:** [The matching problem has no small symmetric SDP](matching-symmetric-sdp/index.md) formalizes the first two steps of the proof of Braun, Brown-Cohen, Huq, Pokutta, Raghavendra, Roy, Weitz and Zink: perfect matchings with the same edges inside a small set are conjugate by an even permutation that fixes the set, the functions of a small invariant set of functions on perfect matchings are juntas, and a small symmetric SDP formulation of the matching problem therefore gives sums of squares of juntas for the odd set inequalities. The paper states the junta property for all k below n/2; it fails for k close to n/2, and the entry proves it for 4k at most n.
- **Updated entries:** [Extended formulations: the core](extended-formulations-core/index.md) now contains perfect matchings of a complete graph, the crossing edges and the edges inside a set, with the parity lemma and the bound for odd sets. They were moved from [The matching polytope does not admit fully-polynomial size relaxation schemes](matching-relaxation-schemes/index.md), which keeps its statements.
- **Updated entry:** [Extended formulations: the core](extended-formulations-core/index.md) now defines symmetric SDP formulations of an optimization problem, in which a group permutes rows and columns of the matrices, and proves the sum of squares lemma of Braun, Brown-Cohen, Huq, Pokutta, Raghavendra, Roy, Weitz and Zink: the slack of every instance is a sum of squares of functions in the span of a small invariant set, plus a nonnegative constant.
- **Updated entries:** [Extended formulations: the core](extended-formulations-core/index.md) now contains the objects that several entries share: the matrix of unique disjointness with its rectangle covering bound, the correlation polytope with its relaxation and its dilates, the cut polytope with the covariance map, the rule for faces and projections, PSD factorizations of entrywise squares, and the logarithmic bound on the number of vertices. They were moved from [Exponential lower bounds for polytopes in combinatorial optimization](exponential-lower-bounds-polytopes/index.md), [Common information and unique disjointness](common-information-unique-disjointness/index.md) and [An algebraic approach to symmetric extended formulations](algebraic-symmetric-extended-formulations/index.md), which keep their statements. The entries on the knapsack polytope, on common information and on approximation limits now build on the core alone and no longer on the entry of Fiorini et al.
- **Updated entry:** [An algebraic approach to symmetric extended formulations](algebraic-symmetric-extended-formulations/index.md) now has the semidefinite version of the lower bound through affine combinations of vertices (Theorem 7.3 of the paper), for arbitrary PSD extensions and partitions: the proof does not use the symmetry that the paper assumes.
- **Updated entry:** [An algebraic approach to symmetric extended formulations](algebraic-symmetric-extended-formulations/index.md) now covers Section 4 of the paper: the unit cube with its vertices cut off has an extension with 3n inequalities that is symmetric for every group acting on the coordinates, and every extension of it has at least n − 1 + log₂ n inequalities. The lower bound uses the logarithmic bound: a matrix of LP rank r has at most 2^r columns with different zero patterns, so a polytope with an extension with r inequalities has at most 2^r vertices.
- **Updated entry:** [An algebraic approach to symmetric extended formulations](algebraic-symmetric-extended-formulations/index.md) now has the quadratic lower bound for the spanning tree polytope: every extension that is symmetric under the alternating group has at least n(n − 2)/2 inequalities, for n ≥ 10. Corollary 6.7 of the paper states n(n − 1)/2, but one of the faces in its proof is the whole polytope, and the proof gives n(n − 2)/2.
- **Updated entry:** [An algebraic approach to symmetric extended formulations](algebraic-symmetric-extended-formulations/index.md) now has two more applications of the quadratic lower bound: every extension of the cardinality indicating polytope, and every extension of the Birkhoff polytope, that is symmetric under the alternating group has at least n(n − 1)/2 inequalities, for n ≥ 10 (Corollaries 6.6 and 6.8 of the paper).
- **New entry:** [An algebraic approach to symmetric extended formulations](algebraic-symmetric-extended-formulations/index.md) formalizes the quadratic lower bounds of Braun and Pokutta for extended formulations that are symmetric under the alternating group: a symmetric extension with fewer than n(n − 1)/2 inequalities has only orbits of inequalities of size 1 and n (Theorem 6.1), a polytope with k suitable faces has no symmetric extension with fewer than nk/2 inequalities (Theorem 6.2), and so every symmetric extension of the permutahedron has at least n(n − 1)/2 inequalities (Corollary 6.5). All three need n ≥ 10, a condition that the paper omits; the first fails for n = 5, 7 and 8. The bounds use the new entry on subgroups of small index.
- **Updated entry:** [Symmetric formulations of the spanning-tree polytope](spanning-tree-symmetric-ef/index.md) now has its lower bounds for symmetric linear programs without hypotheses: for n ≥ 13, an affine-symmetric linear program whose image is the spanning-tree polytope has at least C(n, 3) inequalities, and one with fewer inequalities approximates within a factor no better than (3/2)(1 − 1/n). The bounds assumed a theorem on subgroups of small index in the symmetric group; it is now proved in [Subgroups of small index in the symmetric and alternating groups](small-index-subgroups/index.md). The statements with the theorem as a hypothesis are kept.
- **New entry:** [Subgroups of small index in the symmetric and alternating groups](small-index-subgroups/index.md) proves that a group of permutations of n ≥ 10 points whose even permutations have index less than C(n, k) in the alternating group, with 4k ≤ n, contains all even permutations that fix pointwise an invariant set with fewer than k points. This is the group-theoretic step in lower bounds on symmetric extended formulations, and a case of Theorems 5.2A and 5.2B of Dixon and Mortimer. The proof is self-contained on top of Mathlib and includes Bochert's bound: a permutation group without three-cycles has index at least ⌈n/2⌉! in the symmetric group.
- **Updated entry:** [Strong reductions for extended formulations](strong-reductions-extended-formulations/index.md) now proves that the matching problem has no small linear program on a 3-regular graph (Theorem 5.1 of the paper), by a reduction from the matching problem on the complete graph. The theorem is stated in the paper for a range of its parameter that includes a value for which the problem is easy; the entry proves the lower bound for the corrected range and the upper bound at that value.
- **New entry:** [Strong reductions for extended formulations](strong-reductions-extended-formulations/index.md) formalizes the framework of Braun, Pokutta and Roy for fractional optimization problems such as sparsest cut: linear and semidefinite formulations that represent numerator and denominator separately, the factorization theorem for the slack matrix with two rows per instance, and reductions with distortion between fractional problems. The applications of the paper are not formalized yet.
- **Updated entry:** [Affine reductions for LPs and SDPs](affine-reductions-lp-sdp/index.md) now has the two unconditional lower bounds of the paper: linear programs for independent sets in the uniform model with approximation factor ρ need 2^(nρ/8) − 1 inequalities, and maximizing nonnegative k-juntas on n variables needs C(n, k)/2^k inequalities. Both examples are corrected in small points, listed in the errata of the entry.
- **Updated entry:** [Affine reductions for LPs and SDPs](affine-reductions-lp-sdp/index.md) now has the reductions from MaxCUT on graphs of bounded degree to vertex cover and to independent set on the conflict graph, Theorem 5.3 of the paper, for linear and semidefinite programs.
- **New entry:** [Affine reductions for LPs and SDPs](affine-reductions-lp-sdp/index.md) formalizes the simple reductions of Braun, Pokutta and Zink between optimization problems and the reductions from MaxCUT to Max-2-CSP, Max-2-CONJSAT, Max-k-SAT, MaxDICUT, Min-2-CNF deletion and MinUnCUT, for linear and semidefinite programs. The corollary on simple reductions fails as printed in the paper; the entry has a machine-checked counterexample and proves the corrected form. The hardness of MaxCUT itself is not formalized.
- **Errata:** [Common information and unique disjointness](common-information-unique-disjointness/index.md) now proves Corollary 6.4 of the paper for the cube named in its title, the unit cube, with the bound and the range of the paper. The corollary as printed, for every combinatorial cube, fails in dimension three, and its proof needs the fooling set bound for matrices whose rows are shifted by different amounts, which the entry now has. The bound for the cube with the coordinates between minus one and one no longer loses one.
- **Updated entry:** [Extended formulations: the core](extended-formulations-core/index.md) now proves that the LP rank of a matrix is its nonnegative rank, and the SDP rank its PSD rank, when two rows add up to a constant and one of them is not constant. No zero entries are needed. For the slack matrix of a pair whose outer polyhedron has two parallel inequalities, such as a box, this removes the loss of one between the extension complexity of the pair and the nonnegative rank.
- **References:** names with letters the reference lists did not know show correctly (Håstad, not "H\\aastad"), and math in the titles of cited works is typeset as on the page, with its exponents ("within $n^{1-\varepsilon}$", not "n1-ε") and its symbols ("$O(n\log n)$", not "O(n\\log n)").
- **Updated entries:** the earlier entries on extended formulations now use the definitions of [Extended formulations: the core](extended-formulations-core/index.md) in place of their own. The nonnegative rank in [Nonnegative rank of the spanning-tree slack matrix](spanning-tree-min-split/index.md) and in the entries that build on it, the common information in [Common information and hyperplane separation are incomparable](common-information-hsb/index.md), the PSD rank in [SDP hardness of approximation via shifted matching reductions](sdp-hardness-in-p/index.md) and the extension complexity in [Exact LP extension complexity of planar Steiner tree polytopes](planar-steiner-extension-complexity/index.md) are those of the core. The former definitions are now theorems: the nonnegative rank is at most k exactly when there is a factorization with k rank-one summands, the common information is the infimum over the product seeds of the normalized matrix, and the extension complexity is at most m exactly when there is an extension with m inequalities and a list of equations. The statements of these entries read as before.
- **Errata:** the pages of four entries on papers about extended formulations now list the slips of the papers in errata boxes, as the entries on Frank–Wolfe papers do: [Exponential lower bounds for polytopes in combinatorial optimization](exponential-lower-bounds-polytopes/index.md) (the number of vertices of the graph in the proof of Lemma 11; Theorem 7 for n = 0), [The extension complexity of the knapsack polytope](knapsack-extension-complexity/index.md) (the form of the bound in Corollaries 3.6 and 3.8), [Common information and unique disjointness](common-information-unique-disjointness/index.md) (Theorem 4.5 is a lower bound with a loss of one, not an equality; the proof of Corollary 6.4 applies to the cube centred at the origin) and [The matching polytope does not admit fully-polynomial size relaxation schemes](matching-relaxation-schemes/index.md) (the relation between the parameters in Proposition 3.2). The formal statements are unchanged.
- **Updated entry:** [Exact LP extension complexity of planar Steiner tree polytopes](planar-steiner-extension-complexity/index.md), adding the proof that its extension complexity, defined through extensions with finitely many equations in a coordinate space, is the extension complexity of [Extended formulations: the core](extended-formulations-core/index.md), where the polyhedron of an extension is cut out of an affine subspace. The lower bounds of the entry are lower bounds on the extension complexity of the core.
- **Updated entries:** [Common information and hyperplane separation are incomparable](common-information-hsb/index.md) and [SDP hardness of approximation via shifted matching reductions](sdp-hardness-in-p/index.md) now prove that their notions agree with those of [Extended formulations: the core](extended-formulations-core/index.md): the common information of a nonnegative matrix defined through product seeds of the normalized matrix is the common information of the core divided by log 2, so the separations from the hyperplane separation bound hold for the quantity of the core; and a lower bound on the sizes of all PSD factorizations of a matrix is a lower bound on the PSD rank of the core.
- **Updated entry:** [LP hardness of approximation for polynomial-time solvable problems](lp-hardness-in-p/index.md), removing the two outside inputs of the bounds for minimum-cost perfect matching, minimum-cost T-joins and minimum odd cuts. The lower bound on the nonnegative rank of the shifted matching matrix is now the theorem of the entry on relaxation schemes for the matching polytope, carried over from involutions to graphs of degree one, and the certificates of the linear programs exist by the affine form of Farkas' lemma of the core. For every fixed approximation factor, every linear program for these problems on n vertices has at least 2^(cn) - 1 inequalities, without hypotheses. The bound for parity matching still rests on the partition framework of Jia, Svensson and Yuan.
- **Updated entry:** [Nonnegative rank of the spanning-tree slack matrix](spanning-tree-min-split/index.md), adding the proof that the nonnegative rank defined in this entry, which the entries on hardness of linear and semidefinite programs for problems in P, on common information and on symmetric formulations of the spanning-tree polytope use, is the nonnegative rank of [Extended formulations: the core](extended-formulations-core/index.md). The results of the core now apply to the matrices of these entries.
- **Updated entry:** [Extended formulations: the core](extended-formulations-core/index.md), collecting lemmas that the entries on single papers had in common: the rules for the extension complexity of a pair of sets (monotonicity, sets in between, affine images); the reduction theorems from a maximization problem with completeness and soundness guarantees to a minimization or a maximization problem with an approximation factor, for linear and semidefinite formulations; the fact that conditional mutual information depends only on the joint law, also after pushing a distribution forward along a map; and the invariance of the common information given a condition under renaming rows, columns and the values of the condition. The entries on the papers now use these in place of their own copies, and their statements are unchanged. The page lists the entries that build on the core.
- **Updated entry:** [No small linear program approximates vertex cover within a factor 2 − ε](vertex-cover-linear-programs/index.md), adding the upper bound of the paper and the reduction for hypergraphs: every graph on n vertices has a proper colouring such that an independent set meets p colour classes with p² at most 2n, and the resulting linear program with 3n + 1 inequalities approximates independent set within 2√n; and a linear program for the not-equal constraint satisfaction problem over an alphabet of q letters with completeness 1 - 1/q - ε and soundness ε is no larger than one that approximates vertex cover within q - (q² + q) ε in the host hypergraph, whose hyperedges have q vertices.

## 2026-12-01

- **New entry:** [No small linear program approximates vertex cover within a factor 2 − ε](vertex-cover-linear-programs/index.md), formalizing the reductions of the paper of Bazzi, Fiorini, Pokutta and Svensson on top of the core: the reduction theorem for linear programming relaxations, from a maximization problem with completeness c and soundness s to a minimization or maximization problem with an approximation factor; the host graph on the accepting configurations of all one-free-bit predicates of arity k on n variables, with 2 C(n, k) C(2^k, 2) vertices; and the inequalities that a linear program for the one-free-bit constraint satisfaction problem with completeness 1 - ε and soundness ε is no larger than one that approximates vertex cover on the host graph within 2 - 3ε, or independent set within 1/(2ε). The hardness of the constraint satisfaction problem, which rests on Sherali–Adams integrality gaps, is not formalized.
- **Updated entry:** [The matching polytope does not admit fully-polynomial size relaxation schemes](matching-relaxation-schemes/index.md), adding Proposition 3.2 of the paper as a statement about common information: for blocks of q positions with q even and ε below 1 - 4/(q + 3), the common information of the slack matrix of the canonical instance with m blocks, given the frame, the coins and the event that the pair of the matching and the set is allowed, is at least a positive constant times m. The seed distribution of a factorization under this condition is identified with the probability space of independent blocks of the proof.
- **Updated entry:** [The matching polytope does not admit fully-polynomial size relaxation schemes](matching-relaxation-schemes/index.md), adding the matching problem with all graphs as objective functions: the matching number as a maximum, the reduction from the problem on odd sets, the lower bound 2^(cn) - 1 on the number of inequalities of every linear program that approximates the matching problem within the factor 1 - ε/n, and the nonexistence of a fully polynomial-size relaxation scheme: no bound C (n + 1/ε)^d holds for the approximation factors 1 - ε. For ε = 0 the entry now also derives the theorem of Rothvoß that the perfect matching polytope has extension complexity at least 2^(cn). With this, Theorem 3.1 of the paper is covered.
- **New entry:** [The matching polytope does not admit fully-polynomial size relaxation schemes](matching-relaxation-schemes/index.md), formalizing the lower bound of the paper of Braun and Pokutta on top of the core: for every 0 ≤ ε below 1, the matrix with the entries (|δ(U) ∩ M| - 1 + ε)/2 for the perfect matchings M and the odd sets U of the complete graph on n vertices has nonnegative rank at least 2^(cn) for all large even n, which for ε = 0 is the theorem of Rothvoß. Consequently the matching problem restricted to perfect matchings and complete graphs on odd sets, with the guarantees (|U| - 1 + ε)/2, has formulation complexity between 2^(cn) - 1 and 2^n. The proof follows the paper: a factorization gives a seed, the information of the seed adds up over blocks of constant size, and in each block the pairs with almost uniform conditional distributions carry too little probability; Pinsker's inequality is replaced by an inequality with square roots.
- **Updated entry:** [Information-theoretic approximations of the nonnegative rank](information-theoretic-nonnegative-rank/index.md), adding the dual approach: a formula for the information of the seed of a factorization in terms of its rank-one terms, the lower bound of the dual characterization of Witsenhausen, the additivity of common information for tensor powers, and the exact common information of the disjointness matrix of an n-element set, (2/3) n ln 2 nats, proved through an explicit factorization with two terms and the dual witnesses for one element.
- **New entry:** [Information-theoretic approximations of the nonnegative rank](information-theoretic-nonnegative-rank/index.md), formalizing first results of the paper of Braun, Jain, Lee and Pokutta on top of the core: common information is additive under tensoring, C[M ⊗ N] = C[M] + C[N] for nonnegative matrices that are not zero; the information of a seed about row and column exceeds the internal information by the mutual information of row and column; and every nonnegative matrix with entry 1 at disjoint pairs of subsets of an n-element set and 0 at pairs with exactly one common element has common information at least n ln(3/2) given that row and column are disjoint, hence nonnegative rank at least (3/2)^n.
- **New entry:** [Approximation limits of linear programs (beyond hierarchies)](approximation-limits-linear-programs/index.md), formalizing the paper of Braun, Fiorini, Pokutta and Steurer on top of the core: the least size of a linear program that approximates a problem within a factor ρ is the LP rank of the slack matrix of the pair of the feasible solutions and the dilated polyhedron of the admissible objective functions; every polyhedron between the cut polytope and any of its dilates has exponential extension complexity; for the linear encoding of the maximum clique problem the unit box approximates within the factor n with 2n² inequalities, while every approximation within ρ has extension complexity at least 2^(n/(8ρ)) - 1; and there is a set with a semidefinite extension of size n + 1 whose polyhedral approximations in the entrywise ℓ₁-norm have the same lower bound. The bound on the nonnegative rank is the one of the entry on common information and unique disjointness.
- **Updated entry:** [Common information and unique disjointness](common-information-unique-disjointness/index.md), adding the information-theoretic fooling set method: the entropy of a distribution is at most ln 2 times the sum of the square roots of the products of two different probabilities, the resulting lower bound on the mutual information of a uniform random variable through Hellinger distances, the bound on the nonnegative rank from finitely many positive entries whose crossed entries are small, its form for shifts of a matrix with a fooling set, and as an example the polyhedra between the cube [-1, 1]^n and its dilates.
- **New entry:** [Common information and unique disjointness](common-information-unique-disjointness/index.md), formalizing the main results of the paper of Braun and Pokutta on top of the core: Lin's inequality for the entropy of a bit, its form with the Hellinger distance, the cut-and-paste property of nonnegative factorizations, and the lower bound ln 2 · εn/8 on the common information of every nonnegative matrix with entry 1 at disjoint pairs of subsets of an n-element set and 1 - ε at pairs with one common element, given n fair coins that forbid each element in the row or in the column. It follows that the matrices with entries ρ and ρ - 1 at these places have nonnegative rank at least 2^(n/(8ρ)), and that every polyhedron between the correlation polytope and the dilate by ρ of its relaxation has extension complexity at least 2^(n/(8ρ)) - 1.
- **New entry:** [The extension complexity of the knapsack polytope](knapsack-extension-complexity/index.md), formalizing the note of Pokutta and Van Vyve: for every N ≥ 2 there are 0-1 and unbounded knapsack polytopes with N items and extension complexity at least (3/2)^⌊√(N/2)⌋. A system of equations for the vertices of the correlation polytope is aggregated into one knapsack equation with weights that have no integer relation, and the resulting face of the knapsack polytope projects onto the correlation polytope.
- **Updated entry:** [Distributional lower bounds for randomized linear-oracle optimization](distributional-linear-oracle-lower-bounds/index.md), adding the remark of the paper that Frank–Wolfe is a method of the model, as a corollary: for every measurable step-size rule, Frank–Wolfe started at $0$ makes Frank–Wolfe runs in the sense of [Frank–Wolfe: the core](frank-wolfe-core/index.md), and on some instance its iterate after $T$ steps has gap at least $b_T$.
- **Updated entry:** [Exponential lower bounds for polytopes in combinatorial optimization](exponential-lower-bounds-polytopes/index.md), adding one-way quantum protocols: a protocol that computes a matrix in expectation is a PSD factorization, a PSD factorization of size r gives a protocol with messages of dimension r + 1, the resulting link to semidefinite extensions, and a protocol with messages of dimension n + 2 for the matrix of the entry. With the core, every numbered result of the paper is now covered except the classical half of Theorem 18.
- **Updated entry:** [Distributional lower bounds for randomized linear-oracle optimization](distributional-linear-oracle-lower-bounds/index.md) now states its hard family with the notions of [Frank–Wolfe: the core](frank-wolfe-core/index.md): the feasible sets are compact, convex and $(\alpha/2, 2)$-uniformly convex with diameter $D$, the objective is $L$-smooth and $L$-strongly convex with a unique minimizer and a common minimum value, and the oracle answers with the value, the gradient and a linear minimization oracle (Lemmas 2.2, 2.3 and 2.6 and Remark 2.4, newly formalized). The three main statements take feasibility as membership in the feasible set and the gap against any minimizer, with the threshold $b_T = cLD^2/(T+1)^2$ in all three; they are equivalent to the previous ones. The entry's own definitions of strongly convex sets, linear minimizers and quadratic models are removed, and an AI use statement is added.
- **Updated entry:** [Exponential lower bounds for polytopes in combinatorial optimization](exponential-lower-bounds-polytopes/index.md), adding the traveling salesman polytope: the reduction from satisfiability to Hamiltonian cycles, which gives a face of the traveling salesman polytope on 39n² - 15n vertices that projects onto the correlation polytope, the monotonicity of the extension complexity in the number of vertices, and the lower bound (3/2)^⌊√(n/39)⌋ for n ≥ 39 vertices.
- **Updated entry:** [Frank–Wolfe: the core](frank-wolfe-core/index.md), adding rules for uniformly convex sets: intersections and scaling, closed balls of inner product spaces, and, for convex sets, uniform convexity of order two as strong convexity in the sense of Garber and Hazan. [Frank–Wolfe oracle complexity with prescribed set smoothness](frank-wolfe-prescribed-smoothness/index.md) now takes its linear minimization oracle and the scaling of uniformly convex sets from the core; its statements are unchanged.
- **Updated entry:** [The pivoting framework: Frank–Wolfe with active set size control](frank-wolfe-pivoting/index.md) now builds on [Frank–Wolfe: the core](frank-wolfe-core/index.md) and [Blended pairwise conditional gradients: BPCG and LazyBPCG](blended-pairwise-conditional-gradients/index.md): states and updates are weighted active sets of the core, every BPCG step over the simplex is a blended pairwise step (exact line search satisfies Assumption 1), and Theorem 9.3 holds for the runs of BPCG, as the paper states it for Algorithm 7 with line search. **Correction:** in the formal definition of the blended pairwise step, the step size of the Frank–Wolfe branch was a natural number, so only the step sizes 0 and 1 were allowed; it is now any real number in [0, 1], and Lemma 9.1 and Theorem 9.3 hold for this larger class of steps.
- **Updated entry:** [Exponential lower bounds for polytopes in combinatorial optimization](exponential-lower-bounds-polytopes/index.md), adding stable set polytopes: the graph on 2n² vertices whose stable set polytope has a face that projects onto the correlation polytope, monotonicity under induced subgraphs, and for every n ≥ 2 a graph on n vertices whose stable set polytope has extension complexity at least (3/2)^⌊√(n/2)⌋.
- **New entry:** [Exponential lower bounds for polytopes in combinatorial optimization](exponential-lower-bounds-polytopes/index.md), formalizing the paper of Fiorini, Massar, Pokutta, Tiwary and de Wolf on top of the core: the matrix with entries (1 - |a ∩ b|)², whose support needs (3/2)^n rectangles by the argument of Kaibel and Weltge, the resulting lower bound (3/2)^n on the extension complexity of the correlation polytope and of the cut polytope on n + 1 vertices, the covariance map between the two polytopes, PSD factorizations of entrywise squares with the separation of the nonnegative rank from the PSD rank, and semidefinite extensions of size dim + 1 for polytopes with a 0/1 slack matrix.
- **Comments and privacy:** the comments under an entry load only when you click "Load comments"; before that, nothing is sent to giscus or GitHub. Pages no longer load fonts, stylesheets or scripts from other sites (jsDelivr, cdnjs): KaTeX, for the math, now comes from this site, and validation refuses anything in an entry that would load from another site. See [Privacy](#privacy) on the About page.
- **Updated entry:** [Frank–Wolfe oracle complexity with prescribed set smoothness](frank-wolfe-prescribed-smoothness/index.md) now links its paper, *Smoothness of the Feasible Set Does Not Accelerate Linear-Oracle Methods* (arXiv:2611.39621).
- **Updated entry:** [Extended formulations: the core](extended-formulations-core/index.md), adding the extension of Balas for the convex hull of a union of two sets without half-lines, with the fact that polytopes contain none, and the bound on the rank of a matrix by its PSD rank.
- **Updated entry:** [Extended formulations: the core](extended-formulations-core/index.md), adding symmetric formulations: symmetric LP factorizations, formulations and extensions for a group acting on rows, columns and inequalities, the factorization theorem for symmetric formulations by averaging, equivariant sections, and the certificate of Braun and Pokutta against small symmetric extensions.
- **Updated entry:** [Extended formulations: the core](extended-formulations-core/index.md), adding entropy and mutual information for finite random variables, with strong subadditivity, the chain rules, data processing, conditional independence and the direct sum inequality, and the common information of a matrix given a condition, with the bound by the logarithm of the nonnegative rank.
- **Updated entry:** [Extended formulations: the core](extended-formulations-core/index.md), adding optimization problems with completeness and soundness guarantees: their slack matrix, LP and SDP formulations and the formulation complexity, the factorization theorem for formulation complexity, its form for linear encodings as the extension complexity of a pair, and reductions between problems, affine and with distortion, each also stated for matrices.
- **Updated entry:** [Extended formulations: the core](extended-formulations-core/index.md), adding the semidefinite side: PSD rank and SDP rank, a Farkas lemma for spectrahedra that needs no strictly feasible point, SDP formulations and PSD extensions, and the factorization theorem for semidefinite formulations of matrices, pairs and polytopes.
- **Updated entry:** [Extended formulations: the core](extended-formulations-core/index.md), adding the rules for the nonnegative rank under transposition, sums, products, Kronecker and Hadamard products, and the standard lower bounds: the rank, the rectangle covering number with fooling sets and the weighted covering bound, and the hyperplane separation bound.
- **New entry:** [Extended formulations: the core](extended-formulations-core/index.md), the shared foundation for the entries on extended formulations: Farkas' lemma and linear programming duality, nonnegative rank and LP rank, LP formulations and extensions, and the factorization theorem for matrices, for pairs and for polytopes (Yannakakis' theorem).

## 2026-11-29

- **Updated entry:** [Curvature-dependent lower bounds for Frank–Wolfe](frank-wolfe-curvature-lower-bounds/index.md), adding a widget for the slow regime on the p-norm balls: the scaled gap against the limit of Theorem 4, the tracking of Proposition 13, and the rates for several exponents.
- **Updated entry:** [Lower bounds for Frank–Wolfe on strongly convex sets](frank-wolfe-strongly-convex-lower-bound/index.md), adding a widget for the construction of Theorem 6: the slow trajectory between the bounds, and the same run computed forward with a chosen number of bits.
- **Updated entry:** [Frank–Wolfe: the core](frank-wolfe-core/index.md), adding the restart lemma (a sequence that at each step restarts below a threshold or contracts). The affine-invariant and log-adaptive open-loop entries use it, and the step lemmas under growth conditions are now proved once, for arbitrary step sizes.
- **Updated entry:** [Frank–Wolfe: the core](frank-wolfe-core/index.md), adding the dual-bound accounting for lazy methods (negative answers, drop steps and good steps, with a sublinear and a linear rate). The six lazy rate proofs of the improvements and blended pairwise entries now use it.
- **Updated entry:** [Frank–Wolfe: the core](frank-wolfe-core/index.md), adding the scaling inequalities (from a ball in the feasible region, over uniformly convex sets, and at relatively interior minimizers under an error bound) and co-coercivity, and hosting the smoothness of the squared p-norm. The block-iterative, Carathéodory and restarting entries no longer depend on the introduction or the open-loop entry for these.
- **Updated entry:** [Frank–Wolfe: the core](frank-wolfe-core/index.md), adding the one-step bound of a run and the open-loop recursion for general parameters, together with shared lemmas on geometric contraction and on the Frank–Wolfe gap of the open-loop recursion. Nine entries now use these instead of their own inductions, and alternating linear minimization no longer depends on the introduction entry.
- **New entry:** [The exact worst-case asymptotic rate of Nesterov acceleration](nesterov-exact-rate/index.md), formalizing the common-circle reduction and the exact squared-distance factor in both worst-case rate orders, with attainment on one fixed objective and two interactive illustrations.
- **Updated entry:** [Frank–Wolfe: the core](frank-wolfe-core/index.md), adding weighted active sets with the Frank–Wolfe, away and pairwise updates of the weights, and drop-step accounting. The away-step, blended pairwise, improvements, open-loop, restarting and self-concordant entries now use these instead of their own copies.
- **Updated entry:** [Frank–Wolfe: the core](frank-wolfe-core/index.md), adding short-step runs and runs with exact line search, with the facts that exact line search and the short step both give short-step runs. The runs of Beyond short steps, the sharpness of the improvements entry and the line-search runs of the curvature entry are now these core definitions, and the lower bound on strongly convex sets no longer depends on the curvature entry.
- **Updated entry:** [Lower bounds for Frank–Wolfe on strongly convex sets](frank-wolfe-strongly-convex-lower-bound/index.md), adding the backward dynamics and the stable trajectory (Definition 10, Lemmas 11–15), the lower bound of Theorem 6 with explicit constants, also for general strong convexity and diameter, and Corollaries 16 and 17, which extends the bound to every ellipsoid.
- **New entry:** [Lower bounds for Frank–Wolfe on strongly convex sets](frank-wolfe-strongly-convex-lower-bound/index.md), formalizing the dynamics of Frank–Wolfe with exact line search on the projection onto the Euclidean unit ball.
- **Updated entry:** [Frank–Wolfe oracle complexity with prescribed set smoothness](frank-wolfe-prescribed-smoothness/index.md), adding that the bodies of the main lower bound can be chosen strongly convex, with moduli of uniform convexity that are positive but at most $\beta/(10^8(T+1))$, for arbitrary and for feasible outputs.

## 2026-11-28

- **Updated entry:** [The pivoting framework: Frank–Wolfe with active set size control](frank-wolfe-pivoting/index.md), adding the active set identification of the blended pairwise algorithm over the simplex (Lemmas 9.1 and 9.2, Theorem 9.3).
- **New entry:** [The pivoting framework: Frank–Wolfe with active set size control](frank-wolfe-pivoting/index.md), formalizing the active set cleanup and the invariants of the pivoting meta algorithm, with two corrections.
- **Updated entry:** [Splitting the conditional gradient algorithm](splitting-conditional-gradient/index.md), adding the convergence analysis for nonconvex objectives (Theorem 3.6: the rate of the averaged gaps and stationarity of the limit points).
- **Updated entry:** [Splitting the conditional gradient algorithm](splitting-conditional-gradient/index.md), adding the convergence analysis for convex objectives (Lemmas 3.2 and 3.5, Theorem 3.3 corrected from the first iteration on).
- **New entry:** [Splitting the conditional gradient algorithm](splitting-conditional-gradient/index.md), formalizing the product-space reformulation and the penalized problems behind the split conditional gradient algorithm of Woodstock and Pokutta.
- **Updated entry:** [Flexible block-iterative analysis for Frank–Wolfe](frank-wolfe-block-iterative/index.md), adding the adaptive variant that estimates the smoothness constant (Remark 2.1 and Theorem 2.2).
- **Updated entry:** [Flexible block-iterative analysis for Frank–Wolfe](frank-wolfe-block-iterative/index.md), adding the progress estimate over a window of iterations and the convergence of short-step block-coordinate Frank–Wolfe, at the rate O(K/n) for convex and O(1/√n) for the Frank–Wolfe gap of nonconvex objectives.
- **New entry:** [Flexible block-iterative analysis for Frank–Wolfe](frank-wolfe-block-iterative/index.md), formalizing the tools of the analysis of block-coordinate Frank–Wolfe by Braun, Halbey, Pokutta and Woodstock: partial Frank–Wolfe gaps, the Huber perspective and its recursion, and examples where componentwise step sizes fail to converge.
- **Updated entry:** [Greedy adapts to sharpness](greedy-submodular-sharpness/index.md), adding dynamic sharpness (Theorems 2 and 4, for every k), the guarantee as a function of its parameters, linear functions (Proposition 2), and counterexamples correcting Lemma 1 (3) and Proposition 4.
- **New entry:** [Greedy adapts to sharpness](greedy-submodular-sharpness/index.md), formalizing the guarantees of Torrico, Singh and Pokutta for the greedy algorithm on sharp monotone submodular functions, which improve the classical factor 1 - 1/e, together with the classical factor itself, and adding the topic Submodular optimization.
- **New entry:** [Dual prices for Frank–Wolfe algorithms](frank-wolfe-dual-prices/index.md), formalizing the note of Braun and Pokutta: dual prices of the linear subproblem certify optimality, the Frank–Wolfe gap is the complementarity gap, and at approximately optimal points dual prices measure the change of the optimal value under a change of the right-hand side.
- **New entry:** [Alternating linear minimization](alternating-linear-minimization/index.md), formalizing von Neumann's alternating projections with an explicit rate and the alternating linear minimizations of Braun, Pokutta and Weismantel, which need only linear minimization oracles: the primal and dual gap bounds for the agnostic step sizes, two certificates of disjointness, and exact recovery for polytopes.
- **Updated entry:** [Curvature-dependent lower bounds for Frank–Wolfe](frank-wolfe-curvature-lower-bounds/index.md), adding the boundary case p = 3 of Theorems 4 and 5 and Propositions 13 and 14, through the fixed-point curve of Proposition 10 and the contraction of Lemma 12, so that the lower bounds hold for every p ≥ 3 as in the paper.
- **Updated entry:** [Curvature-dependent lower bounds for Frank–Wolfe](frank-wolfe-curvature-lower-bounds/index.md), adding the lower bounds of Theorems 4 and 5 with exact constants for p above 3, together with the tracking of the slow regime and the contraction law (Propositions 13 and 14).
- **New entry:** [Curvature-dependent lower bounds for Frank–Wolfe](frank-wolfe-curvature-lower-bounds/index.md), formalizing the setting of the lower bounds of Halbey, Roux and Pokutta: the linear minimization oracle of ℓp-balls, confinement, one step in closed form, the slow start and the power transform to Hölderian error bounds.
- **Updated entry:** [Oracle complexity of nonsmooth convex optimization via information theory](nonsmooth-oracle-complexity/index.md), adding the lower bounds over ℓp-balls in the large-scale and low-scale cases (Section V, with an erratum for p below 2), the maximal oracle (Lemma VI.2) and the bounds in probability of Lemma III.1 (corrected) and Proposition III.3.
- **Updated entry:** [Oracle complexity of nonsmooth convex optimization via information theory](nonsmooth-oracle-complexity/index.md), adding the lower bound over the box (Section IV.B) and the locality of the oracles; the one-dimensional oracle now answers a one-sided derivative.
- **Updated entry:** [Oracle complexity of nonsmooth convex optimization via information theory](nonsmooth-oracle-complexity/index.md), adding the one-dimensional lower bound for nonsmooth convex optimization (Section IV.A), with a correction to Lemma IV.3.
- **Updated entry:** [Restarting Frank–Wolfe under Hölderian error bounds](frank-wolfe-restarting/index.md), adding fractional Frank–Wolfe with interior minimizers (Section 7) and the appendices, with a correction to Lemma B.1.
- **Updated entry:** [Restarting Frank–Wolfe under Hölderian error bounds](frank-wolfe-restarting/index.md), adding the analysis under Hölder smoothness (Section 6) and the robustness of the schedule parameter (Proposition 5.3).
- **Updated entry:** [Oracle complexity of nonsmooth convex optimization via information theory](nonsmooth-oracle-complexity/index.md), adding the string guessing problem (Proposition III.3).
- **New entry:** [Oracle complexity of nonsmooth convex optimization via information theory](nonsmooth-oracle-complexity/index.md), formalizing the information-theoretic lower bound on the expected number of queries and oracle emulation of Braun, Guzmán and Pokutta.
- **Updated entry:** [Restarting Frank–Wolfe under Hölderian error bounds](frank-wolfe-restarting/index.md), adding fractional away-step Frank–Wolfe with its burn-in phase and the rate of scheduled restarts (Propositions 4.1 and 4.2, Theorem 5.1).
- **New entry:** [Restarting Frank–Wolfe under Hölderian error bounds](frank-wolfe-restarting/index.md), formalizing the strong Wolfe gap bounds and the rate of vanilla Frank–Wolfe over strongly convex sets of Kerdreux, d'Aspremont and Pokutta.
- **Updated entry:** [Linear convergence of Frank–Wolfe over product polytopes](frank-wolfe-product-polytopes/index.md), adding the pyramidal width of a product of any number of polytopes (Corollary A.3, with the exact value).
- **Note under the title:** an entry can say where it comes from, e.g. the paper or book it formalizes, in a line below the arXiv link (`note` in `contribution.yml`), also on its abstract page and in `lemmata.json`.
- **Entry lists:** the start page and the subject, topic and author pages show the newest 100 entries; their search, filters and order cover the whole archive, 100 per page, best matches first while searching. Abstracts are shown on request. Every entry is also listed under the month it was published in, linked below the start page's list.
- **`lemmata.json`, schema version 2:** each computation that a result relies on is listed once under its entry, and the result names it; the claims themselves are in the release's `verification.json`. The file is a tenth of its former size.

## 2026-11-27

- **Updated entry:** [Frank–Wolfe over uniformly convex sets](frank-wolfe-uniformly-convex-sets/index.md), adding the examples of uniformly convex sets (Lemma 4.2 and corrected Lemmas D.2 and D.3), with an erratum for the constants of Lemmas D.2 and D.3.
- **Updated entry:** [Frank–Wolfe over uniformly convex sets](frank-wolfe-uniformly-convex-sets/index.md), adding the rates under the local scaling inequality (Lemma 2.7 and a corrected Theorem 2.5), with an erratum for the linear rates of Theorems 2.2 and 2.5.
- **Updated entry:** [Frank–Wolfe over uniformly convex sets](frank-wolfe-uniformly-convex-sets/index.md), adding the regret of follow the leader for online linear optimization (Lemma 3.2 and Theorem 3.1).
- **New entry:** [Frank–Wolfe over uniformly convex sets](frank-wolfe-uniformly-convex-sets/index.md), formalizing the local scaling inequality and the rates under Hölderian error bounds of Kerdreux, d'Aspremont and Pokutta.
- **Updated entry:** [The approximate Carathéodory problem via Frank–Wolfe](frank-wolfe-approximate-caratheodory/index.md), adding the cardinality bounds over uniformly convex sets (Corollaries 5.4, 5.5 and 7.2).
- **Updated entry:** [Affine-invariant accelerated rates for Frank–Wolfe with open-loop step-sizes](frank-wolfe-affine-invariant-open-loop/index.md), adding the results for minimizers in the relative interior of a face of a polytope (Proposition 5.4, Corollary 5.5 and Lemmas 5.6 and 5.7).
- **Updated entry:** [Linear convergence of Frank–Wolfe over product polytopes](frank-wolfe-product-polytopes/index.md), adding Lemma 4.3 and Corollary 4.4, by which the pyramidal width equals its affine variant, and the exact pyramidal width of a product of two polytopes (Theorem 4.5).
- **Updated entry:** [Frank–Wolfe with simple steps for generalized self-concordant functions](frank-wolfe-generalized-self-concordant/index.md), adding blended pairwise conditional gradients with backtracking and its linear rate over polytopes (Theorem 3.2).
- **Updated entry:** [Frank–Wolfe with simple steps for generalized self-concordant functions](frank-wolfe-generalized-self-concordant/index.md), adding away-step Frank–Wolfe with backtracking and its linear rate over polytopes (Theorem 3.2).
- **Updated entry:** [Frank–Wolfe with simple steps for generalized self-concordant functions](frank-wolfe-generalized-self-concordant/index.md), adding Frank–Wolfe with backtracking and its improved rates for an interior minimizer and over uniformly convex sets (Theorems 2.11, 2.15 and 2.16), with an erratum for the contraction lemma (Lemma 2.14).
- **New entry:** [Frank–Wolfe with simple steps for generalized self-concordant functions](frank-wolfe-generalized-self-concordant/index.md), formalizing the monotonic Frank–Wolfe algorithm of Carderera, Besançon and Pokutta and its O(1/t) rates for the primal gap and the Frank–Wolfe gap, under the local descent property that generalized self-concordance provides.
- **Updated entry:** [Linear convergence of Frank–Wolfe over product polytopes](frank-wolfe-product-polytopes/index.md), adding facets, the vertex-facet distance and its value for a product of two polytopes (Proposition 4.7).
- **Updated entry:** [Linear convergence of Frank–Wolfe over product polytopes](frank-wolfe-product-polytopes/index.md), adding the upper bound for the pyramidal width of a product (Theorem 4.5) and the linear rate of away-step Frank–Wolfe over a product of two polytopes under quadratic growth (Proposition 4.8).
- **Updated entry:** [Linear convergence of Frank–Wolfe over product polytopes](frank-wolfe-product-polytopes/index.md), adding the affine pyramidal width and the lower bound for the pyramidal width of a product of two polytopes (Theorem 4.5), with a separation lemma for affine hulls and convex hulls.
- **New entry:** [Linear convergence of Frank–Wolfe over product polytopes](frank-wolfe-product-polytopes/index.md), formalizing the objective of the approximate feasibility problem for an intersection of polytopes from the paper by Iommazzo, Martínez-Rubio, Criado, Wirth and Pokutta (convex, 1-smooth and 1-PL) and the bounds on the pyramidal width formula of a product.
- **Updated entry:** [The approximate Carathéodory problem via Frank–Wolfe](frank-wolfe-approximate-caratheodory/index.md), adding the sparsity of Frank–Wolfe iterates and the cardinality bounds for short steps, for targets in the relative interior and for approximate projections onto strongly convex sets (Corollaries 5.1, 5.3 and 7.1).
- **New entry:** [The approximate Carathéodory problem via Frank–Wolfe](frank-wolfe-approximate-caratheodory/index.md), formalizing the objective of the paper by Combettes and Pokutta (differentiable, convex, smooth, gradient dominated and sharp in the ℓp-norm, with the derivative identified via Hölder's inequality) and its Hadamard lower bound, for which the entry supplies a proof.
- **New entry:** [Log-adaptive open-loop step-sizes for Frank–Wolfe](frank-wolfe-log-adaptive-open-loop/index.md), formalizing the paper by Wirth, Peña and Pokutta: the strengthened cumulative-product bound for adaptive open-loop step sizes (corrected to the range in which it holds), the rates under strong and weak growth, and the log-adaptive step sizes with rates Õ(t^(−1/(1−r))) and Õ(t^(−1/(1−r)) + t^(−2)).
- **Updated entry:** [Affine-invariant accelerated rates for Frank–Wolfe with open-loop step-sizes](frank-wolfe-affine-invariant-open-loop/index.md), adding the sufficient conditions for the growth properties (Propositions 2.8, 3.6, 4.3 and 5.3) and errata for Lemma 2.10 and Example 4.4.
- **Updated entry:** [Affine-invariant accelerated rates for Frank–Wolfe with open-loop step-sizes](frank-wolfe-affine-invariant-open-loop/index.md), adding the rates under weak growth (Theorem 4.1 with its dichotomy, Lemma 4.2) and under (relaxed) gaps growth (Theorems 5.1 and 5.2).
- **New entry:** [Affine-invariant accelerated rates for Frank–Wolfe with open-loop step-sizes](frank-wolfe-affine-invariant-open-loop/index.md), formalizing the measures of optimality and Section 3 of the paper by Wirth, Peña and Pokutta: under strong growth, the best duality gap and the smallest Frank–Wolfe gap converge at the rates O(1/t), O(t^(−ℓ)) and O(t^(−ℓ+ε) + t^(−1/(1−r))), with the telescoping bounds for the step sizes.
- **Updated entry:** [Acceleration of Frank–Wolfe algorithms with open-loop step-sizes](frank-wolfe-open-loop-acceleration/index.md), adding Section 4: active set identification, scaling inequalities at the boundary and from strong convexity, the decay of the distance to the optimal face, and the rate O(1/t²) for a minimizer in the relative interior of a face of a polytope (Lemmas 4.1 to 4.4, Theorem 4.5); with Sections 3 and 5 this completes the entry apart from kernel herding.
- **Updated entry:** [Acceleration of Frank–Wolfe algorithms with open-loop step-sizes](frank-wolfe-open-loop-acceleration/index.md), adding Section 5: decomposition-invariant pairwise Frank–Wolfe with the step sizes 8/(t+8) rounded down to powers of 1/2 (Proposition 5.2, Theorem 5.3) and away-step Frank–Wolfe with open-loop step sizes and a count of progress steps (Lemmas 5.5 and 5.6, Proposition 5.7, Theorem 5.9), with an erratum for the first iterate of Algorithm 4.
- **New entry:** [Acceleration of Frank–Wolfe algorithms with open-loop step-sizes](frank-wolfe-open-loop-acceleration/index.md), formalizing Section 3 of the paper by Wirth, Kerdreux and Pokutta: the rate 8Lδ²/(t+3) for the step sizes 4/(t+4), the sequence lemma, and accelerated rates when the minimizers lie in the relative interior, when the gradients are bounded away from zero on a uniformly convex set, and under a Hölderian error bound on a uniformly convex set, with an erratum for the scaling inequality of Lemma 3.2.
- **Updated entry:** [Frank–Wolfe: the core](frank-wolfe-core/index.md), adding Frank–Wolfe runs with arbitrary tie-breaking and step sizes, smoothness over the feasible region, Hölderian error bounds and strong convexity, with the progress bound of a run, the scaling inequality of an error bound and the quadratic growth of strongly convex functions.
- **Updated entry:** [Frank–Wolfe oracle complexity with prescribed set smoothness](frank-wolfe-prescribed-smoothness/index.md) now checks the finite optimal-order corollary, the little-o rate on a fixed norm-compact set, and a fixed-distribution lower bound with unique Hilbert-space oracle replies. For each jointly measurable randomized anytime method, one body gives infinitely many failures with probability at least $1/5$.
- **Updated entry:** [Frank–Wolfe oracle complexity with prescribed set smoothness](frank-wolfe-prescribed-smoothness/index.md): the widget also covers the fixed Hilbert-space example (Frank–Wolfe between the bounds $31/(256(t+1))$ and $2(15/4)^2/(t+2)$, and the single vertical call), plots every method against the number of oracle calls, and computes the optimal value of the body with perturbed vertices accurately; the widget section moves below the Hilbert-space section.
- **Updated entry:** [An information diffusion Fano inequality](information-diffusion-fano/index.md), adding the Fano inequality for independent samples (Corollary 2.4, with an erratum), which completes the entry.
- **Updated entry:** [An information diffusion Fano inequality](information-diffusion-fano/index.md), adding entropy for finite random variables, `I(X; X̂) = H(X) - H(X | X̂)` and the entropy versions of the Fano inequality (Corollaries 2.3 and 2.5).
- **Updated entry:** [An information diffusion Fano inequality](information-diffusion-fano/index.md), adding Rényi divergences and Proposition 2.1 for orders α ≠ 1, with an erratum for α < 1.
- **New entry:** [An information diffusion Fano inequality](information-diffusion-fano/index.md), formalizing the note by Braun and Pokutta: the information diffusion inequality for relative entropy (Proposition 2.1), the Fano inequality for arbitrary relations (Proposition 2.2) and the distance-based and continuous Fano inequalities (Corollaries 2.6 and 2.7).
- **Updated entry:** [Frank–Wolfe oracle complexity with prescribed set smoothness](frank-wolfe-prescribed-smoothness/index.md) adds two kernel-checked Hilbert-space results. One fixed body gives sharp inverse-time error for gradient queries. Each deterministic arbitrary-query strategy also has a single smooth, unique-oracle body that is hard at every budget.
- **Updated entry:** [Lazifying conditional gradient algorithms: LCG, LPCG and parameter-free LCG](lazifying-conditional-gradients/index.md), adding weak separation through augmentation (Proposition 6.1).
- **Updated entry:** [Lazifying conditional gradient algorithms: LCG, LPCG and parameter-free LCG](lazifying-conditional-gradients/index.md), adding lazy pairwise conditional gradients on simplex-like polytopes (Theorem 3.2, with two errata).
- **New entry:** [Lazifying conditional gradient algorithms: LCG, LPCG and parameter-free LCG](lazifying-conditional-gradients/index.md), formalizing the paper by Braun, Pokutta and Zink: weak separation, lazy conditional gradients (Theorem 3.1) and the parameter-free variant (Theorem 4.2, Corollary 4.3).
- **Updated entry:** [Conditional gradient methods: away-step, fully-corrective and pairwise Frank–Wolfe](away-step-frank-wolfe/index.md), adding decomposition-invariant pairwise Frank–Wolfe on simplex-like polytopes (Theorem 3.8 with the rate of its proof, and two errata).
- **Updated entry:** [Conditional gradient methods: AdaFW, LazyFW, LazyAFW, NEP-FW and BCG](conditional-gradient-improvements/index.md), adding away-step Frank–Wolfe under sharpness for θ < 1/2 (Corollary 3.33) and the gradient dominated property of sharp functions (Lemma 3.35).
- **Updated entry:** [Frank–Wolfe oracle complexity with prescribed set smoothness](frank-wolfe-prescribed-smoothness/index.md): the exposition is rewritten in standard terms, and six exported Lean declarations are renamed to match: `lower_bound_vertex_lmo`, `symmetric_thickening_reveals`, `tangent_balls_linear_rate`, `vertexLMO`, `Upper.innerFrankWolfe` and `Joint.projectedGradientRun` (formerly `lower_bound_vertex_rule`, `symmetric_bulge_reveals`, `joint_linear_rate`, `vertexOracle`, `Upper.quadraticMethod` and `Joint.jointRun`). The statements are unchanged.
- **Updated entry:** [Conditional gradient methods: AdaFW, LazyFW, LazyAFW, NEP-FW and BCG](conditional-gradient-improvements/index.md), adding the simplex descent step (Lemma 3.45).
- **Updated entry:** [Conditional gradient methods: AdaFW, LazyFW, LazyAFW, NEP-FW and BCG](conditional-gradient-improvements/index.md), adding blended conditional gradients for strongly convex objectives (Theorem 3.42, with explicit constants).
- **Updated entry:** [Blended pairwise conditional gradients: BPCG and LazyBPCG](blended-pairwise-conditional-gradients/index.md), adding lazified BPCG for strongly convex objectives (Theorem 3.6, case (A), with explicit constants).
- **Updated entry:** [Blended pairwise conditional gradients: BPCG and LazyBPCG](blended-pairwise-conditional-gradients/index.md), adding lazified BPCG for convex objectives (Theorem 3.6, case (B), with explicit constants).
- **Updated entry:** [Conditional gradient methods: AdaFW, LazyFW, LazyAFW, NEP-FW and BCG](conditional-gradient-improvements/index.md), adding blended conditional gradients (Theorem 3.42, convex case, with explicit constants).
- **Updated entry:** [Conditional gradient methods: AdaFW, LazyFW, LazyAFW, NEP-FW and BCG](conditional-gradient-improvements/index.md), adding Frank–Wolfe with the nearest extreme point oracle (Theorem 3.36).
- [Bounds for finite-order Grothendieck constants](grothendieck-lower-bounds/index.md) adds a 301-row witness for $K_G(3)>1.4397098471655953$, its Lean vector and signing proofs, and a reproducible certificate for the exact classical maximum.
- **New entry:** [Frank–Wolfe oracle complexity with prescribed set smoothness](frank-wolfe-prescribed-smoothness/index.md): on convex bodies with $\beta$-Lipschitz unit normals and diameter $D$, every randomized method requiring no more than $T$ linear minimization oracle calls has gap of order $L(D-2/\beta)^2/T$ on some body with unique linear minimizers, even for a known quadratic, and a matching method attains this order; with bounds for feasible and for deterministic methods, a distance penalty, sliding for smooth objectives and a linear rate under inner and outer tangent balls.
- **Updated entry:** [Conditional gradient methods: AdaFW, LazyFW, LazyAFW, NEP-FW and BCG](conditional-gradient-improvements/index.md), adding linear convergence of away-step Frank–Wolfe under sharpness (Corollary 3.33, θ = 1/2) with the constant of the proof and an erratum.
- **Updated entry:** [Conditional gradient methods: AdaFW, LazyFW, LazyAFW, NEP-FW and BCG](conditional-gradient-improvements/index.md), adding sharpness (Definition 3.25) with the primal gap bound (Lemma 3.31) and geometric sharpness (Lemma 3.32).
- **Updated entry:** [Conditional gradient methods: AdaFW, LazyFW, LazyAFW, NEP-FW and BCG](conditional-gradient-improvements/index.md), adding lazy away-step Frank–Wolfe (Theorem 3.16) with a corrected iteration count and an erratum.
- **Updated entry:** [Conditional gradient methods: AdaFW, LazyFW, LazyAFW, NEP-FW and BCG](conditional-gradient-improvements/index.md), adding lazy conditional gradients with a weak separation oracle (Theorem 3.15).
- [Bounds for finite-order Grothendieck constants](grothendieck-lower-bounds/index.md) adds a 141-row witness for $K_G(3)>1.4396139030752404$ and a rotation proof of $K_G(3)<1.451263576$ from the published finite local model of Designolle et al.

## 2026-11-26

- **New entry:** [Blended pairwise conditional gradients: BPCG and LazyBPCG](blended-pairwise-conditional-gradients/index.md), formalizing BPCG from Tsuji, Tanaka and Pokutta: the rate 4LD²/T for convex objectives and linear convergence over polytopes for strongly convex objectives, without swap steps.
- **New entry:** [Conditional gradient methods: AdaFW, LazyFW, LazyAFW, NEP-FW and BCG](conditional-gradient-improvements/index.md), starting with adaptive step sizes (AdaFW, Section 3.1.2 of the book): the backtracking search terminates with an estimate at most max{M₀, τL}, and Frank–Wolfe with these steps keeps the vanilla rates.
- **Updated entry:** [Conditional gradient methods: smoothness, scaling and linear rates](conditional-gradient-basics/index.md), adding Theorem 2.8 (Frank–Wolfe is slow when the minimizers lie on a face) and Lemma 2.10, completing Chapter 2.
- **Updated entry:** [Conditional gradient methods: smoothness, scaling and linear rates](conditional-gradient-basics/index.md), adding Example 2.7 (a primal gap lower bound on the simplex).
- **Updated entry:** [Conditional gradient methods: smoothness, scaling and linear rates](conditional-gradient-basics/index.md), adding Definition 2.12, Proposition 2.19 (scaling for uniformly convex sets), Theorem 2.20 (rates over uniformly convex sets) and Theorem 2.24 (gradient-dominated objectives, with scale-invariant constants).
- **Updated entry:** [Conditional gradient methods: smoothness, scaling and linear rates](conditional-gradient-basics/index.md), adding Theorem 2.2 (vanilla Frank–Wolfe: primal and Frank–Wolfe gap rates), Proposition 2.9 (iterates under fixed step sizes) and Theorem 2.11 (nonconvex objectives).
- **Updated entry:** [Conditional gradient methods: away-step, fully-corrective and pairwise Frank–Wolfe](away-step-frank-wolfe/index.md), adding pairwise Frank–Wolfe (Theorem 3.2): a linear rate with fewer than |V|! consecutive swap steps, proved by a permutation argument.
- **Updated entry:** [Conditional gradient methods: away-step, fully-corrective and pairwise Frank–Wolfe](away-step-frank-wolfe/index.md), adding a corrected Corollary 2.32: a lower bound on the pyramidal width from an inequality description, with an erratum for the book's argument.
- **Updated entry:** [Conditional gradient methods: away-step, fully-corrective and pairwise Frank–Wolfe](away-step-frank-wolfe/index.md), completing Proposition 2.31: the pyramidal width equals the facial distance, in every finite-dimensional real normed space.
- **Updated entry:** [Conditional gradient methods: away-step, fully-corrective and pairwise Frank–Wolfe](away-step-frank-wolfe/index.md), adding Proposition 2.31's lower bound: the facial distance is a scaling constant, so the linear rates hold with it.
- **Updated entry:** [Frank–Wolfe: the core](frank-wolfe-core/index.md), adding polyhedral tools for later entries: closedness of finitely generated cones, the Farkas lemma, and exposed and minimal faces of polytopes.
- **New entry:** [Conditional gradient methods: away-step, fully-corrective and pairwise Frank–Wolfe](away-step-frank-wolfe/index.md), proving that the away-step and fully-corrective Frank–Wolfe algorithms converge linearly over polytopes for smooth strongly convex objectives, with rates governed by the pyramidal width.
- **Updated entry:** [Conditional gradient methods: smoothness, scaling and linear rates](conditional-gradient-basics/index.md), adding Theorem 2.6 on approximate linear minimization, with the error normalized so that the stated rate $2LD^2(1+\delta)/(t+3)$ holds.
- **Updated entry:** [Conditional gradient methods: smoothness, scaling and linear rates](conditional-gradient-basics/index.md), adding Lemma 2.21 on contractions of mixed type; the first bound holds before the cutoff $t_0$, and a counterexample shows it can fail at $t_0$.
- **New entry:** [Conditional gradient methods: smoothness, scaling and linear rates](conditional-gradient-basics/index.md), proving that Frank–Wolfe with short steps or line search converges linearly when the minimizer is interior and the objective is gradient dominated, together with the smoothness, gap and contraction lemmas of the first two chapters of the book.
- **Updated entry:** [Beyond short steps in Frank–Wolfe algorithms](frank-wolfe-beyond-short-steps/index.md), adding heavy-ball Frank–Wolfe with the same primal-dual rate $2LD^2/(t+2)$ and an interactive comparison of the step-size rules.
- **New entry:** [Beyond short steps in Frank–Wolfe algorithms](frank-wolfe-beyond-short-steps/index.md), proving that Frank–Wolfe with primal-dual short steps, line search on the primal-dual gap or open-loop steps, mixed freely, has a computable primal-dual gap of at most $2LD^2/(t+2)$.
- **Updated entry:** [The Frank–Wolfe algorithm: a short introduction](frank-wolfe-introduction/index.md), adding the Frank–Wolfe gap bound $6.75\,LD^2/(t+2)$ of Theorem 4.5, the adaptive step-size lemmas 4.9–4.11 and the approximate Carathéodory theorem 5.1 in $\ell_p$, $p \ge 2$.
- **New entry:** [The Frank–Wolfe algorithm: a short introduction](frank-wolfe-introduction/index.md), proving first-order optimality, a lower bound for any step sizes and the convergence for nonconvex objectives, with the gap inequalities, primal progress and the $O(1/t)$ rate bound to the core.
- **New entry:** [Frank–Wolfe: the core](frank-wolfe-core/index.md), the shared objects of the Frank–Wolfe entries in normed and Hilbert spaces, proving the gap inequalities, the descent and progress lemmas and the classical $O(1/t)$ rate; [Frank–Wolfe beyond 1/t under local dual sharpness](frank-wolfe-local-dual-sharpness/index.md) now builds on it, with its statements unchanged.

## 2026-11-25

- **New entry:** [Frank–Wolfe beyond 1/t under local dual sharpness](frank-wolfe-local-dual-sharpness/index.md), proving that Frank–Wolfe with short steps, exact line search or open-loop steps converges with primal gap $o(1/t)$ for every smooth convex objective when the feasible region and its oracle are locally dually sharp around the minimizers.

## 2026-11-22

- **New entry:** [Facet lifting and frequency certificates for symmetric Bell polytopes](symmetric-bell-facet-lifting/index.md), showing that a facet of the three-party, four-setting symmetry projection lifts to a face strictly inside another proper face, and proving the cross-polytope equivalence for two through five settings.
- **New entry:** [Exact Bell values and local visibility for the E₈ root correlations](modified-e8-bell/index.md), proving the classical value $6104$, the vector value $9240$ and the local visibility $109/165$ of the modified $E_8$ Bell matrix.
- **New entry:** [Improved lower bounds for finite-order Grothendieck constants](grothendieck-lower-bounds/index.md), proving $K_G(3)>1.43888070193021$ in Lean from the classical value of an explicit matrix, established by an exhaustive search, and improving the vectors for orders five and six.
- **New entry:** [The exact classical value of the Fishburn–Reeds matrices](fishburn-reeds-classical-bound/index.md), proving the all-order fixed-shift formula and determining the optimal uniform diagonal shifts in dimensions seven through ten.
- **New entry:** [Exact LP extension complexity of planar Steiner tree polytopes](planar-steiner-extension-complexity/index.md), showing that the Steiner tree polytopes of planar graphs have worst-case linear extension complexity $2^{\Theta(\sqrt n)}$, already for two cofacial terminals, with the reduction chain behind the lower bound formalized in Lean.

## 2026-11-21

- **New entry:** [On the Existence Spectrum of Steiner Systems S(2,6,n)](steiner-six-spectrum/index.md), settling 24 previously unresolved orders and leaving only 51, 61, and 81 open.

## 2026-11-16

- **New entry:** [Isotropy and Finite-Spacing Error of the C19 Cubic Symbol](c19-isotropic-symbol/index.md), proving an exact isotropic quadratic moment and explicit quartic symbol error bound.
- **New entry:** [An Explicit Bound on the Relativistic Correction to Schrödinger Kinetic Energy](schrodinger-remainder-bound/index.md), proving the exact kinetic decomposition and a quartic correction bound.

## 2026-11-07

- **New entry:** [The Covering Radius of the Reed-Muller Code RM(5,9) Is 32](rm59-upper/index.md), proving $\rho(\mathrm{RM}(5,9))\le32$.

## 2026-11-04

- **Updated entry:** [A Square-Root Bound for Asymptotic Tensor Rank](tensor-rank/index.md), extending the bounds to arbitrary fields with a polynomial and cyclic proof.

## 2026-11-02

- **Licensing:** Entries may use Apache 2.0, so adapted formalizations can retain their upstream licensing.
- **New entry:** [Crossing Decomposition for Subquadratic Noncommutative Circuits](crossing-decomposition/index.md), giving circuits of size $O(n^{5/3})$ for symmetric noncommutative quartics over every field.

## 2026-11-01

- **New entry:** [A three-party Bell polytope that is not a cross-polytope](symmetric-bell-cross-polytope/index.md),
  giving the $(N,m)=(3,17)$ counterexample with at least nineteen distinct extreme points.

## 2026-10-27

- **New entry:** [MinRank Lower Bounds for the Cocubic Reed–Muller Covering Radius](cocubic-covering/index.md), reducing cocubic coset-weight lower bounds to affine MinRank and giving bounds of $32$, $32$, and $34$ in $9$, $10$, and $11$ variables.

## 2026-10-25

- **New entry:** [A quadratic ceiling for common-information bounds on spanning-tree slack matrices](spanning-tree-common-information/index.md),
  giving the explicit $4n^2$ ceiling for full canonical slack and for subtour rows.
- **New entry:** [Common information and hyperplane separation are incomparable](common-information-hsb/index.md),
  with exact separating families, finite conditional-independent seeds, and
  quantified failure of polynomial comparisons for the raw matrix functionals.

## 2026-10-23

- **New entry:** [Symmetric formulations of the spanning-tree polytope](spanning-tree-symmetric-ef/index.md),
  formalizing conditional Hamilton-path LP lower bounds, sharp LP approximations,
  exact quadratic-size SDP formulations, and a nonnegative-outer PSD lower bound.

## 2026-10-22

- **New entry:** [Distributional lower bounds for randomized linear-oracle optimization](distributional-linear-oracle-lower-bounds/index.md).

## 2026-10-21

- **New entry:** [A Square-Root Bound for Asymptotic Tensor Rank](tensor-rank/index.md).

## 2026-10-20

- **Identifiers now follow arXiv's format**, `lemmata:YYMM.NNNNN` (e.g. `lemmata:2610.00003`).
  Each entry has a landing page `/abs/YYMM.NNNNN` (abstract, status, citation) and the full
  entry at `/html/YYMM.NNNNN`. The identifiers issued earlier today in the
  `lemmata:2026.NNNNN` form were replaced.
- Entries can carry an **abstract**, shown on their landing page.
- The verification panel says **kernel-checked** and names the Lean version; the full
  definition moved to [What "checked" means](checked.md).
- Entries that no longer build after a Lean upgrade can be **frozen** by the maintainers:
  they stay published with the version and date of their last successful check.
- Every entry has a **stable identifier** with a permanent URL, shown at the top of the
  page and used in the citation.
- Machine-readable views for search engines and language models: `/llms.txt`,
  `/lemmata.json` (identifiers, Lean declarations, axioms, BibTeX) and a corrected
  `/sitemap.xml`.
- **Moved** to [github.com/ZIB-IOL/lemmata](https://github.com/ZIB-IOL/lemmata). Source and
  commit links on every page now point there.
- Entries can state an **AI use** note and **acknowledgements**, shown at the end of the page.
  First used on [Nonnegative rank of the spanning-tree slack matrix](spanning-tree-min-split/index.md).
- Entries can name their **contributors** explicitly, for the header line and the citation.
- The two minimal examples *Self-implication* and *Antisymmetry of order* were removed;
  [Composition of implications](implication-composition/index.md) remains as the worked example.

## 2026-10-19

- **New entry:** [A Lagrangian duality gap that survives closed convexification](lagrangian-duality-gap/index.md).
- **New entry:** [Nonnegative rank of the spanning-tree slack matrix](spanning-tree-min-split/index.md).
- Entries are grouped into **categories**; every page has a **Cite as** BibTeX entry.
- The archive went live at lemmata.iol.berlin.

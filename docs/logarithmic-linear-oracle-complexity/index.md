---
title: Logarithmic oracle complexity for convex minimization with linear oracles
---

```{include} ../_generated/provenance/logarithmic-linear-oracle-complexity.md
```

:::{note}
This entry formalizes the main results of Sections 2 and 3 of the accompanying
manuscript *Logarithmic Oracle Complexity for Convex Minimization with Linear Oracles*,
with supporting arguments from its appendices. We will submit the manuscript to
arXiv and add its identifier here once it is available.
:::

We study nonsmooth convex minimization over a nonempty compact convex set $C$ in a real Euclidean space $E$ of dimension $d\ge1$. Given $x_0\in C$ and $D>0$, assume $C\subseteq x_0+D\mathbb B$, where $\mathbb B$ is the closed unit ball. Write $f^\star=\min_{x\in C} f(x)$. The two external oracles are

- a linear minimization oracle (LMO), returning $s\in C$ with $\langle p,s\rangle\le\langle p,a\rangle$ for all $a\in C$,
- a first-order oracle, returning the value $f(x)$ and a supporting vector $g$ with $f(a)\ge f(x)+\langle g,a-x\rangle$ for all $a\in C$ and $\|g\|\le G$, for some $G>0$.

The second condition implies $G$-Lipschitz continuity on $C$. We consider $0<\varepsilon<DG$. The counts below are external oracle calls in exact arithmetic. Neither strong convexity nor smoothness is assumed, and $C$ can have empty interior.

## Enclosing-ball first-order access

Set $Y=x_0+D\mathbb B$ and $P_G=G\mathbb B$. The first method uses a supporting vector of a convex $G$-Lipschitz extension $\widetilde f$ on the interior of $Y$. This oracle is an additional input.

```{prf:proposition} Convex Lipschitz extension
:label: prop-logarithmic-linear-oracle-complexity-extension

If $f$ is convex and $G$-Lipschitz on a nonempty compact convex set $C$, with $G\ge0$, then

$$
\widetilde f(z)=\min_{a\in C}\{f(a)+G\|z-a\|\}
$$

is defined on all of $E$, is convex and $G$-Lipschitz there, and agrees with $f$ on $C$.
```

```{prf:proof} of [](#prop-logarithmic-linear-oracle-complexity-extension)
:nonumber:
Compactness and continuity give attainment. The Lipschitz inequality on $C$ proves equality there. Evaluating at a minimizer for another argument and applying the triangle inequality gives the global Lipschitz bound. For convexity use the convex combination of two minimizing points as a candidate and apply convexity of $f$ and of the norm.
```

### Saddle formulation and recovery

Use the variable split of @asgari2026projection into a point $z$ queried for objective information and a linear-oracle atom $s$. For $z\in Y$, $p\in P_G$, let

$$
\Phi(z,p)=\widetilde f(z)+\min_{s\in C}\langle p,s-z\rangle.
$$

```{prf:proposition} Exact penalty
:label: prop-logarithmic-linear-oracle-complexity-penalty

For every $z\in Y$,

$$
\max_{p\in P_G}\Phi(z,p)=\widetilde f(z)+G\operatorname{dist}(z,C).
$$

The maximum is attained.
```

```{prf:proof} of [](#prop-logarithmic-linear-oracle-complexity-penalty)
:nonumber:
Let $s$ be the nearest point of $C$ to $z$. Cauchy–Schwarz bounds the minimum in the saddle function above by $G\|s-z\|$. If $s\ne z$, choose $p=G(s-z)/\|s-z\|$. The projection inequality implies $\langle p,a-z\rangle\ge G\|s-z\|$ for all $a\in C$. For $s=z$, take $p=0$.
```

```{prf:corollary} Optimal value
:label: cor-logarithmic-linear-oracle-complexity-optimum

If $x^\star$ minimizes $f$ on $C$, then the least value of $\max_{p\in P_G}\Phi(z,p)$ over $Y$ is $f(x^\star)$.
```

```{prf:proof} of [](#cor-logarithmic-linear-oracle-complexity-optimum)
:nonumber:
Apply the exact penalty identity and the Lipschitz inequality between $z$ and its projection onto $C$. Equality holds at $z=x^\star$.
```

At an interior pair $(z,p)$ use the cut normal $e=(g(z)-p,z-s(p))$, where $s(p)$ is the LMO answer. The normal is monotone as a function of the selected responses. The algorithm uses central ellipsoid updates in the $2d$-dimensional product space. If the center lies outside the interior of either ball, use the corresponding radial separation cut; otherwise make a productive cut and store the atom. If its normal is zero, the atom is optimal and the algorithm stops.

Let $Q_1$ be the initial ellipsoid containing $Y\times P_G$. The backward construction of @nemirovski2010accuracy gives weights $\xi_i\ge0$ on all cuts, with $\sum_{i\in I}\xi_i=1$ over the productive index set $I$. Define

$$
\mathcal R_T=\max_{(y,q)\in Q_1}\sum_{i=1}^{T}\xi_i\langle e_i,(z_i-y,p_i-q)\rangle .
$$

```{prf:proposition} Feasible recovery from a residual
:label: prop-logarithmic-linear-oracle-complexity-recovery

Assume all productive cuts use supporting vectors at $z_i\in Y$ and exact LMO answers $s_i$, and all other cuts have nonnegative slack on $Y\times P_G$. If $R$ bounds the weighted slack sum on $Y\times P_G$ and the productive weights sum to one, then

$$
\bar s=\sum_{i\in I}\xi_i s_i\in C,\qquad
f(\bar s)-f(x)\le R\quad (x\in C).
$$

In particular, one may take $R=\mathcal R_T$.
```

```{prf:proof} of [](#prop-logarithmic-linear-oracle-complexity-recovery)
:nonumber:
Convexity proves feasibility. Fix $y=x\in C$, drop the nonproductive terms and denote $\bar z=\sum_{i\in I}\xi_i z_i$. Expanding the productive slacks cancels the crossed terms in $p_i$ and $z_i$. Optimality of the atoms and the supporting inequalities yield

$$
R\ge\sum_{i\in I}\xi_i(\widetilde f(z_i)-f(x))+\langle q,\bar s-\bar z\rangle
\quad(q\in P_G).
$$

Maximizing the last term gives $G\|\bar s-\bar z\|$. Jensen's inequality and Lipschitz continuity bound the right side below by $f(\bar s)-f(x)$. This is a specialization of the accuracy-certificate recovery principle in @cox2017decomposition.
```

```{prf:theorem} Enclosing-ball access
:label: thm-logarithmic-linear-oracle-complexity-enclosing-ball

Assume the extension oracle described above and that $G$ is known. The joint ellipsoid algorithm with backward certificate recovery returns a convex combination $\bar s$ of LMO answers and a bound $f(\bar s)-f^\star\le\mathcal R_T\le\varepsilon$, using at most

$$
T=\left\lceil4d(2d+1)\log\frac{512DG}{\varepsilon}\right\rceil
=O\left(d^2\log\frac{2DG}{\varepsilon}\right)
$$

calls to each oracle. On early termination the output is an optimal atom and the bound is zero.
```

```{prf:proof} of [](#thm-logarithmic-linear-oracle-complexity-enclosing-ball)
:nonumber:
The initial ellipsoid has center $(x_0,0)$ and shape matrix $\operatorname{diag}(2D^2 I,2G^2 I)$. Each nonzero central cut in dimension $m=2d$ updates the center and shape by

$$
\begin{aligned}
a&=H e/(e^\top H e)^{1/2}, & c'&=c-a/(m+1),\\
H'&=\frac{m^2}{m^2-1}\left(H-\frac{2}{m+1}aa^\top\right).
\end{aligned}
$$

The update preserves positive definiteness and encloses the retained half-ellipsoid. If the productive normal is zero, then $z=s$ and $g=p$, which imply optimality by the two oracle inequalities.

For a full run, choose a nonzero generalized eigenvector minimizing the ratio of the final and initial directional quadratic forms and normalize it to final width one. The final width is one and the initial width is at least $L=\exp(T/(4d(2d+1)))$ by the determinant contraction. For each sign, start with slope $\ell=\pm h$ and pass backwards through the cuts, subtracting $\alpha_i^\pm e_i$ with $\alpha_i^\pm=\max(0,e_i^\top H_i\ell/(e_i^\top H_i e_i))$. The corrected affine function remains bounded above by one on the preceding ellipsoid. Add the two sets of multipliers, $a_i=\alpha_i^++\alpha_i^-$, and put $M=\sum_{i\in I}a_i$. Evaluating the two backward inequalities at opposite ends of a product-space chord gives $L/2-8DG M\le2$. Thus the stated budget ensures $M>0$. Normalizing by $M$ yields $\sum_{i\in I}\xi_i=1$ and $\mathcal R_T\le2/M\le512DG/L\le\varepsilon$. The maximum over the initial ellipsoid is computed from its support function. Apply [](#prop-logarithmic-linear-oracle-complexity-recovery) with this residual. Each productive step uses at most one call to either oracle.
```

The Lean inputs (`Ell.Input`) encode the extension, its supporting-vector selection, and a linear-oracle selection as functions. Repeated query arguments can reuse their answers. The proof covers both stopping branches and every allowed generalized eigenvector. The bound compares against every point of $C$.

### Querying at the atom

A supporting vector at the feasible atom $s_i$ need not be a supporting vector at $z_i$. If $g_i$ supports the extension at $s_i$, the transported affine model has deficit $E_i=\widetilde f(z_i)-[f(s_i)+\langle g_i,z_i-s_i\rangle]\ge0$.

```{prf:proposition} Recovery with atom-based supporting vectors
:label: prop-logarithmic-linear-oracle-complexity-atom-recovery

With the same weights, feasibility and slack-bound hypotheses as [](#prop-logarithmic-linear-oracle-complexity-recovery), except that $g_i$ supports $\widetilde f$ at $s_i$, the mixture is feasible and satisfies

$$
f(\bar s)-f(x)\le R+\sum_{i\in I}\xi_i E_i\quad(x\in C).
$$
```

```{prf:proof} of [](#prop-logarithmic-linear-oracle-complexity-atom-recovery)
:nonumber:
The inequality transported from $s_i$ gives $\langle g_i,z_i-x\rangle\ge \widetilde f(z_i)-f(x)-E_i$. Apply the same weighted recovery argument with the additional sum.
```

```{prf:proposition} Failure of pointwise substitution
:label: prop-logarithmic-linear-oracle-complexity-atom-example

For $C=[0,1]$, $Y=[-1,1]$, $\widetilde f(y)=|y|$ and the interior pair $z=p=-1/2$, the unique LMO answer is $s=1$, and $g=1$ supports the extension there. The deficit is one and, at the minimizer $x=0$,

$$
\langle g,z-x\rangle=-1/2<1/2=\widetilde f(z)-f(x).
$$
```

```{prf:proof} of [](#prop-logarithmic-linear-oracle-complexity-atom-example)
:nonumber:
The linear function $-a/2$ is minimized uniquely at $a=1$. The affine support at $1$ is $y\mapsto y$, which is below $|y|$. At $z=-1/2$ its value is $-1/2$, one below the objective.
```

## Two-region localization with feasible queries

The second method, Primal-Directional Localization (PDL), uses a primal region $X$ containing the minimizers and an archive $\mathcal A$ of all LMO atoms together with $x_0$. Initialize $X=x_0+[-2D,2D]^d$ in orthonormal coordinates, scale $\delta=D$ and archive $\mathcal A=\{x_0\}$. All first-order evaluations lie in $H=\operatorname{conv}\mathcal A\subseteq C$.

Assume that a center of any full-dimensional compact convex body is a point through which every closed halfspace contains at least a fraction $\beta$ of the body's volume ($0<\beta\le1/2$). We may choose $\beta=1/e$: @grunbaum1960partitions proves the stronger bound $(d/(d+1))^d$ for the centroid, which is at least $1/e$.

```{prf:proposition} Centers of constant halfspace depth
:label: prop-logarithmic-linear-oracle-complexity-centers

Every full-dimensional compact convex body in positive finite dimension has a point of halfspace depth at least $1/e$, with respect to any additive Haar measure on the ambient space. The statement also holds for any $0<\beta\le1/e$.
```

```{prf:proof} of [](#prop-logarithmic-linear-oracle-complexity-centers)
:nonumber:
In orthonormal coordinates choose the centroid, apply Grünbaum's inequality to both orientations of a nonzero normal, and use $d\log(1+1/d)\le1$. For a zero normal the halfspace is the whole space. A change to orthonormal coordinates multiplies the Haar volumes of the body and its intersection by the same positive factor.
```

### Archive test and cuts

For center $z$ of $X$, put $\alpha=\beta/(2d^2)$ and define

$$
w_X(p)=\max_{y\in X}\langle p,y\rangle-\min_{y\in X}\langle p,y\rangle,\qquad
W(p)=\max\{w_X(p),\delta\|p\|\}.
$$

The symmetric body $S=\operatorname{conv}((X-X)\cup\delta\mathbb B)$ has support function $W$.

```{prf:lemma} Archive alternative
:label: lem-logarithmic-linear-oracle-complexity-archive

Let $\mathcal A$ be a finite archive, $S$ a compact convex set containing zero, $\alpha>0$ and $z\in E$. There is either an $x\in\operatorname{conv}\mathcal A$ with $x-z\in\alpha S$, or a direction $p_0$ with

$$
\sup_{v\in S}\langle p_0,v\rangle\le1,\qquad
\langle p_0,a-z\rangle\ge\alpha\quad(a\in\mathcal A).
$$
```

```{prf:proof} of [](#lem-logarithmic-linear-oracle-complexity-archive)
:nonumber:
If $z+\alpha S$ intersects the archive hull, take a point of intersection. Otherwise strictly separate these convex sets. As zero belongs to $S$, the separating level measured from $z$ is strictly positive and the normal can be scaled to obtain the two inequalities.
```

In the first case, call the first-order oracle at $x$. If $g=0$, stop with the optimal point. Otherwise set $u=g/\|g\|$ and $t=\langle u,x-z\rangle$. If $t\le\alpha w_X(u)$, retain $X\cap\{y:\langle u,y-z\rangle\le\max(0,t)\}$ and recenter. Otherwise halve $\delta$ without changing $X$ or $z$.

In the second case, choose a depth-$\beta$ center $p$ of

$$
P=\{p:W(p)\le1,\ \langle p,a-z\rangle\ge\alpha/2\ \forall a\in\mathcal A\}.
$$

Obtain $s=\operatorname{LMO}_C(p)$ and archive it. If $\langle p,s-z\rangle\ge\alpha/2$, retain $X\cap\{y:\langle p,y-z\rangle\ge0\}$ and recenter. Otherwise the new atom's constraint cuts the direction body and the primal region stays fixed. The archive test is a finite primal-dual conic problem for the polyhedral regions generated by the algorithm.

```{prf:proposition} Attainment of the archive test
:label: prop-logarithmic-linear-oracle-complexity-conic-test

For every reachable region, the polyhedral region $X$ admits a finite row description. The least feasible conic dilation cost $t$ for $x-z\in tS$, $x\in H$, equals the greatest feasible separation margin $m$ with $W(p)\le1$ and $\langle p,a-z\rangle\ge m$ for all archive atoms. Both values are attained.
```

```{prf:proof} of [](#prop-logarithmic-linear-oracle-complexity-conic-test)
:nonumber:
The cube has a finite row description and each primal cut adds one row. The scale floor makes the symmetric body $S$ contain a ball, so the dilation gauge is finite and continuous. It attains its minimum on the compact archive hull. The polar direction set is compact and its finite minimum margin is continuous. The separation argument gives equality of the two attained values, including the case of zero dilation cost. Homogenizing the rows of $X$ gives the finite second-order cone constraints for $tS$.
```

```{prf:lemma} Slab volume and shallow cuts
:label: lem-logarithmic-linear-oracle-complexity-slab

Let $X$ be compact and convex in dimension $d>0$, and $F$ a continuous affine coordinate attaining $0$ and $1$ on $X$. For every $a\in\mathbb R$ and $\theta\ge0$,

$$
\operatorname{vol}\{x\in X:a\le F(x)\le a+\theta\}\le d\theta\operatorname{vol}(X).
$$
```

```{prf:proof} of [](#lem-logarithmic-linear-oracle-complexity-slab)
:nonumber:
For $\theta<\eta<1$, divide the body at the coordinate $(a-(\eta-\theta)/2)/(1-\eta)$. Contract the two parts by $1-\eta$ toward the respective points where $F=0$ and $F=1$. Their images stay in $X$, lie on opposite sides of the slab strictly, and have total volume at least $(1-\eta)^d\operatorname{vol}(X)$. Hence the slab occupies at most $[1-(1-\eta)^d]\operatorname{vol}(X)\le d\eta\operatorname{vol}(X)$. Let $\eta$ decrease to $\theta$. The case $d\theta\ge1$ follows directly by inclusion.
```

Normalizing an objective offset by the old directional width gives a slab of width at most $\alpha$. Consequently each primal cut retains at least a fraction $\beta$ of $X$ and at most $1-\beta/2$. Every minimizer stays in $X$. The retained-volume bound also gives $w_{X'}(q)\ge(\beta/d)w_X(q)$ across a cut.

### Error certificate

Let $\mathcal O$ be the intersection of $x_0+[-D,D]^d$ and the halfspaces $\langle p,y-s\rangle\ge0$ for every recorded LMO pair $(p,s)$. Let $\{(x_i,f_i,g_i)\}$ be the first-order history, including the initial evaluation, and choose a best evaluated point $\widehat x$ with value $U=\min_i f_i$. Define

$$
B=\max\{f(x_0)-D\|g_0\|,\ \min_{y\in\mathcal O}\max_i[f_i+\langle g_i,y-x_i\rangle]\},\qquad \Delta=U-B.
$$

The inner minimum is a linear program and attains its value. Every recorded LMO pair, including failed direction tests, enters $\mathcal O$.

```{prf:proposition} Certificate from the history
:label: prop-logarithmic-linear-oracle-complexity-certificate

For any valid oracle history with an evaluated best point and an attained certificate LP solution, $\widehat x\in C\cap\operatorname{conv}(\{x_0\}\cup\{s:(p,s)\text{ was recorded}\})$ and

$$
f(\widehat x)-f(a)\le\Delta\le DG\qquad(a\in C).
$$
```

```{prf:proof} of [](#prop-logarithmic-linear-oracle-complexity-certificate)
:nonumber:
The history preserves feasibility and the mixture property. Every point of $C$ belongs to $\mathcal O$, and every affine model lies below the objective there. The initial supporting inequality bounds $f(x_0)-D\|g_0\|$ by $f(a)$. Thus both terms of $B$ are lower bounds, while $U\le f(x_0)$ gives $\Delta\le D\|g_0\|\le DG$.
```

The gap decreases monotonically as the history grows. The relaxed direction body used below is

$$
Q=\{q:W(q)\le1,\ \langle q,a-z\rangle\ge-1\ \forall a\in\mathcal A\}.
$$

```{prf:lemma} A common ball from the certificate
:label: lem-logarithmic-linear-oracle-complexity-common-ball

For a legal finite prefix with final gap $\Delta\ge4rG>0$, the final certificate LP minimizer $y$ satisfies $\delta\ge r$ and $y+(\alpha r/2)\mathbb B\subseteq X$. The same conclusion holds when the certificate is taken from a valid history extending the prefix's oracle records.
```

```{prf:proof} of [](#lem-logarithmic-linear-oracle-complexity-common-ball)
:nonumber:
The cube initialization contains the ball. Each recorded affine model has slack at $y$ at least $\Delta$ relative to its evaluated value. For a nonzero gradient this gives normalized slack at least $4r$. The floor-active branch cannot halve the scale below $r$, and the offset bound places the ball on the retained side of an objective cut. For a successful LMO support cut, the margin $\alpha/2$ and $\|p\|\le1/\delta$ protect the same ball. Failed direction tests leave the region unchanged. Induct on the prefix using the final history for the LP; this gives the lower primal-volume bound even when $C$ has zero volume.
```

### Amortized direction search

Before a linear query a witness $p_0$ gives $(1-\alpha/4)p_0+(\alpha/4)Q\subseteq P\subseteq Q$. Thus $P$ has positive volume whenever its center is needed. The body $Q$ contains $(4D\sqrt d)^{-1}\mathbb B$ throughout and is initially contained in $D^{-1}\mathbb B$.

Let $b=-\log(1-\beta)$, $c=-\log(1-\beta/2)$ and $k=1+d/\beta$. Let $J$ count primal cuts, $H_\delta$ count halvings and $N$ count LMO calls in a prefix. A block comprises consecutive direction queries with fixed primal center and scale, followed by at most one primal cut or halving. Write $V,W$ for the initial and final volumes of $Q$.

```{prf:lemma} Telescoping volume bound
:label: lem-logarithmic-linear-oracle-complexity-amortization

For a trace of such blocks with positive primal and relaxed volumes, contraction by $1-\beta/2$ across primal cuts, direction-body contraction by $1-\beta$ before each nonfinal query within a block, the homothetic lower bound on $P$ before its last query, and relaxed-body growth at most $k^d$ after a cut and $2^d$ after a halving, the counts satisfy

$$
\begin{aligned}
Jc&\le\log\frac{\operatorname{vol}(X_0)}{\operatorname{vol}(X_{\rm final})},\\
N&\le(1+J+H_\delta)\left(1+\frac{d}{b}\log\frac4\alpha\right)\\
&\quad+\frac{\log(V/W)+d(J\log k+H_\delta\log2)}{b}.
\end{aligned}
$$

For the relaxed archive test the same statements use $8/\alpha$ in place of $4/\alpha$.
```

```{prf:proof} of [](#lem-logarithmic-linear-oracle-complexity-amortization)
:nonumber:
If a block has $n$ calls, the first $n-1$ fail and shrink $P$. The homothetic inclusion just before the last call gives $(\alpha/4)^d V_e\le (1-\beta)^{n-1}V_s$, where $V_s,V_e$ are relaxed volumes before and after archive additions within the block. The same logarithmic inequality is valid for an empty block. For a change of primal center, the retained-width bound yields $w_X(q)\le d/\beta$ for any direction $q\in Q_{\rm new}$. Recentring therefore dilates the relaxed body by at most $1+d/\beta$. Halving the scale dilates it by at most two. Summing the block log ratios telescopes, leaving only $\log(V/W)$ and the intervening log volume increases. The first inequality follows by multiplying primal volume contractions.
```

### Main result

For $A_\beta=4+\log(1/\beta)/\log 2$, define explicit constants

$$
C_F=\frac{A_\beta+3}{c}+\frac5{\log2},\qquad
C_L=C_F\left(\frac2{\log2}+\frac{2A_\beta}{b}\right).
$$

```{prf:theorem} Feasible first-order queries
:label: thm-logarithmic-linear-oracle-complexity-feasible

Under the initial assumptions, choose centers of halfspace depth $\beta=1/e$. PDL has a terminal run returning an evaluated convex combination $\widehat x$ of $x_0$ and LMO answers, with certificate $f(\widehat x)-f^\star\le\Delta\le\varepsilon$. Its total first-order and LMO counts $F,N$ satisfy

$$
\begin{aligned}
F&\le C_F d\log\frac{2dDG}{\varepsilon},\\
N&\le C_L d^2\log(2d)\log\frac{2dDG}{\varepsilon}.
\end{aligned}
$$

The bounds include the initial first-order query and the final call. The same result applies to the relaxed archive test described below.
```

```{prf:proof} of [](#thm-logarithmic-linear-oracle-complexity-feasible)
:nonumber:
The five legal transitions (objective cut, halving, zero gradient, successful support cut and failed direction test) preserve the region and history invariants. Each unfinished run can be continued by the archive alternative, the oracle-existence assumptions, and the depth routine. For a prefix ending with $\Delta>\varepsilon$, take $r=\varepsilon/(4G)$. The common surviving ball and the initial primal ball imply

$$
J\le\frac{d}{c}\log\frac{4D\sqrt d}{\alpha r},\qquad H_\delta\le\frac{\log(D/r)}{\log2}.
$$

The relaxed-volume ratio is at most $(4\sqrt d)^d$. Substitute in [](#lem-logarithmic-linear-oracle-complexity-amortization) and use $\log(8/\alpha),\log k\le A_\beta\log(2d)$ to obtain the stated LMO bound with room for one final call. On unfinished prefixes the first-order count is at most $1+J+H_\delta$, giving the first bound, also with room for the final call. These finite bounds preclude indefinite continuation. At termination [](#prop-logarithmic-linear-oracle-complexity-certificate) gives the result, including zero-gradient termination.
```

```{prf:theorem} Existence with a prescribed depth routine
:label: thm-logarithmic-linear-oracle-complexity-general-depth

Under the initial assumptions, if centers of halfspace depth $0<\beta\le1/2$ are available for the full-dimensional compact convex bodies, then there exists a terminal PDL run with the mixture, certificate and call-count conclusions of [](#thm-logarithmic-linear-oracle-complexity-feasible), using the constants corresponding to $\beta$.
```

```{prf:proof} of [](#thm-logarithmic-linear-oracle-complexity-general-depth)
:nonumber:
The termination argument uses only the depth guarantees of the selected centers and the two oracle assumptions. Its volume bounds and constants depend on $\beta$ through $\alpha,b,c,k$. Apply the history certificate at the terminal state.
```

```{prf:theorem} Correctness of every terminal run
:label: thm-logarithmic-linear-oracle-complexity-all-runs

For any admissible depth routine and any run of the stated transitions terminated at $\Delta\le\varepsilon$, the mixture and oracle-count conclusions of [](#thm-logarithmic-linear-oracle-complexity-feasible) hold for the chosen $\beta$. The certificate upper bounds $f(\widehat x)-f(a)$ for every $a\in C$.
```

```{prf:proof} of [](#thm-logarithmic-linear-oracle-complexity-all-runs)
:nonumber:
The history certificate applies to every run. The same volume, scale and counting argument applies to its actual transitions independently of tie and witness choices. It bounds every unfinished prefix and allows for the last call.
```

```{prf:proposition} Resuming a run
:label: prop-logarithmic-linear-oracle-complexity-resume

If a legal run has used tolerance $\varepsilon$ and $\eta\le\varepsilon$, the identical prefix is a legal run with tolerance $\eta$.
```

```{prf:proof} of [](#prop-logarithmic-linear-oracle-complexity-resume)
:nonumber:
Every earlier loop condition $\Delta>\varepsilon$ implies $\Delta>\eta$, and the transition relation itself uses no tolerance. Induct on the run.
```

```{prf:proposition} Relaxed archive test
:label: prop-logarithmic-linear-oracle-complexity-relaxed

For a feasible primal-dual pair of dilation cost $t$ and margin $m$ with $t-m\le\alpha/4$, if $t\le\alpha$ the mixture satisfies the near test; otherwise $m>3\alpha/4$ gives a relaxed far witness. For zero primal-dual gap the same conclusion holds with far threshold $\alpha$.
```

```{prf:proof} of [](#prop-logarithmic-linear-oracle-complexity-relaxed)
:nonumber:
Since $0\in S$, a dilation by $t\le\alpha$ is contained in $\alpha S$. Otherwise the assumed gap implies $m>3\alpha/4$ (or $m>\alpha$ for zero gap). The relaxed homothetic inclusion uses $\alpha/8$ and the queried body $P$ is unchanged. The same explicit constants cover both versions.
```

### Comparison and scope

For fixed problem scales and dimension, both algorithms attain logarithmic dependence on the requested accuracy. Restarting a centroid direction search at each center, as in the separation-or-decomposition mechanism of @hazan2018online, leads to a comparison bound of order $d^2\log^2(2dDG/\varepsilon)$ linear calls. Keeping the archive and controlling the change of the relaxed direction body avoids the extra accuracy logarithm.

```{prf:proposition} Fresh-search comparison, conditional prefix bound
:label: prop-logarithmic-linear-oracle-complexity-fresh

Set $R=2D\sqrt d$, $\xi=\alpha\varepsilon/(12G)$ and $S_\varepsilon=\log(2dDG/\varepsilon)$. For a valid fresh-search prefix with final certificate gap above $\varepsilon$ and a valid last test making $n+1$ LMO calls, the counts including one additional first-order query and that test satisfy

$$
F+1\le C dS_\varepsilon,\qquad N+n+1\le C^2d^2S_\varepsilon^2,
$$

where $C=(A_\beta+5)/c+2/\log2$. A valid prefix records the completed primal cuts with their corresponding direction searches and a common final oracle history.
```

```{prf:proof} of [](#prop-logarithmic-linear-oracle-complexity-fresh)
:nonumber:
In each restarted search, the unit direction ball contracts by $1-\beta$ after a failure. If its volume becomes sufficiently small the archive hull is within $3\xi$ of the center. The associated shallow objective cuts or central support cuts retain the common certificate ball of radius $\xi$. The number of completed primal cuts is bounded by the initial-to-final primal-volume ratio, and a single search costs at most $1+(d/b)\log(2R/\xi)$. Multiplying by the number of completed cuts plus one last test and bounding the logarithms gives the displayed estimates. The statement assumes the valid prefix and last test supplied as inputs.
```

The formalization includes the exact ellipsoid budget, its backward weights and residual, the PDL transition relation, certificate, amortized counts, centroid depth (with the underlying Grünbaum proof), and the relaxed archive test. The fresh-search comparison is formalized for a valid finite prefix and last test. The full operational independence of the PDL query choices from the supplied subgradient bound $G$ is not asserted as a separate Lean theorem. The results count oracle calls and leave the computation of centers, conic witnesses and LP solutions as exact internal mathematical operations. The extension's existence does not supply an efficient extension oracle.

The original text and Lean code of this entry are licensed under CC BY 4.0. The vendored
Grünbaum and isoperimetric Lean modules are adapted from
[Feige's 1/e Conjecture in Lean](https://github.com/pengzhang91/Feige/tree/19c61d6cb556d1e967dbb0ada9f293c290837867)
and [LeanPool](https://github.com/Vilin97/lean-pool/tree/1bd76c49ce846f98a75d9a010799998666d168be)
and remain under Apache-2.0; see the retained
[license](https://github.com/ZIB-IOL/lemmata/blob/a2e6acd74943801cffe121bc0a6c9aa9a8facc44/lean/Lemmata/LogarithmicLinearOracleComplexity/Vendor/LICENSE)
and [attribution notice](https://github.com/ZIB-IOL/lemmata/blob/a2e6acd74943801cffe121bc0a6c9aa9a8facc44/lean/Lemmata/LogarithmicLinearOracleComplexity/Vendor/NOTICE.md).
The mathematical centroid theorem is due to Branko Grünbaum; the imported formal proofs retain
their upstream author attributions.

```{literalinclude} ../../lean/Lemmata/LogarithmicLinearOracleComplexity/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/logarithmic-linear-oracle-complexity.md
```

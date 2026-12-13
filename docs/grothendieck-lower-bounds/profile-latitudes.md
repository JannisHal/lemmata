---
title: An upper bound from profile-dependent latitudes
---

Marseille Team Maths prove $K_G(3)\le1.4452157418528$ in
@marseille2026real, Theorem 1.1 and Section 11.2, equation (11.1).
Their [certificate data](#kg3-latitude-replay) supply 92 pairs of
sign functions. We change how the latitude is sampled for each pair.
The resulting bound holds for every finite real matrix.

The calculation here uses the same profiles and polynomial rotation density. Allowing the latitude distribution to depend on the profile gives the slightly stronger estimate

$$
 K_G(3)<1.445215237167.
$$

This is a computer-assisted estimate. Its main analytic input is the harmonic inequality in §11.1 of Marseille Team Maths. The profile integrals use their program and their proof of the interval bounds. The choice of distribution, a second calculation of the filter sums and the two limits on spherical kernels below are additions to this check. They have not been formalized in Lean.

## From directions at a maximum to a universal bound

Write $Q=Q_3(A)$ for the maximum vector score and $C=Q_1(A)$ for the maximum sign score of a nonzero finite real matrix. Choose maximizing unit vectors $x_i,y_j$. For the Legendre polynomial $P_n$ normalized by $P_n(1)=1$ write $S_n=\sum_{ij}A_{ij}P_n(x_i\cdot y_j)$. Then $S_1=Q$ and $|S_n|\le Q$ for all $n\ge1$.

Here is the second-variation argument of Marseille Team Maths in order three. Perturb each $x_i$ by $t u_i$ and each $y_j$ by $t v_j$ in tangent directions and renormalize. The coefficient of $t^2$ is nonpositive. Reversing all $v_j$ gives

$$
 2\left|\sum A_{ij}u_i\cdot v_j\right|
 \le \sum_i \lambda_i\|u_i\|^2+\sum_j \mu_j\|v_j\|^2 ,
$$

where $\lambda_i,\mu_j$ are the respective row and column sums of $A_{ij}(x_i\cdot y_j)$. For $p(x)=\operatorname{Re}(x_1+\mathrm i x_2)^n$, the tangent field $W(x)=x\times\nabla p(x)$ has degree-$n$ harmonic components and is nonzero. Use the same Haar rotation $R$ in $R^{-1}W(Rx)$ on both sides. By the addition theorem, the expected inner product is $c P_n(x\cdot y)$, with $c=\int\|W\|^2\,d\sigma>0$ for probability surface measure $\sigma$. Each expected squared length is $c$, and each set of row or column sums totals $Q$. This proves the estimate.

A correlation $L(t)=\sum_{n\ {\rm odd}}a_n P_n(t)$ obtained by averaging pairs of signs has score at most $C$. Thus, if $a_1\ge L_1$ and the sum of the remaining absolute coefficients is at most $E+T$, then

$$
 (L_1-E-T)Q\le C .
$$

For the published estimate, the paper gives the integers

$$
 (6919419162069766342145,\ 14625687987090934,\ 22391277185609269)
$$

in units of $10^{-22}$ for $L_1,E,T$. The exact reciprocal of their resulting lower margin is

$$
 \frac{10^{22}}{6919382145104593641942}
 =1.4452157418527488514897903\ldots .
$$

## The joint distribution

Use the 92 pairs $(f_i,g_i)$ on $S^2$ from §11.2. The table gives intervals for $c_{in}=\langle\Pi_n f_i,\Pi_n g_i\rangle$ and lower bounds $e^-_{in}$ for $(\|\Pi_n f_i\|^2+\|\Pi_n g_i\|^2)/2$ through odd degree 439. Every extra profile rotation parameter in §10.3 is zero here. Define

$$
 F_n=\frac{\sum_{|k-l|\le n\le k+l} b_k b_l}{(2n+1)\sum_k b_k^2}
$$

using the 4,001 nonnegative integers of the published rotation filter. This is a harmonic multiplier by the character product formula for $\mathrm{SO}(3)$ and the squared character sum used as a probability density in the paper. Hence $F_n\ge0$, and $F_n=0$ for $n>8000$.

The file `law.json` supplies nonnegative integers $W_{ij}$ and rational dot products $t_j$ equal to `points[j]/scale`. Normalize $W$ by its total to get $p_{ij}$. Draw a pair $(i,j)$ with these probabilities. Use the two responses from profile $i$, the polynomial rotation on the second side and a uniform point on the circle at dot product $t_j$ from that side's direction. At $t_j=\pm1$ the circle reduces to a point. Use a common uniform rotation to make the correlation zonal. Every draw is realizable by sign assignments. In particular, conditional averages in $[-1,1]$ can be sampled as signs with those means. By the addition formula, putting $Y_{in}=\sum_j p_{ij}P_n(t_j)$ gives

$$
 a_n=F_n\sum_i c_{in}Y_{in}.
$$

Marseille's distribution factors into two independent laws. The formula also holds when the latitude law depends on $i$.

Use interval products to bound $a_1$ from below and $E=\sum_{3\le n\le439,\ n\ {\rm odd}}|a_n|$ from above. For each profile use its own remaining energy and maximum filter magnitude. The tail satisfies

$$
 \sum_{n>439}|a_n|\le
 \sum_i\left(1-\sum_{n\le439} e^-_{in}\right)
       \max_{\substack{441\le n\le7999\\ n\ {\rm odd}}}|F_nY_{in}|=T .
$$

The sum on the right uses odd degrees only. This follows by the triangle inequality, $2|c_{in}|\le\|\Pi_n f_i\|^2+\|\Pi_n g_i\|^2$ and Parseval. The probabilities of the profiles are already included in $Y_{in}$. Applying a single unconditional tail estimate to the averaged latitude law would overlook the dependence.

### Integer verification

`direct.py` sums the character formula with integer prefix sums. It approximates $P_n(t)$ by rounding the three-term recurrence down at mesh $10^{-28}$. To see why the total error is at most $n(n+1)10^{-28}/2$, consider one error of size $\delta$ inserted at degree $j$, with zero preceding error. Under exact propagation

$$
 (u,v)\mapsto \left(v,\frac{(2k+1)tv-ku}{k+1}\right)
$$

the quantity $u^2+v^2-2tuv$ cannot increase. Indeed writing it as $(1-t^2)v^2+(u-tv)^2$ gives the new value with the square multiplied by $(k/(k+1))^2$. The new second coordinate differs from $tv$ by at most $|\delta|$. Induction bounds its magnitude at degree $n$ by $(n-j+1)|\delta|$. Summing the local bounds proves the claim, including at the endpoints. All other operations use exact integers with outward rounding. `cross.py` independently evaluates the same joint law with the two original filter functions and a different mesh.

The new law uses 87 of the original 92 pairs, 145 distinct dot products and 2,466 positive joint weights. The integer calculation gives

$$
\begin{aligned}
 L_1&\ge 691942843201642470272881\cdot10^{-24},\\
 E&\le 1409959127927499220\cdot10^{-24},\\
 T&\le 2977098934887871179\cdot10^{-24}.
\end{aligned}
$$

Therefore

$$
 K_G(3)\ \le\ \frac{10^{24}}{691938456143579654902482}
 \ <\ 1.445215237167.
$$

This reduces the quoted upper endpoint by $0.0000005046858$. Together with the [four-rotation lower bound](four-rotations.md) this leaves an interval of width $0.001446441167$.

The optional numerical search uses linear programming to increase the lower margin. For a finite list of candidate pairs and conditional distributions, the first coefficient is linear, each absolute residual can be bounded by two linear inequalities and the precomputed tail charge is linear in the mixture weights. Dual multipliers propose a further distribution for each profile by a second linear program bounding its maximum filter magnitude. The search uses floating point. The integer checks accept a specified law without any requirement that it be optimal.

## Implications for the lower-bound search

Use probability surface measure, a real odd zonal polynomial $k$ of degree at most 13, and the convolution operator $T_k=\sum_{n=1,3,\ldots,13}\lambda_n\Pi_n$. Let $C(k)$ be the supremum of its absolute score on pairs of measurable sign functions. The assignment $x\mapsto x$ on both sides scores $\lambda_1$. For any two fields of unit vectors in a real separable Hilbert space, the absolute score is bounded by $\max_n|\lambda_n|$ by applying the operator norm to each coordinate and using Cauchy–Schwarz. The following calculations use the unsmoothed profile scores $c_{in}$, before either of the two rotation filters.

### The earlier kernel of degree 13

Consider the continuous kernel from the [logarithmic threshold proof](logarithmic-threshold.md).
The [degree-21 kernel](paired-rotations.md) falls outside both estimates in this section. Write $r_n$ for the largest root of $P_n$. Let $T_n(t)$ be the square of $P_n(t)/(t-r_n)$ normalized under $dt/2$, and write $\mu_l(n)=\int T_n(t)P_l(t)\,dt/2$. For the even polynomial $S=\sum_j s_jP_{2j}$ from `tilt.txt` put

$$
 \alpha=0.93+0.07\frac{\|tS\|_2^2}{r_{70}^2\|S\|_2^2}.
$$

The multipliers are $\lambda_1=\alpha r_{200}$ and $\lambda_l=c_l\mu_l(200)$ for $l=3,5,\ldots,13$, where $10^{15}c_l$ are the six integers after 35 and 142 in `rows142-header.txt`.

The script `limits.py` brackets each root using rational points. At the upper endpoint all $P_0,\ldots,P_n$ are positive. Interlacing implies that this point lies above the largest root, by induction. At the lower endpoint $P_n$ is negative. Multiplication by $t$ in the Legendre basis uses

$$
 (2j+1)tP_j=(j+1)P_{j+1}+jP_{j-1}.
$$

Orthogonality gives the two squared norms. The normalized filter satisfies

$$
 (t-r_n)^2T_n(t)=(1-r_n^2)P_n(t)^2.
$$

Indeed, the order-$n$ Gauss–Legendre rule integrates the squared quotient exactly, with only the $r_n$ node contributing. The normalized weight at that node is $1/((1-r_n^2)P_n'(r_n)^2)$. The zeroth and first moments of $T_n$ are 1 and $r_n$, the latter by orthogonality. Integrating the displayed identity after multiplication by $t^j$ gives the remaining moments recursively. On the right-hand side $\int t^j P_n^2\,dt/2$ is the $P_n$ coefficient of $t^jP_n$ divided by $2n+1$.

The zero-based profile pair **46** gives one explicit lower test for the sign norm. Exact interval evaluation yields

$$
 C(k)\ \ge\ \sum_{l}\lambda_l c_{46,l}>0.6919976846844,\qquad
 \max_l|\lambda_l|=\lambda_1<0.9999189829081.
$$

Consequently the ratio on this continuous kernel, even allowing arbitrary Hilbert-space vector fields, is **less than 1.444974464**. A tighter analysis of this same spherical ratio cannot attain 1.445. The bound concerns the continuous kernel. A discretization analyzed separately could have a different ratio.

### A limit for all degree-13 identity assignments

Consider the seven zero-based profile pairs $16,18,19,37,44,45,57$. Form the $7\times7$ matrix $A$ whose columns are their $c_{in}$ in ascending odd degree. Solve $Ax=e_1$. When $x\ge0$, linearity and the sign norm give

$$
 |\lambda_1|=\left|\sum_i x_i\sum_n c_{in}\lambda_n\right|
 \le\left(\sum_i x_i\right) C(k).
$$

The calculation verifies this for every matrix in the enclosure. For the midpoint matrix $M$ and componentwise radius matrix $R$, put $B=M^{-1}$ and $y=Be_1$. An upper bound $\eta$ on $\|B(A-M)\|_\infty$ is the largest row sum of $|B|R$, less than $4.07\cdot10^{-9}$. Thus $A$ is invertible and $\|x-y\|_\infty\le\eta\|y\|_\infty/(1-\eta)<\min_i y_i$. For a tighter sum bound put $\delta=\max_i (|\mathbf1^T B|R)_i$. Using $x\ge0$ in $x=y-B(A-M)x$ gives

$$
 \sum_i x_i\le\frac{\sum_i y_i}{1-\delta}<1.44513429 .
$$

This ceiling applies to the identity score for every nonzero odd polynomial of degree at most 13. It also bounds every Hilbert-space vector score when $|\lambda_1|=\max_n|\lambda_n|$. It does not impose a universal upper bound on $K_G(3)$.

(kg3-latitude-replay)=
## Reproduction

Extract the [archive of profiles, weights and verification code](certificate-k3-latitudes/verification.zip)
and run the following command inside `KG3-Marseille` with Python 3.11 or
later, NumPy, Bash and GNU coreutils.

```bash
bash replay.sh full
```

The script checks both manifests, reconstructs the 220 odd-degree layers
of the order-three profile table and compares them byte for byte with the
original. It evaluates the original and modified laws, checks the two
degree-13 ceilings and repeats the new calculation with the authors'
filter routines. The command `bash replay.sh quick` uses the supplied
table. Both modes use the same analytic enclosures. The additional
order-four check uses the supplied order-four table.

The archive contains the unmodified source of @marseille2026real and
the authors' certificate package @marseille2026data, both under CC BY 4.0.
Its `NOTE.md` records the comparison with the earlier lower bound at the
time of the calculation. The distribution in `law.json`, the second
evaluation and the two ceilings are separate contributions to this entry.
The archive has SHA-256
`a4ceb8d96c96c253c7b3a50cf4e604451a5624910d2ccd1751d2c7f530108974`.

---
title: Four rotations and an optimized spherical filter
---

## Result and finite witness

**Computer-assisted theorem.** The real Grothendieck constant of order three satisfies

$$
\boxed{K_G(3)>1.443768796.}
$$

Here $Q_d(H)=\max\sum_{ij}H_{ij}x_i\cdot y_j$ for unit vectors in $\mathbb R^d$, so $Q_1$ is the sign maximum and $K_G(3)=\sup_{H\ne0} Q_3(H)/Q_1(H)$ over finite real matrices.

This improves the earlier lower bound $1.44356675$ in this entry. Write **P** for the [paired-rotation proof](paired-rotations.md), included as `README.md` in `base.zip`. We use its cyclic search and its spherical and polynomial estimates. Below we give the new kernel, the changes to the estimates and a verifier for the new calculations.

### The kernel

Use probability area measure on $S^2$. Write $g_l$ for orthogonal projection onto harmonics of degree $l$. Let $D=10^{15}$, $k_0=0.9999657304217682$, and $\mathcal L=\{3,5,\ldots,21\}$. Define

$$
 F_g=g_1+k_0\sum_{l\in\mathcal L}\tilde c_l g_l,\qquad
 M=\sup_{f,g}\langle f,F_g\rangle
$$

over measurable odd signs. Taking a best response in each argument gives the same supremum for odd functions bounded by one. The integers $D\tilde c_l$ in increasing order are

```text
-676615393241477    483162450496931   -250670363843358
  86074243166721     -7512415553248     -9946524455721
   4890247352454     -1753120519182         1392205650
  -1387931976781
```

We prove $M<0.692631675353$. In a group of four rotations the score can exceed the threshold both at an individual orientation and on an opposite pair. The fourth rotation lets us control the total.

### From the sphere to matrices

Let $r_n$ be the largest zero of the Legendre polynomial $P_n$. Normalize the square of $P_n(t)/(t-r_n)$ to integral one under $dt/2$ and call it $T_n$. Its degree-$l$ convolution multiplier is $\mu_l(n)=\int_{-1}^1 P_l T_n\,dt/2$, with $\mu_1(n)=r_n$ by orthogonality.

For even $m\ge12$, take the positive heights of the order-$m$ Gauss–Legendre rule with $2m$ equally spaced longitudes starting at zero. Write $x_i$ for the resulting $m^2$ points, $v_i$ for ordinary Gauss weights divided by $2m$. This rule integrates even polynomials through degree $2m-1$. Put $\lambda_1=1$ and $\lambda_l=k_0\tilde c_l$ for $l\in\mathcal L$. Use the matrix

$$
 H_{ij}=v_i v_j\sum_{l\in\{1\}\cup\mathcal L}
 (2l+1)\lambda_l\mu_l(m)^2P_l(x_i\cdot x_j).
$$

As in P, equation (1), the vectors $x_i$ on both sides give score $r_m^2$. For the sign score, replace signs $a_i$ by $\sum_i v_i a_i[T_m(x_i\cdot y)-T_m(-x_i\cdot y)]/2$ on each side. Positivity and exactness bound its absolute value by one, and the addition theorem gives the same bilinear score. Hence $K_G(3)\ge 1/M$ as $r_m\to1$. Already $m=900$ gives a matrix of order $810000$ with ratio above $1.4437584993$, since $P_{900}(0.999996434097824)<0$.

## How to reuse the cyclic search

Let $\Psi$ be P's 253 orthonormal real harmonic coordinates in the odd degrees through 21. For a rotation $R$, put $b=b_R=\int\Psi(y)g(Ry)\,d\sigma(y)$. Call its axial degree-one coordinate $z$ and the other two degree-one coordinates $v$. Let $A$ be the last 253 columns of the 142 data rows of `rows142.txt` **divided by** $D$. Denote the original higher coefficients on the first line, also divided by $D$, by $c_l$.

### What the original enumeration certifies

Set $s_l=\mu_l(70)$, and on the $80^2$-point rule define $V_{ik}=v_i\Psi_k(x_i)/s_{l(k)}$, where $l(k)$ is the degree of the coordinate. Let $\mathcal S$ be the 406117 signings in `reference/masks.bin` inside `base.zip`. For **any** $|\gamma_i|\le1$ let $b_0=V^\top\gamma$. If its degree-one coordinates satisfy $z_0\ge0.584$ and $\|v_0\|_2\le0.084z_0$, then

$$
 a^\top A b_0>0.69272 \quad\Longrightarrow\quad a\in\mathcal S. \tag{1}
$$

This follows directly from P's prefix tests (9)–(10). The signed summands with their zero-sum row corrections, less their prices, have positive total. Starting just after the last minimum gives strictly positive sums at every nonempty prefix. On that start both necessary tests hold by the box and cone constraints. The search branches on both signs at each kept node. This reasoning requires neither that $a$ maximize the score nor that $b_0$ be a vector of true moments. The previous run checked all 142 starts, visiting 6489449333 internal nodes. Full replay can instead use its own resulting set $\mathcal S$.

### Change of filter

Let $c'_0,\ldots,c'_{119}$ be the entries of `filter.txt` divided by $10^{16}$. Form the nonnegative filter

$$
 W(t)=\frac{(\sum_{j=0}^{119} c'_j P_j(t))^2}
 {\int_{-1}^1(\sum_{j=0}^{119} c'_j P_j(x))^2\,dx/2}.
$$

Use $\gamma_i=(W*g)(Rx_i)$, so $|\gamma_i|\le1$. Write $p_l=\int_{-1}^1W P_l\,dt/2$, $d_l=p_l/s_l$ for the low degrees and $\Delta=\operatorname{diag}(d_{l(k)})$. Let $w$ be the moment vector of $g(R\,\cdot)$ in the odd degrees $139,\ldots,237$. The exact identity is

$$
 b_0=\Delta b+Ew,\qquad
 E_{kj}=\frac{p_{l(j)}}{s_{l(k)}}\sum_i v_i\Psi_k(x_i)\Psi_j(x_i).
 \tag{2}
$$

Indeed the filtered sign has odd degrees at most 237. Products of degree at most 159 are integrated exactly. Orthogonality leaves just the diagonal and the indicated possible high-degree terms. Also $\|b\|_2^2+\|w\|_2^2\le1$.

The interval calculations in `lifting.py` give $d_1>1.0001688055844$ and $1<d_l<1.1$ throughout. They use 240-point Gauss quadrature, exact through degree 479, for products of degree at most $238+237$. Let $\theta=3726\cdot10^{-8}$ and increase only the degree-one factor, setting

$$
 d'_1=(1+\theta)d_1>1.00020607187411,\qquad
 d'_l=d_l\ (l>1),\qquad \Delta'=\operatorname{diag}(d'_{l(k)}).
$$

The new coefficients satisfy $|\tilde c_l-c_ld_l/d'_1|\le1/D$ for $l\in\mathcal L$. The gain comes from dividing by $d'_1$ after controlling $A\Delta' b$.

## How often a best response changes sign

For the supremum defining $M$ it suffices to consider pairs in which each sign is the sign of a nonzero odd spherical polynomial of degree at most 21. In fact for a pair of positive score first replace $f$ by the sign of $F_g$, then $g$ by the sign of the new $F_f$. Neither polynomial vanishes identically since the score stays positive. Choose odd values on their null sets. We assume this restriction for the rest of the estimate on $M$.

### A short arc

Set $x_*=4999/5000$ and $\alpha=\arccos x_*$. Take two points $X,Y$ at distance $\alpha$ with their joint distribution invariant under rotations. Write

$$
 A_* = 1-\mathbb E[g(X)g(Y)].
$$

On almost every oriented great circle the polynomial for $g$ restricts to a nonzero trigonometric polynomial of degree at most 21. Indeed, the zero set on the sphere has area zero, so a uniform point on a random circle almost surely lies outside it. Such a restriction has at most 42 zeros around the circle, by multiplication by $e^{21 i t}$ and the polynomial root bound. For a uniform starting point the probability of crossing any zero on the short arc is at most $42\alpha/(2\pi)$. Consequently

$$
 A_* \le 42\alpha/\pi < 42\cdot0.020001/3.14.
$$

The angle comparison follows from $\cos a\le1-a^2/2+a^4/24$ at $a=0.020001$.

The addition theorem for the circle mean gives

$$
 A_*=\sum_{l\ge1} (1-P_l(x_*))\|g_l\|_2^2.
$$

The identity extends from polynomials by $L^2$ continuity since both marginals are uniform. Every term is nonnegative. By the exact Legendre recurrence, $P_l(x_*)<-0.18$ for odd $139\le l\le237$. Thus

$$
 1.18\|w\|_2^2\le A_*,\qquad 4.4\|w\|_2^2<1.
$$

### A weighted energy inequality

Let $b_1$ be the degree-one part of $b$. With $\tau=0.371$ define

$$
 c=\sqrt{1+\tau},\qquad e_*'=\sqrt{\frac{1+\tau}{1+4.4\tau}}.
$$

Adding $\tau$ times the last energy inequality to $\|b_1\|_2^2+\|w\|_2^2\le1$ shows

$$
 \|b_1/c\|_2^2+\|w/e_*'\|_2^2\le1.
$$

This allows us to price the change to degree one and the error from the high degrees together.

## Bounding the high-degree error

Write $F=A\Delta'$, $A_1$ for the three degree-one columns of $A$ and $u=0.69276578$. For $a\notin\mathcal S$ with the coarse moments in the cone of (1),

$$
 a^\top Fb-a^\top A b_0
 =a^\top(\theta d_1 A_1 b_1-AEw)
 \le\|[c\theta d_1 A_1,e_*' AE]^\top a\|_2 .
$$

We certify that this norm is below $0.00004578$. Adding $0.69272$ gives $a^\top Fb<u$.

### Computing the nonzero blocks

The grid has 160 longitudes. For low order $j\ge0$ the only possible high orders are $j,160-j,160+j$. Count any repeated order once. For nonzero $j$, the real harmonic normalizations cancel the factor $1/2$ from averaging the trigonometric products. The sine-sine contribution has a minus sign at $160-j$. For $j=0$ the factors are one for the high zonal and $\sqrt2$ for the cosine of order 160. All other products vanish. The surviving height products are even, so the 40 positive heights suffice with the ordinary Gauss weights.

For the remaining amplitude at order $k$ use

$$
 \sqrt{\frac{(2l+1)(l-k)!}{(l+k)!}}\,P_l^k(t).
$$

Here $P_l^k$ is the associated Legendre function with the Condon–Shortley phase. Starting with $P_k^k=(-1)^k(2k-1)!!(1-t^2)^{k/2}$ and $P_{k-1}^k=0$, `alias_bound.py` uses

$$
 (l-k+1)P_{l+1}^k=(2l+1)tP_l^k-(l+k)P_{l-1}^k .
$$

All brackets use directed integer operations at scale $10^{410}$ as in P. For large factorials the program divides the interval endpoints directly.

The three degree-one rows of $e_*'E$ have disjoint support. The axial row has norm below $11\cdot10^{-6}$ and the others below $18\cdot10^{-6}$, by summing squared upper endpoints including rounding. With $\|w/e_*'\|\le1$ this gives, with slack,

$$
 |z_0-d_1z|\le0.000013,\qquad \|v_0-d_1v\|_2\le0.000021.
$$

### A rational matrix inequality

With $Q=10^{20}$, round the entries of $[c\theta d_1 I_1,e_*'E]$, with $I_1$ the degree-one inclusion, within $1/Q$. Multiply by $A$ and round within $1/Q$ once more to get $Y/Q$. The checked row $\ell_1$ norms of $A$ are below 64. Thus each entry error is at most $65/Q$. Omitting zero columns gives a $142\times5490$ array.

Let $\omega$ be the vector in `weights.txt` divided by $10^{12}$. Its entries are positive and sum to one. An integer matrix $L$ is proposed from a Cholesky factor. The verifier checks that

$$
 (45.77\cdot10^{-6}Q)^2\operatorname{diag}(\omega)-YY^\top-LL^\top
$$

is symmetric with positive diagonal strictly dominating the absolute off-diagonal row sums. This implies positive definiteness independently of floating point. For signs $a$, $\sum\omega_i a_i^2=1$. The norm is at most $45.77\cdot10^{-6}+142\cdot65\cdot84/Q<0.00004578$, using $\sqrt{5490}<84$.

## Four rotations on the fine grid

Let $Z_\varphi$ rotate about the north pole by $\varphi$. For a polynomial threshold sign as above, whenever $d_1z\ge0.584013$ and $d_1(0.084z-\|v\|_2)\ge0.000021+0.084\cdot0.000013$, we claim

$$
 \frac14\sum_{j=0}^3 \|F b_{R Z_{j\pi/2}}\|_1\le u. \tag{3}
$$

These conditions are invariant under the four turns. The degree-one error bounds imply (1) at each turn. The preceding argument covers any single signing outside $\mathcal S$. It remains to control the average when one of the maximizing signings is in $\mathcal S$.

### Integer error budget

On the $410^2$-point grid let $\eta_i=(T_{400}*g)(Rx_i)$. With $V'$ defined as $V$ but using this grid and multipliers $\mu_l(400)$, we have $b=(V')^\top\eta$ exactly by P, (8). Indeed $798+21=819$. As in P, `verify.py` gives an integer table $Y'$ approximating $D V'$ to within four in each entry. Round $DF$ within one per entry to a matrix $B$. The checked sum of the Euclidean norms of the rows of $B$ is below $4D$. Form $G=\lfloor B(Y')^\top/D+1/2\rfloor$ entrywise. For every signing,

$$
 |D a^\top F b-a^\top G\eta|
 \le142\cdot16+(4\cdot4\cdot16+71)168100<60000000.
$$

The first term uses $\sqrt{253}<16$ and $\|b\|_2\le1$. The last two errors come from $Y'$ and rounding $G$. Set $U=Du-60000000=692765720000000$.

### Why the enumeration suffices

If (3) fails, one opposite pair has total above $2u$. One member of that pair exceeds $u$. Use it as the starting orientation and choose maximizing signs at all four orientations. The starting signing belongs to $\mathcal S$ and its integer field $H=a^\top G$ satisfies $H\eta>U$. The integer pair and quartet totals exceed $2U$ and $4U$ respectively. Each additional orientation simply permutes the same $\eta$, by shifts of 205 positions on each ring of 820. Replacing the three companion signings by maximizers of their integer scores preserves all three strict inequalities.

Suppose $H\eta>L$ and a companion row is $g_i$ in the same frame. For $p,q>0$, a maximizing sign $s$ must satisfy

$$
 \|pH+qs g_i\|_1>pL,
$$

because $s g_i\eta\ge0$. This also handles ties. First shift $H$ by a half-turn, take $L=U$ and try the rows of $G$. Enumerate both signs at each row where the test does not force a sign. For every pair field of norm above $2U$, shift it by one quarter-turn and repeat with $L=2U$ on $G$ and its half-turn. The second stage thus covers the missing two orientations. The order of the two opposite orientations is immaterial.

The code uses Gray order on the free signs. It checks $|G_{ij}|\le6\cdot10^9$ and uses prices at most 8. The bound $8(2\cdot142+1)168100\cdot6\cdot10^9<2^{63}$ suffices for the field sums and norms, including all price tests.

## Counts and the spherical estimate

The following counts are from the complete new calculation on the archived cyclic lists. A choice at a given stage includes its preceding signing choices.

| Test | Result |
|:---|---:|
| Distinct initial signings | 406,117 |
| Largest individual norm | 692,971,302,100,621 |
| Initial norms above $U$ | 13,253 |
| Opposite signings examined, at most 16 free signs | 3,877,525 |
| Largest pair norm | 1,385,667,692,203,136 |
| Pair norms above $2U$ | 239 |
| Four-rotation choices examined, at most 17 free signs | 959,104 |
| Largest four-rotation norm examined | 2,770,650,876,799,568 |
| Cutoff $4U$ | 2,771,062,880,000,000 |

The last comparison contradicts a violation of (3). The field estimates only concern the auxiliary latitude calculation. The matrix giving the Grothendieck ratio appears in the first section.

### Small and large first moments

Write $m(g)=\sqrt3\int xg(x)\,d\sigma(x)$ and $t=\|m((f+g)/2)\|$. For $t\le0.586$, use the polygon inequality (2) of P with the new multipliers. With $C_0=441748986381/800800000000$, the same $w_l^\pm$ as in P and $\epsilon=\max(0,\max_{l\in\mathcal L,\pm}(\pm\lambda_l-w_l^\pm))$, `endpoint.py` checks

$$
 \langle f,F_g\rangle\le C_0+\epsilon+(1-w_1^+-\epsilon)0.586^2<0.692600.
$$

For $t>0.586$ arrange by symmetry that $m(g)=r e$ with $r\ge t$ and $\|e\|=1$. For a uniform axis $a$ put $\xi=a\cdot e$, $s=r_{70}$, $\rho=0.914$, $\kappa=(1-\rho)/s^2$. Use P's 70-point latitude rule $Q_a$ with continuous uniform longitude and field

$$
 S_a(x)=\sqrt3 r\,x\cdot(\rho e+\kappa\xi a)+\sum_{l\in\mathcal L}\tilde c_l g_l(x).
$$

For $|\xi|\ge h=0.996494$, choose the sign of $g$ so $z=r|\xi|$. The verifier checks

$$
 0.586 d_1 h>0.584013,\qquad
 0.586 d_1(0.084h-\sqrt{1-h^2})>0.000021+0.084\cdot0.000013.
$$

Since $\|v\|_2=r\sqrt{1-\xi^2}$ this gives both hypotheses of (3). Average (3) over rotations taking the pole to $a$. The four terms have identical distributions.

The diagonal map $\Delta'/d'_1$ commutes with longitude rotations and fixes degree one. Applying it to the meridian identity (4) of P multiplies the $4\cdot10^{-12}$ error by at most 1.1. Rounding the higher multipliers costs at most $1/D$ by orthogonality and exactness of $Q_a$ on the squared difference. Therefore P's estimate (5) becomes

$$
 |Q_a[fS_a]|\le G_* = u/d'_1+5\cdot10^{-12}<0.692623049876.
$$

## Angular integration and endpoint

Here are the changes needed to apply P's angular calculation. Keep its three polynomials $K,A_0,E_0$ from `density.txt`, `parallel.txt` and `transverse.txt`. Their Legendre coefficients are in units of $10^{-16}$ in increasing order of the appropriate parity. Write $k_j$ for those of $K$. Use P's corrected constant coefficient $1-(\rho+\kappa/3)k_0-2\kappa k_2/15$ for $A_0$. With $a_\perp=a-\xi e$ define

$$
 W_a(x)=K(\xi)S_a(x)+\sqrt3 r\,x\cdot(A_0(\xi)e+E_0(\xi)a_\perp).
$$

The exact identity $\langle f,F_g\rangle=\mathbb E_a Q_a[f W_a]$ is P's (3). Indeed, averaging over $a$ at fixed $x$ gives $F_g(x)$. For fixed $x$, the circle average of $W_a(x)$ at $a\cdot x=y$ is polynomial in $y$ of degree at most 138, so the Gauss rule integrates it exactly. Exchangeability of the two directions at prescribed dot product gives the identity even for signs. By symmetry one may integrate over $\xi\in[0,1]$.

### Bounds for each interval

On an interval with left endpoint $l$, let $q=1-l^2$. Use degree-138 Bernstein coefficients in the rescaled interval. Above $h$, coefficients $(k,x,y)$ of $K,A_0,E_0$ contribute at most

$$
 |k|G_*+\sqrt{(3/4)(x^2+qy^2)}.
$$

Below $h$, take the coefficients of $K$, $A_0+(\rho-s+\kappa\xi^2)K$ and $E_0+\kappa\xi K$. Compare with $(k+\delta)T_{70}*F_g$ for any real $\delta$. Positivity of the filter and exactness of $Q_a$ give $Q_a|T_{70}*F_g|\le M$. Set

$$
 d_*=\max_{j\in\mathcal L}|\tilde c_j[k-(k+\delta)k_0\mu_j(70)]|.
$$

Cauchy–Schwarz bounds the contribution by

$$
 |k+\delta|M+\sqrt{\max_{T\in\{0.586^2,3/4\}}
 \{T[(x-s\delta)^2+qy^2]+(1-T)d_*^2\}}.
$$

This uses $\|g_1\|_2^2=r^2\in[0.586^2,3/4]$ and affinity of the squared bound in $r^2$.

### Rational comparison

Integrate by multiplying each term by the interval length divided by 139. With the same directed error bounds as P, `bands.py` checks 32 upper and 1448 lower intervals. The result is a bound $a_*G_*+b_*M+e_*$ for large moments, with

$$
 a_*\le0.998000008261,\quad b_*\le0.001975696112,\quad e_*\le0.000025436144.
$$

Taking the supremum and using $b_*<1$ gives

$$
 M\le\max\{0.692600,(a_*G_*+e_*)/(1-b_*)\}<0.692631675353 .
$$

Thus $K_G(3)>1.443768796$. All numerical inequalities here are checked by integer or rational comparisons. Floating point only proposes values whose adequacy is then checked.

## Algebraic steps in Lean

The following statements isolate the implications used in the proof. The separate integer programs establish the input bounds.

```{prf:lemma} Diagonal dominance on signs
:label: lem-grothendieck-lower-bounds-four-dominance

If a real square matrix $R$ satisfies $\sum_j|R_{ij}|\le 2R_{ii}$ for each $i$, then $\sum_{i,j}R_{ij}a_i a_j\ge0$ for every sign list $a$.
```

```{prf:proof} of [](#lem-grothendieck-lower-bounds-four-dominance)
:nonumber:

In row $i$ the diagonal term equals $R_{ii}$. All other terms sum to at least $-\sum_{j\ne i}|R_{ij}|\ge -R_{ii}$. Apply this to the residual in the rational matrix inequality. The extra square $LL^\top$ has nonnegative quadratic form.
```

```{prf:lemma} Energy from the arc estimate
:label: lem-grothendieck-lower-bounds-four-arc

If $1.18 W\le A\le42\cdot0.020001/3.14$ and $B+W\le1$, then $4.4W<1$ and $B+(1+0.371\cdot4.4)W\le1.371$.
```

```{prf:proof} of [](#lem-grothendieck-lower-bounds-four-arc)
:nonumber:

The first comparison follows by division. Add $0.371$ times the first inequality to $B+W\le1$.
```

```{prf:lemma} Score outside the cyclic lists
:label: lem-grothendieck-lower-bounds-four-unlisted

If $y\le0.69272$ and $x-y<0.00004578$, then $x<0.69276578$.
```

```{prf:proof} of [](#lem-grothendieck-lower-bounds-four-unlisted)
:nonumber:

Add the two inequalities with $x=a^\top Fb$ and $y=a^\top A b_0$.
```

```{prf:lemma} Price test for a companion
:label: lem-grothendieck-lower-bounds-four-price

Let $H,G,g$ be real vectors of the same length, $\|g\|_\infty\le1$, $H\cdot g>U$ and $s(G\cdot g)\ge0$. If $p>0$ and $q\ge0$, then $\|pH+qsG\|_1>pU$.
```

```{prf:proof} of [](#lem-grothendieck-lower-bounds-four-price)
:nonumber:

The inner product with $g$ exceeds $pU$ and is bounded above by the norm.
```

```{prf:lemma} Reduction to a high member of an opposite pair
:label: lem-grothendieck-lower-bounds-four-split

Take four real scores $a,b,c,d$ in cyclic order. For each member assume that if it exceeds $u$ and the sum with its opposite exceeds $2u$, then $a+b+c+d\le4u$. Under these four implications, $a+b+c+d\le4u$.
```

```{prf:proof} of [](#lem-grothendieck-lower-bounds-four-split)
:nonumber:

If both opposite pairs have sum at most $2u$, add. Otherwise one member of a pair of sum above $2u$ exceeds $u$, so its implication applies.
```

```{prf:lemma} Gain from normalization
:label: lem-grothendieck-lower-bounds-four-gain

For $r\ge1.00020607187411$ one has $0.69276578/r+5\cdot10^{-12}<0.692623049876$.
```

```{prf:proof} of [](#lem-grothendieck-lower-bounds-four-gain)
:nonumber:

Multiply by $r>0$ and use the lower endpoint.
```

```{prf:lemma} Angular endpoint for four rotations
:label: lem-grothendieck-lower-bounds-four-endpoint

Suppose

$$
\begin{gathered}
a\le0.998000008261,\quad b\le0.001975696112,\quad e\le0.000025436144,\\
M\le\max\{0.692600,\ a\cdot0.692623049876+bM+e\}.
\end{gathered}
$$

Then $M<0.692631675353$.
```

```{prf:proof} of [](#lem-grothendieck-lower-bounds-four-endpoint)
:nonumber:

If $M$ reached this endpoint then $M>0$ and $(1-b)M\le a\cdot0.692623049876+e$. Substitution of the upper bounds gives a contradiction by rational arithmetic.
```

```{prf:theorem} Finite quadrature at order 900
:label: thm-grothendieck-lower-bounds-four-grid

If a finite matrix has classical score at most $M\le0.692631675353$ and two families of unit vectors in $\mathbb R^3$ achieve at least $r^2$ for some $r\ge0.999996434097824$, then $K_G(3)>1.4437584993$.
```

```{prf:proof} of [](#thm-grothendieck-lower-bounds-four-grid)
:nonumber:

The square of the lower endpoint exceeds $1.4437584993\cdot0.692631675353$. In the order-900 example the integer Legendre recurrence supplies the required root estimate.
```

```{prf:theorem} Transfer from the four-rotation estimates
:label: thm-grothendieck-lower-bounds-four

Assume the hypotheses of the [angular endpoint lemma](#lem-grothendieck-lower-bounds-four-endpoint). Suppose that a finite matrix has classical score at most $M$ and that unit vectors in $\mathbb R^3$ on each side achieve at least $r^2$ with $r\ge1-10^{-12}$. Then $K_G(3)>1.443768796$.
```

```{prf:proof} of [](#thm-grothendieck-lower-bounds-four)
:nonumber:

Apply [](#lem-grothendieck-lower-bounds-four-endpoint) and use
$(1-10^{-12})^2>1.443768796\cdot0.692631675353$. The quadrature construction applies with $m=10^{12}$ because $r_m\ge1-1/m$ by the argument in the [paired proof](paired-rotations.md).
```

(kg3-four-replay)=
## Reproduction and scope

The [replay archive](certificate-k3-four/verification.zip) provides the proof, verifiers and their inputs, including the complete previous proof in `base.zip`. It works offline. Extract it into an empty writable directory on little-endian 64-bit Linux. The runs used Python 3.12.14, NumPy 2.3.5, GNU C++ 14.2 with OpenMP and GNU coreutils. Keep assertions enabled. Use at least 4 GB of free disk space for full mode. The thread count is adjustable.

### Main theorem

```bash
bash replay.sh 4
```

This checks the supplied hashes and correspondence to P, reuses the published cyclic dictionary, checks the high-degree bound and angular endpoint, regenerates the fine matrix, scores the dictionary and exhausts the two companion stages. It checks the hashes of both the generated matrix and the list of high signings. The directory `reference` contains recorded outputs. The run makes a new directory for the lists and logs.

```bash
bash replay.sh 4 full
```

This also runs P's original replay and its search over 142 cyclic starts. It passes every freshly generated list to the new calculation. The mathematical requirement is coverage and success on the resulting leaves. Floating-point price proposals can change their count. The expensive search used by this note was run for P. The new proof was replayed on its archived dictionary. We also restored the 142 original per-start lists and verified their individual digests. The published [base archive](certificate-k3-paired/verification.zip) has SHA-256

```text
397f31d16c7730ee30c11efea1fbba162e2e7094ce79e1a438607a67029c1dc6
```

### Entry calculation and filter search

```bash
python3 -B witness.py 0 809999
```

This encloses one entry of the order-900 example and both unit vectors. Use any pair of indices from 0 to 809999.

The search for the new filter is optional. Its objective trades the increase of $d'_1$ against the norm bound for the errors introduced by the high harmonics. The search first fits the polynomial and a price on all low degrees, then adjusts the diagonal weights. Finally it incorporates the arc bound and refits the polynomial and weights with a price only on degree one. It starts with the numerical checkpoint in the published archive. With SciPy 1.17.0, run

```bash
cd search
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 -B fit_filter.py
cmp filter.txt ../filter.txt
cmp weights.txt ../weights.txt
```

The last two commands compare the numerical output to the supplied inputs. The search can vary across machines. The proof uses the supplied integers and checks all the inequalities directly. Only the proof scripts and the files in the main directory and `base.zip` are needed for verification.

### Formal scope

The Lean companion proves the implication from diagonal dominance for signs, the unlisted score comparison, the price test, the four-way split, the gain and angular endpoint inequalities and the conditional transfers to the two finite ratios. The spherical arguments and the large computations are external to Lean.

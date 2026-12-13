---
title: Paired rotations and a degree-21 kernel
---

Pairing each rotation with a half-turn gives the earlier lower bound
$K_G(3)>1.44356675$. The [four-rotation proof](four-rotations.md) reuses the cyclic enumeration below. We use the [same convention for the ratio](index.md#the-constants)
as on the main page. The [archive](certificate-k3-paired/verification.zip)
contains the integer data, both search implementations, the original
records in compressed form and the verification scripts.
The [full replay](#kg3-paired-replay) includes the search.

## What changes in the proof

We use a degree-21 polynomial kernel on the sphere and bound its classical score by $U=0.692728618$. Its degree-one multiplier is one. Positive quadrature converts the kernel to finite matrices. A specific $810\,000\times810\,000$ matrix already has ratio above $1.44355635$. The larger bound follows either by taking the supremum or by choosing $m=10^{12}$ in the finite formula below.

The main step is a bound on an average over orientations. At a fixed axis the latitude rule averages over longitude. We pair every orientation with its half-turn. When one orientation exceeds the cutoff, its signing restricts the choices at the opposite orientation. An exhaustive search and a second enumeration of the remaining choices certify the paired estimate. The matrix of size $142\times168\,100$ serves this auxiliary purpose. Some individual signings exceed the cutoff.

Three polynomials distribute the harmonic coefficients over the choice of axis. Two of them correct the degree-one terms parallel and perpendicular to the first moment. Local Bernstein coefficients give rigorous integral bounds even at the boundary of the useful set of axes.

### Verification at a glance

| Step | Count |
|:---|---:|
| Cyclic starts checked | 142 of 142 |
| Internal nodes visited | 6,489,449,333 |
| Distinct signings reaching the fine grid | 406,117 |
| Signings needing the half-turn argument | 531 |
| Companion choices checked | 3,890 |

All decimal cutoffs denote exact rational numbers. The table of angular integrals below gives approximations for comparison.

## The kernel and its classical score

Use normalized area measure $\sigma$ on $S^2$. All functions are real and measurable. Let $P_l$ denote the Legendre polynomial with $P_l(1)=1$ and write $g_l$ for the degree-$l$ orthogonal projection. The addition theorem gives the projection kernel $(2l+1)P_l(x\cdot y)$. For a polynomial $T$, write

$$
 (T*g)(x)=\int T(x\cdot y)g(y)\,d\sigma(y).
$$

Its degree-$l$ multiplier is $\int_{-1}^1 T(t)P_l(t)\,dt/2$ by orthogonality.

### Positive filters

Let $r_n$ be the largest zero of $P_n$. Let $T_n$ be the polynomial

$$
 \left(\frac{P_n(t)}{t-r_n}\right)^2
$$

divided by its integral for $dt/2$ on $[-1,1]$. It has degree $2n-2$. Denote its multipliers by $\mu_l(n)$. We have $\mu_1(n)=r_n$ because $(t-r_n)T_n$ integrates to zero by orthogonality of $P_n$ to the quotient. Also

$$
 1-\tfrac12 l(l+1)(1-r_n)\le\mu_l(n)\le1,\qquad |\mu_l(n)|\le1.
$$

Indeed $|P_l|\le1$ and $|P_l'|\le l(l+1)/2$ by the expansion of $P_l'$ as the sum of $(2j+1)P_j$ for $j=l-1,l-3,\ldots\ge0$.

### Coefficients

Write $D=10^{15}$ and $\mathcal L=\{3,5,7,9,11,13,15,17,19,21\}$. The first line of `rows142.txt` gives $35,142$ followed by $Dc_l$ for $l\in\mathcal L$ in order. Set

$$
 k_0=0.9999657304217682,\qquad
 F_g=g_1+k_0\sum_{l\in\mathcal L}c_l g_l,\qquad
 \mathcal B(f,g)=\langle f,F_g\rangle,\qquad M=\sup_{f,g}\mathcal B(f,g)
$$

over odd sign functions. This form is symmetric. The same supremum holds for odd functions bounded by one in absolute value. For either fixed argument the other can be replaced by the sign of its field, choosing ties oddly. In particular $\int|F_g|\,d\sigma\le M$ for every odd sign $g$.

## Finite matrices and rank-three vectors

For even $m\ge12$, use the $m/2$ positive Gauss–Legendre nodes of order $m$ in increasing height and $2m$ longitudes $k\pi/m$ starting at zero. At each resulting point $x_i$ use the ordinary Gauss weight for $dt$ divided by $2m$, denoted by $v_i$. There are $m^2$ points. Adding their antipodes and halving all weights gives a full rule exact through degree $2m-1$ on $S^2$. Indeed, longitude averaging kills all nonzero frequencies in that range and leaves a polynomial in height. The half rule is therefore exact on even polynomials through the same degree.

Put $d_1=1$ and $d_l=k_0c_l$ for $l\in\mathcal L$. Define

$$
 H^{(m)}_{ij}=v_i v_j\!\!\sum_{l\in\{1\}\cup\mathcal L}
 (2l+1)d_l\mu_l(m)^2 P_l(x_i\cdot x_j).
$$ (eq-grothendieck-lower-bounds-paired-grid)

### Classical and vector values

For signs $a_i$ form the odd function

$$
 f_a(y)=\tfrac12\sum_i v_i a_i
 \left(T_m(y\cdot x_i)-T_m(-y\cdot x_i)\right).
$$

The sum with all signs positive and a plus between the two terms is one by exactness. Positivity gives $|f_a|\le1$. For any odd degree-$l$ harmonic $Y$,

$$
 \langle f_a,Y\rangle=\mu_l(m)\sum_i v_i a_i Y(x_i).
$$

The addition theorem now yields $a^\top H^{(m)}b=\mathcal B(f_a,f_b)\le M$.

Use the same unit vectors $x_i$ on both sides. Each $P_l(x_i\cdot x_j)(x_i\cdot x_j)$ is even and of degree at most 22 in each argument. The half rule integrates it exactly. Orthogonality gives vector score $r_m^2>0$. Thus $H^{(m)}\ne0$ and $M>0$. Also $r_m\to1$. To see this, integrate $t(1+t)^{2m-2}$ and $(1+t)^{2m-2}$ by the one-dimensional Gauss rule. The ratio $1-1/m$ is a weighted average of the nodes, at most $r_m$. Thus

$$
 K_G(3)\ge1/M.
$$

### A single finite witness

```{prf:theorem} From a finite grid to a lower bound
:label: thm-grothendieck-lower-bounds-paired-grid

Suppose a finite matrix has classical score at most $M\le0.692728618$
and a pair of unit vector families in $\mathbb R^3$ with score at least
$r^2$ for some $r\ge0.9999964$. Then $K_G(3)>1.44355635$.
```

```{prf:proof} of [](#thm-grothendieck-lower-bounds-paired-grid)
:nonumber:

The positive upper bound $U=0.692728618$ for the classical score
satisfies $1.44355635\,U<0.9999964^2\le r^2$.
```

For $m=900$, `cone.py` checks $P_{900}(0.9999964)<0$, so $r_{900}>0.9999964$. At $t=a/b$ it uses $Q_j=j!\,b^j P_j(t)$ with $Q_0=1$, $Q_1=a$ and $Q_{j+1}=(2j+1)aQ_j-j^2b^2Q_{j-1}$. The bound $M<U$ proved below therefore gives an $810\,000\times810\,000$ example. The optional `witness.py` encloses individual entries and vector coordinates.

## Small first moments

Write $m(g)=\sqrt3\int xg(x)\,d\sigma(x)$, so $g_1(x)=\sqrt3\,x\cdot m(g)$ and $\|g_1\|_2=\|m(g)\|$. For $|g|\le1$ the latter is at most $\sqrt3/2$ by integrating $|x\cdot e|$ for a unit vector $e$ parallel to $m(g)$. For the two odd signs put

$$
 p_+=(f+g)/2,\qquad p_-=(f-g)/2,\qquad t=\|m(p_+)\|.
$$

We will show $\mathcal B(f,g)<0.692600$ if $t\le0.587$. For the other pairs, symmetry lets us arrange $\|m(g)\|\ge t>0.587$.

### Regular polygons

Each key in `polygons.py` gives a positive integer $j$ after its initial letter. Rotate a regular $2j$-gon on a great circle uniformly. Sample $f$ at its points. Sample $g$ on the same polygon shifted by $\delta\pi/(2j)$ with $\delta=1$ for keys starting with `d` and zero otherwise. Call the strings $a,b$. Antipodality gives $a_{i+j}=-a_i$ and $b_{i+j}=-b_i$. Use the statistics

$$
 A_k=\frac1{2j}\sum_{i=0}^{j-1}(a_i a_{i+k}+b_i b_{i+k}),\qquad
 B_k=\frac1{2j}\sum_{i=0}^{j-1}(a_i b_{i+k}+b_i a_{i+k+\delta}).
$$

Divide each list of weights by $10^8$. Its first $\lfloor(j-1)/2\rfloor$ entries multiply $A_k$ starting at $k=1$. The rest multiply $B_k$ starting at zero. Keys beginning with `s` have only $A$ terms, so a single-string maximum suffices. For the other keys enumerate the two strings up to common rotation and negation. Each pair can be represented with the smallest first word under these operations, encoded by its first $j$ bits. The second word is unrestricted. Adding $5229991/10^8$ to the sum of the individual maxima gives

$$
 C_0=441748986381/800800000000.
$$

### Spectral form

The rotation average of a product at angle $\theta$ is $\sum_l P_l(\cos\theta)\langle f_l,g_l\rangle$ by the addition theorem and $L^2$ approximation. The marginals are uniform, so the approximation error tends to zero by Cauchy–Schwarz. Products of two samples of the same function give squared norms. Starting with the same constant offset, replace $A_k$ by $P_l(\cos(k\pi/j))$ and $B_k$ by $\pm P_l(\cos((k+\delta/2)\pi/j))$ to form $w_l^\pm$. Since $\|p_+\|_2^2+\|p_-\|_2^2=1$, averaging gives

$$
 \sum_{l\ {\rm odd}}\left(w_l^+\|(p_+)_l\|_2^2+w_l^-\|(p_-)_l\|_2^2\right)\le C_0.
$$ (eq-grothendieck-lower-bounds-paired-polygon)

## The infinite tail of the polygon inequality

Both $w_l^\pm$ are nonnegative for all odd $l\ge15$. Here are the details of the finite verification and the uniform bound after it.

For each required denominator $j\le26$, the positive cosine nodes other than one have the form $\cos(k\pi/j)$. The code brackets all positive roots of the Chebyshev polynomial of the second kind $U_{j-1}$ by disjoint intervals of width $1/B_0$, $B_0=10^{26}$, using exact signs and the known root count. For a true node $x$ put

$$
 E_x(u,v)=u^2+v^2-2xuv=(1-x^2)v^2+(u-xv)^2.
$$

The recurrence $w=((2l+1)xv-lu)/(l+1)$ gives

$$
 E_x(v,w)=(1-x^2)v^2+\left(\frac{l}{l+1}\right)^2(xv-u)^2\le E_x(u,v).
$$

Use the lower endpoint in the recurrence and round down in units of $1/B_0$. The computed values have absolute value at most two through $N=3601$ by direct check. Each step injects an error of at most $5/B_0$ in the second coordinate. The triangle inequality in $\sqrt{E_x}$ bounds the error in this norm by $5l/B_0$ at degree $l$. Since $1-x^2\ge0.01$, a scalar error of $50l/B_0$ suffices. The resulting lower bounds in [](#eq-grothendieck-lower-bounds-paired-polygon) are nonnegative for odd $15\le l\le N$.

For $l>N$ the recurrence gives

$$
 |P_l(x)|^2\le E_x(P_{N-1}(x),P_N(x))/(1-x^2).
$$

The code adds $10^{-14}$ in the numerator for the node and value errors, each below $10^{-18}$, and rounds the square root up. For each sign, the constant terms including $P_l(1)=1$ dominate the sum of the absolute tails.

### Applying the inequality

For $l\in\mathcal L$ define $e_l=k_0c_l$. The program `cone.py` checks $\pm e_l-w_l^\pm\le\epsilon$ with a common nonnegative $\epsilon<0.009815$, as well as $w_1^-\ge-1$ and $1-w_1^+>\epsilon$. The degree-one coefficients of the form are $1,-1$ in the two squared norms. Subtracting [](#eq-grothendieck-lower-bounds-paired-polygon) term by term gives

$$
 \mathcal B(f,g)\le C_0+\epsilon+(1-w_1^+-\epsilon)t^2.
$$

At $t=0.587$ the computed upper bound is below $0.692600$. This proves the claimed small-moment estimate.

## Choosing the axis for large moments

Now assume $m(g)=r e$ with $r>0.587$ and $e$ a unit vector. Take $u$ uniform on $S^2$, put $\xi=e\cdot u$ and $u_\perp=u-\xi e$. Define

$$
 s=r_{70},\quad \rho=0.914,\quad \kappa=(1-\rho)/s^2,\qquad
 S_u(x)=\sqrt3\,r\,x\cdot(\rho e+\kappa\xi u)+\sum_{l\in\mathcal L}c_l g_l(x).
$$

Use even polynomials $K,A$ of degrees at most $136,138$ and an odd polynomial $E$ of degree at most $137$. Their Legendre coefficients in increasing order of the indicated parity come from `density.txt`, `parallel.txt` and `transverse.txt` divided by $10^{16}$. Write $k_j$ for the coefficient of $P_j$ in $K$. Replace the constant Legendre coefficient in $A$ by

$$
 1-(\rho+\kappa/3)k_0-2\kappa k_2/15 .
$$

For the field

$$
 W_u(x)=K(\xi) S_u(x)+\sqrt3\,r\,x\cdot\big(A(\xi)e+E(\xi)u_\perp\big)
$$

we then have $\mathbb E_u W_u=F_g$. Indeed $\xi$ is uniform on $[-1,1]$, $\mathbb E[u_\perp\mid\xi]=0$ and $\mathbb E[\xi^2K(\xi)]=k_0/3+2k_2/15$. We allow signed weights and use absolute values where needed.

### A quadrature identity even for signs

Let $Q_u$ be the order-70 Gauss–Legendre rule for height $u\cdot x$ with uniform longitude, normalized to total mass one. It integrates polynomials in $x$ through degree 139. For $fW_u$, even in $x$, use just the 35 positive nodes $t_j$ with their ordinary Gauss weights $w_j$ for $dt$ on the full interval. We claim

$$
 \mathcal B(f,g)=\mathbb E_u Q_u[f W_u].
$$ (eq-grothendieck-lower-bounds-paired-axis)

At any fixed dot product $t$ the law of the uniform pair $(u,x)$ with $u\cdot x=t$ is exchangeable. Integrate with $x$ as the outer variable. At fixed $x$, $W_u(x)$ is polynomial in $u$ of degree at most 138. Its average on the circle $u\cdot x=t$ is polynomial in $t$ of at most that degree. Indeed substitute $u=tx+\sqrt{1-t^2}\,v$ with $v$ uniform on the perpendicular unit circle. Odd powers of $v$ vanish.

The full order-70 Gauss rule therefore gives the integral in $t$ for $dt/2$ exactly. This is equivalent to integrating $u$ uniformly before applying the field. The result is $\int f(x)F_g(x)\,d\sigma(x)$, proving [](#eq-grothendieck-lower-bounds-paired-axis).

## Combining the 142 rows

Let $\Psi(x)$ list the 253 orthonormal real harmonic coordinates in the eleven odd degrees through 21. At $x=(\sqrt{1-t^2}\cos\phi,\sqrt{1-t^2}\sin\phi,t)$ use the zonal coordinate $\sqrt{2l+1}P_l(t)$ and, for $k>0$, the cosine and sine of $k\phi$ multiplied by

$$
 (-1)^k\sqrt{2(2l+1)\frac{(l-k)!}{(l+k)!}}\,(1-t^2)^{k/2}\,P_l^{(k)}(t).
$$

The superscript denotes differentiation. The order is all zonal and cosine coordinates by increasing degree and order, followed by all sine coordinates in the same order. Degree one has indices $0,1,132$, corresponding to $\sqrt3$ times $(z,-x,-y)$ in Cartesian coordinates.

For fixed $u$, take $R$ uniformly among rotations sending the north pole to $u$. Put

$$
 b_R=\int\Psi(y)g(Ry)\,d\sigma(y),\qquad p_j=(\sqrt{1-t_j^2},0,t_j).
$$

By orthogonality $\|b_R\|_2\le1$. Let $\Lambda$ be diagonal with multipliers $\rho+\kappa,\rho,\rho$ at indices $0,1,132$ and $c_l$ on each higher block. The latitude rule is

$$
 Q_u[f S_u]=\mathbb E_R\sum_j w_j f(Rp_j)\,\Psi(p_j)^\top\Lambda b_R.
$$

### One constraint per latitude

Each remaining line of `rows142.txt` gives a zero-based latitude index $j(i)$ from equator to pole, a triple $(a,b,c)$ with $a^2+b^2=c^2$ and $c>0$, and an integer row $A_i$ of length 253. Take $\cos\phi_i=a/c$, $\sin\phi_i=b/c$. Let $Z_\phi$ rotate about the vertical and set $x_i'=Z_{\phi_i}p_{j(i)}$. Write $\Psi(Z_\phi y)=O_\phi\Psi(y)$. On a cosine and sine pair $O_\phi$ rotates by $k\phi$. The verifier `verify.py` checks

$$
 \sum_j\left\|\sum_{i:j(i)=j}O_{\phi_i}^\top A_i^\top/D
           -w_j\Lambda\Psi(p_j)\right\|_1<4\cdot10^{-12},
 \qquad \sum_i\|A_i/D\|_2<4.
$$ (eq-grothendieck-lower-bounds-paired-meridian)

In the expectation of $f(Rx_i')A_i b_R/D$ change variables to $R'=RZ_{\phi_i}$. It has the same conditional law and $b_R=O_{\phi_i} b_{R'}$ by substitution. The combined coefficient errors in [](#eq-grothendieck-lower-bounds-paired-meridian) therefore give

$$
 Q_u[f S_u]\le4\cdot10^{-12}+\mathbb E_R\sum_i |A_i b_R|/D.
$$ (eq-grothendieck-lower-bounds-paired-row-average)

The bounds returned in [](#eq-grothendieck-lower-bounds-paired-meridian) are below $3.819\cdot10^{-12}$ and $3.087$, respectively.

## The paired cone estimate

Write $z=(b_R)_0$, $v=((b_R)_1,(b_R)_{132})$ and $C=692\,720\,000\,000\,000$. Let $B(R)=\sum_i |A_i b_R|$ and $R'=R Z_\pi$. We use the following computational lemma, proved below.

**Paired estimate.** For any odd sign $g$ and any rotation $R$,

$$
 z\ge0.584,\quad \|v\|_2\le0.084z
 \quad\Longrightarrow\quad B(R)+B(R')\le 2C.
$$ (eq-grothendieck-lower-bounds-paired-cone)

The half-turn preserves $z$ and negates $v$. Applying it twice returns to $R$.

Write $h=0.996491$. If $|\xi|\ge h$, then $|z|=r|\xi|>0.584$ and $\|v\|_2/|z|=\sqrt{1-\xi^2}/|\xi|<0.084$. Apply [](#eq-grothendieck-lower-bounds-paired-cone) to $g$ or $-g$. Since $R$ and $R'$ have the same conditional distribution, [](#eq-grothendieck-lower-bounds-paired-row-average) applied with both signs of $f$ gives

$$
 |Q_u[f S_u]|\le G_* = C/D+4\cdot 10^{-12}.
$$

### A comparison on the remaining axes

Write $R_s P=T_{70}*P$. Since $T_{70}$ is nonnegative of degree 138 and $Q_u$ is exact through degree 139,

$$
 Q_u |R_s F_g|\le Q_u R_s|F_g|=\int |F_g|\,d\sigma\le M.
$$

The equality holds because $Q_u$ integrates the translated filter exactly. For any polynomial field $V$ of degree at most 21 and any real $d$, Cauchy–Schwarz and exactness of $Q_u$ on the squared residual give

$$
 |Q_u[f V]|\le |d|M+\|V-dR_s F_g\|_2 .
$$

We will apply this inequality with a separate multiplier for each Bernstein coefficient on each interval of $[0,h]$.

Both $W_u$ and $Q_u$ are unchanged when $u$ is replaced by $-u$. Hence we may take $\xi\ge0$ and integrate it with uniform measure on $[0,1]$ in [](#eq-grothendieck-lower-bounds-paired-axis).

## Integrating the estimates

On an interval $[l,r']$ write each polynomial in the degree-138 Bernstein basis in $y=(\xi-l)/(r'-l)$. Its basis functions $\binom{138}j y^j(1-y)^{138-j}$ are nonnegative and have equal integral $(r'-l)/139$ in $\xi$. Write $q=1-l^2$. The following bounds treat each basis index separately. Other factors such as $Q_u$ may still depend on the axis. The bounds are uniform on the interval.

### Intervals above the cutoff

Let $k,x,y'$ be the corresponding coefficients of $K,A,E$. For the term multiplying this basis function in $W_u$, the estimate from [](#eq-grothendieck-lower-bounds-paired-cone) and Cauchy–Schwarz give

$$
 |k|G_*+\sqrt{(3/4)(x^2+q(y')^2)}.
$$

Here $e\perp u_\perp$, $\|u_\perp\|^2\le q$ and $r^2\le3/4$.

### Intervals below the cutoff

Use the coefficients $k,x,y'$ of the three polynomials

$$
 K,\qquad X=A+(\rho-s+\kappa\xi^2)K,\qquad Y=E+\kappa\xi K.
$$

Choose any real $\delta$ and take $d=k+\delta$ in the comparison above. The degree-one residual has vector $r[(x-s\delta)e+y'u_\perp]$. The higher multipliers are $c_j[k-(k+\delta)k_0\mu_j(70)]$ for $j\in\mathcal L$. Let $d_*$ be the largest absolute value of these multipliers. With $T=r^2$ the residual has squared norm at most

$$
 T\big((x-s\delta)^2+q(y')^2\big)+(1-T)d_*^2.
$$

Indeed the remaining squared harmonic norms sum to at most $1-T$. Take the maximum at $T\in\{0.587^2,3/4\}$ by affinity. The bound for this index is $|k+\delta|M$ plus the square root of that maximum.

### Final comparison

Sum with the Bernstein integral weights. Write $a,b$ for the resulting upper bounds on the coefficients of $G_*,M$ and $e_*$ for the residual bound. By [](#eq-grothendieck-lower-bounds-paired-axis), large-moment pairs give $\mathcal B(f,g)\le aG_*+bM+e_*$. The small-moment estimate and $0\le b<1$ now give

$$
 M\le\max\{0.692600,(aG_*+e_*)/(1-b)\}<U<1/1.44356675.
$$ (eq-grothendieck-lower-bounds-paired-average)

This argument does not require the supremum to be attained.

## Verifying the angular integrals

The program `bands.py` uses rational enclosures throughout the proof of [](#eq-grothendieck-lower-bounds-paired-average). The inequalities on $a,b,e_*$ used in [](#lem-grothendieck-lower-bounds-paired-endpoint) are checked with rational arithmetic in `cone.py`. The following values are decimal approximations.

| Quantity | Value |
|:---|---:|
| Upper bound for small moments | 0.69259911875051 |
| Weight $a$ on the good range | 0.99800121096873 |
| Weight $b$ on the other range | 0.00197449746447 |
| Total residual $e_*$ | 0.00002542780040 |
| Second term of [](#eq-grothendieck-lower-bounds-paired-average) | 0.69272861756560 |

### Constructing the local coefficients

For degree $n=138$, the Bernstein coefficient of the monomial $\xi^j$ on $[0,1]$ at index $i$ is $\binom ij/\binom nj$ with zero for $i<j$. This follows by the binomial theorem. To split at parameter $s'$ repeatedly replace adjacent values $u,v$ by $(1-s')u+s'v$. Reading the left endpoints of the successive lists gives the left coefficients. Reading the right endpoints backwards gives the right coefficients. This is the de Casteljau identity, obtained by substituting the two affine changes of variable in the Bernstein expansion.

The first split at $h$ uses directed arithmetic. The program rounds the coefficients in units of $1/Q$, $Q=10^{22}$, to within one unit. Each subsequent bisection averages two integers with downward rounding. There are at most 20 bisections along a path and at most 138 averaging steps in one split. The error in any coefficient is at most $1+20\cdot138=2761$ units. The final partition has 32 intervals above $h$ and 1,448 below.

### Error bounds for each coefficient

Below $h$ take $\delta=d/Q$ for a proposed integer $d$. Floating point helps select $d$. Every choice satisfying the checked size bound is valid. Write $z$ for the stored integer for $k$. The verifier checks $|z|,|d|\le10^4 Q$. It approximates $s$, $|c_j|(1-k_0\mu_j(70))$ and $|c_j|k_0\mu_j(70)$ to within one unit, with all rounded magnitudes at most $Q$.

The error in $x-s\delta$ in these units is at most $2761+10^4$ before the final division rounding. For the higher multipliers it is at most $2761(1+1/Q)+2\cdot10^4$. The code takes absolute values, divides down and adds 14,000 and 24,000 units respectively. It bounds $q(y')^2$ by integer division plus one and takes an upper square root by integer square root plus one. The sums and integral weights use exact integers and fractions.

## Two representations of the same moment vector

We turn to the cone lemma. For $m\in\{80,410\}$ use the half rule with $m^2$ points $y_j$ and weights $v_j$ defined before [](#eq-grothendieck-lower-bounds-paired-grid). Set

$$
 \gamma_j^{(m)}=(T_{m-10}*g)(Ry_j),\qquad
 V_{jk}^{(m)}=v_j\Psi_k(y_j)
 \frac{1}{\mu_{l(k)}(m-10)},
$$

where $l(k)$ is the degree of coordinate $k$. The multipliers in the denominators are positive by the verified brackets. Then

$$
 b_R=(V^{(m)})^\top\gamma^{(m)},\qquad |\gamma_j^{(m)}|\le1.
$$ (eq-grothendieck-lower-bounds-paired-moments)

In fact the rotated filtered function is odd, bounded by one and of degree at most $2m-22$. Multiplying by $\Psi_k$ produces an even polynomial of degree at most $2m-1$, so the rule is exact. Dividing by the filter multiplier recovers the coefficient for $g$. Rotation commutes with these convolutions. In particular [](#eq-grothendieck-lower-bounds-paired-moments) applies with the same $b_R$ in both rules, although the two lists $\gamma^{(m)}$ may differ.

### Why checking prefixes suffices

The file `order.txt` gives 142 lines in a cyclic order. Each line contains a distinct original row number $i$ starting at zero, a positive integer $c_i'$ and an integer row $W_i$ of length 253. The program `table.py` verifies the permutation and

$$
 \sum_i c_i'=C,\qquad \sum_i W_i=0,\qquad
 \max_{i,\pm}\|W_i\pm A_i\|_1\le D.
$$

Suppose $B(R)>C$ at an orientation satisfying the cone conditions of [](#eq-grothendieck-lower-bounds-paired-cone). Choose signs $a_i$ realizing $\sum_i|A_i b_R|$. The numbers

$$
 (W_i+a_i A_i)b_R-c_i'
$$

have strictly positive total. In some cyclic shift all nonempty prefix sums are strictly positive. To see this, form the running sums starting at zero. Begin just after the last minimum before the final term. Subsequent sums stay strictly above that minimum, and every wraparound sum gains the positive total.

For each of 142 possible starts we therefore branch over the two signs at each row. At a prefix of length $k$, write $I_k$ for its set of rows. A necessary condition for this start to witness a violation is

$$
 \sum_{i\in I_k}(W_i+a_i A_i)b_R>\sum_{i\in I_k}c_i'.
$$ (eq-grothendieck-lower-bounds-paired-prefix)

A failed necessary condition eliminates every extension of that prefix for this start. The next section gives exact integer tests of [](#eq-grothendieck-lower-bounds-paired-prefix).

## Eliminating prefixes on 6,400 points

Use $V=V^{(80)}$, $\gamma=\gamma^{(80)}$, $S=2^{36}$ and $L_*=4096$. Construct a rational approximation $\widehat V$ with denominator $D$ and coordinate errors at most $4/D$. A common permutation of the columns of the search tables is harmless. Round the following rows coordinatewise to nearest integers, resolving ties upwards.

$$
 R_i^\pm=\operatorname{round}\big((S/D)(W_i\pm A_i)\widehat V^\top\big),
 \qquad
 P_j=\operatorname{round}\big((S/L_*)\widehat V_{:,j}^\top\big),\quad j=0,1,132.
$$

Each rounded row differs in $\ell_1$ from the expression with exact $V$ before rounding by at most

$$
 E=6400/2+4=3204.
$$

Indeed the rounding costs at most half a unit per entry. Using $\|(W_i\pm A_i)/D\|_1\le1$, the input error costs at most $4S\cdot6400/D<4$. The $P_j$ have a smaller input error.

### Integer tests

Let $F=\sum_{i\in I_k}R_i^{a_i}$ and

$$
 c_*=\left\lfloor (S/D)\sum_{i\in I_k} c_i'\right\rfloor-kE.
$$

By [](#eq-grothendieck-lower-bounds-paired-moments) and [](#eq-grothendieck-lower-bounds-paired-prefix), $F\gamma>c_*$, so $\|F\|_1>c_*$ is necessary. A further test uses integers $h',u',w',q'$ satisfying

$$
 h'\ge q'\ge0,\qquad 10^6(h'-q')^2\ge7056((u')^2+(w')^2).
$$

On the cone, $h'z+u'v_1+w'v_2\ge0.584q'$ by Cauchy–Schwarz. Add this inequality scaled by $S/L_*$ and deduct the rounding errors. It follows that

$$
 \begin{aligned}
 \|F+h'P_0+u'P_1+w'P_{132}\|_1
 &>c_*+\lfloor 0.584 q'S/L_*\rfloor\\
 &\quad -(h'+|u'|+|w'|)E .
 \end{aligned}
$$ (eq-grothendieck-lower-bounds-paired-price)

Failure of either strict test prunes the prefix. Floating point only proposes multipliers and decides which tests to try. Each pruning decision uses integers and requires a valid multiplier. Skipping a test retains the branch.

The exhaustive search descends on both signs at each surviving internal node with no depth or time cutoff. At depth 142 it records the signing in the original row order. Every possible violation must appear in this list for at least one start.

## Checking all remaining signs on 168,100 points

Use [](#eq-grothendieck-lower-bounds-paired-moments) at $m=410$. As on the coarse grid, let $Y$ be an integer table with $|Y_{jk}/D-V^{(410)}_{jk}|\le4/D$. Set

$$
 G_{ij}=\left\lfloor A_iY_j^\top/D+1/2\right\rfloor .
$$

For any signs $a$ the rounding estimates give

$$
 |a^\top A b_R-a^\top G\gamma^{(410)}|
 \le(4\cdot4\cdot16+71)\,168100 <55\,000\,000.
$$ (eq-grothendieck-lower-bounds-paired-fine)

In fact the coordinate errors in the moment vector have Euclidean norm at most $4\sqrt{253}\cdot168100/D$. Apply [](#eq-grothendieck-lower-bounds-paired-meridian) and $\sqrt{253}<16$. Rounding $G$ costs at most $142/2$ per column.

Let $U_0=C-55\,000\,000=692\,719\,945\,000\,000$. For every recorded mask evaluate $\|a^\top G\|_1$. Only signings with score strictly above $U_0$ can witness $B(R)>C$ as in the cyclic argument.

### Pairing with the opposite longitude

The half-turn induces a permutation $P$ interchanging the two halves of each ring of 820 points. With $\gamma'=\gamma^{(410)}(R')$ we have $\gamma^{(410)}(R)=P\gamma'$ exactly. For a surviving high mask let $H=a^\top GP$. Its role as a witness at $R$ requires $H\gamma'>U_0$.

The following lemma explains why a check on only the unforced rows suffices.

```{prf:lemma} The companion signing
:label: lem-grothendieck-lower-bounds-paired-score

Let $G$ be a real matrix with rows $G_i$, let $H$ be a row with the
same number of columns and let $\|\gamma\|_\infty\le1$. Suppose
$H\gamma>U_0$ and every sign vector $d$ satisfying
$\|2H+d_i G_i\|_1>2U_0$ for every $i$ also satisfies
$\|H+d^\top G\|_1\le 2U_0$. Then

$$
 H\gamma+\sum_i |G_i\gamma|\le 2U_0 .
$$

```

```{prf:proof} of [](#lem-grothendieck-lower-bounds-paired-score)
:nonumber:

Choose $d_i$ so that $d_i G_i\gamma=|G_i\gamma|$, breaking ties
positively. Each row passes the test because
$\|2H+d_iG_i\|_1\ge 2H\gamma+|G_i\gamma|>2U_0$.
The sum to bound is $(H+d^\top G)\gamma\le\|H+d^\top G\|_1$.
```

Apply the lemma with $\gamma=\gamma'$. For $s'\in\{\pm1\}$, if $\|2H+s'G_i\|_1\le 2U_0$ then $s'G_i\gamma'<0$. This forces the sign $-s'$ at row $i$ in any signing maximizing $d^\top G\gamma'$. For every high mask, `pair.cpp` enumerates both choices on all the remaining rows and verifies

$$
 \|H+d^\top G\|_1\le 2U_0 .
$$

Combining the two uses of [](#eq-grothendieck-lower-bounds-paired-fine), we obtain

$$
 B(R)+B(R')\le H\gamma'+\max_d d^\top G\gamma'+110\,000\,000\le 2C .
$$

If the second orientation exceeds $C$, interchange $R$ and $R'$. If neither exceeds $C$, the sum bound is immediate. This proves [](#eq-grothendieck-lower-bounds-paired-cone).

## Results of the exhaustive check

| Quantity | Value |
|:---|---:|
| Cyclic starts completed | 142 of 142 |
| Internal nodes visited | 6,489,449,333 |
| Surviving leaves with repetitions | 20,010,697 |
| Distinct surviving signings | 406,117 |
| Largest individual score among these signings | 692,763,312,971,595 |
| Signings above $U_0$ | 531 |
| Largest number of unforced companion signs | 7 |
| Total companion signings checked | 3,890 |
| Largest paired score checked | 1,385,367,613,920,758 |
| Allowed paired score $2U_0$ | 1,385,439,890,000,000 |

The individual maximum exceeds $U_0$. The paired score check is essential for this certificate. The numerical result is a bound on the rotation average needed for the latitude rule.

### Representation of the masks

In each `start` file a record is three little-endian 64-bit words. Bit $i$ is one for a negative sign at original row $i$, and unused bits are zero. The program `end.cpp` sorts the records, removes duplicates and processes the matrix in blocks of 256 columns. It starts with the all-positive column sums and adds or subtracts twice each row whose sign changes. It computes the norm anew for each record and checks the 15 largest scores by direct summation.

The file `survivors.txt` lists all exceptions to the individual cutoff. Its columns are the decimal score and the three mask words in hexadecimal, least significant word first. The program `pair.cpp` recomputes these individual scores directly. It then uses a Gray code on the unforced companion signs, changing exactly one sign at each step. The magnitude bound $|G_{ij}|\le6\cdot10^9$ gives $3\cdot142\cdot168100\cdot6\cdot10^9<2^{63}$, which covers all the field sums and norms in these tests.

## Directed arithmetic and implementation details

### Generating the tables

Intervals in `basis.py` have integer endpoints in units of $10^{-410}$ and round outwards, including integer square roots. Newton steps propose roots. The proof checks opposite polynomial signs at the two endpoints, disjoint ordered brackets and the required root count. Parity supplies the other Gauss nodes. At a zero $x$ of $P_n$ the ordinary Gauss weight is $2(1-x^2)/(nP_{n-1}(x))^2$.

The interior cosines $\cos(k\pi/m)$ for $0<k<m$ are the descending roots of $U_{m-1}$. The central root is zero. Positive square roots give the sines on this interval, and antipodes complete the rule. Higher frequencies use complex multiplication. The code evaluates differentiated Legendre polynomials from their binomial coefficients.

For both grids each weighted latitude factor and each trigonometric factor is approximated within $10^{-18}$. Both magnitudes are at most $1+2\cdot10^{-18}$ by direct checks. After rounding their product to the nearest $1/D$, the error is less than $1/D$. On each grid we also approximate each multiplier ratio within $1/D$. The ratios lie in $(0,2)$ and the rounded weighted coordinates before rescaling have magnitude below one. Rounding the product once more gives the stated $4/D$ error.

To compute $\mu_l(m-10)$, `table.py` applies the full order-$m$ Gauss rule to the unnormalized filter times $P_l$ and divides by the computed mass. The degree is at most $2m-1$. The quotient at each node has a verified nonzero denominator. The permutation in `columns.bin` is checked to be a bijection. The program `columns.py` places a stratified sample of 1,280 columns first for use in proposing prices.

### Integer ranges

For $G$, `verify.py` splits entries of $A,Y$ into quotient and remainder in base $10^7$. It forms the three powers of the base separately in the dot products, propagating carries by floor division. Each part of a factor has magnitude at most $10^7$ and $3\cdot253\cdot10^{14}<2^{63}$. Since $D=10(10^7)^2$, adding five to the high part and dividing down by ten implements the required rounding even for negative entries.

The coarse rows and multipliers use arbitrary-precision integers before conversion. Costs are positive and total $C$. The prefix threshold multiplies by $S$ in signed 128-bit arithmetic before division by $D$. All subsequent scalar operations in the pruning comparisons fit signed 64 bits, with $q'\le1300$ and $h'+|u'|+|w'|\le3072$. Each of the three integer price rows has $\ell_1$ norm below $2^{25}$, which also bounds the signed sums used to suggest prices.

## Auditing the two computations

### Cyclic search

For each coarse column $j$, let

$$
 b_j^*=\sum_i\max(|R_{i,j}^+|,|R_{i,j}^-|)
 +3072\max_{k\in\{0,1,132\}}|P_{k,j}|.
$$

The optimized program `cover.cpp` checks that every $b_j^*$ is below $2^{31}-1$. This covers all intermediate signed fields, including products and partial sums when adding prices. It accumulates absolute values separately in 128 lanes. The largest sum of $b_j^*$ over a residue class modulo 128 is $3\,477\,040\,097<2^{32}$. Thus the 32-bit modular additions compute the exact unsigned sums. They are widened as unsigned values before the final reduction.

The program `plain.cpp` supplies another implementation with ordinary loops and 64-bit norm sums. It carries the selected mask down the recursion and forms each cost threshold from the current prefix. Both implementations try the zero price first and optionally use prices from signed moment sums. For clarity the search can be summarized as follows.

```text
for each start i in 0..141
    visit(i, length = 0, field = 0, cost = 0, mask = empty)

visit(i, length, field, cost, mask)
    if length == 142
        record mask and return
    for a in [+1, -1]
        new_field = field + row(i,a)
        new_cost = cost + budget(i)
        if zero-price test fails then continue
        if any valid price rules out the prefix then continue
        visit((i+1) mod 142, length+1, new_field, new_cost,
              mask with original row i assigned sign a)
```

### Entry oracle for the finite matrix

The optional `witness.py` brackets individual roots by counting sign variations of the consecutive Legendre or Chebyshev polynomials at rational endpoints. Interlacing gives the number of roots above the endpoint. To evaluate the filter moments, use the identity

$$
 (t-r_n)^2 T_n(t)=(1-r_n^2)P_n(t)^2.
$$

Indeed the Gauss rule of order $n$ integrates the squared quotient exactly, with only the node $r_n$ contributing. Its integral for $dt/2$ is $1/(1-r_n^2)$. Starting with moments $1,r_n$, the displayed identity generates the next moments. Integrals of $t^j P_n(t)^2$ follow by repeated multiplication of $P_n$ by $t$ in the Legendre basis. This gives a second method for the filter multipliers used in [](#eq-grothendieck-lower-bounds-paired-grid).

(kg3-paired-replay)=
## Reproduction

Extract the [paired rotations archive](certificate-k3-paired/verification.zip)
to a writable directory. Its SHA-256 digest is
`397f31d16c7730ee30c11efea1fbba162e2e7094ce79e1a438607a67029c1dc6`.
 The verification environment used here was little-endian Linux x86-64, Python 3.12.14, NumPy 2.3.5, GNU C++ 14.2 with OpenMP, and GNU coreutils. Keep assertions enabled. Verification uses the supplied integer data and works offline.

### Complete replay

```bash
bash replay.sh 4
```

The argument selects the number of threads. The script verifies `SHA256SUMS`. The dictionary `reference/masks.bin`
contains one copy of each distinct mask. Each row of `reference/membership.bin`
indicates which masks occur at that start. The program `restore.py` restores
the cyclic depth-first order with the positive branch first. The script compares
all 142 files with their original hashes in `STARTS`. The full replay proceeds
as follows.

1. `cone.py` checks the polygon inequality, its infinite tail, the angular integrals from `bands.py`, the rational comparisons in [](#eq-grothendieck-lower-bounds-paired-average) and the finite witness root sign.
2. `verify.py` checks [](#eq-grothendieck-lower-bounds-paired-meridian) and reconstructs `game142.bin`, a row-major array of signed little-endian 64-bit integers. `table.py` builds `test80.bin` for pruning. The two hashes are in `GENERATED`.
3. The script selects `cover.cpp` on AVX-512F machines or `plain.cpp` otherwise. It recomputes all 142 starts in a fresh directory. `audit.py` checks coverage and file lengths and compares the surviving sign lists with the reference run.
4. `end.cpp` scores every distinct signing in the new output on the fine grid. `pair.cpp` verifies the half-turn estimate for all signings above $U_0$.

A complete replay visits several billion internal nodes. The optimized run used four threads. Hardware and floating-point proposals can affect run time and the list of leaves. The logical requirement is that all starts finish and all resulting leaves pass.

### Additional checks

```bash
bash replay.sh 4 quick
python3 -B extras.py
python3 -B witness.py 0 809999
```

Quick mode regenerates both tables, scores the archived leaves and checks the paired estimates. **It skips the exhaustive prefix search** and is insufficient on its own. The second command repeats the finite polygon maxima without symmetry reduction and checks the integer tables using arbitrary-precision dot products. The last command prints enclosures for a selected entry of [](#eq-grothendieck-lower-bounds-paired-grid) at $m=900$ and its two vectors, with zero-based indices.

Use `bash replay.sh 4 plain` to force the alternative implementation. The independent run on start 30 matched all 40,942,560 internal nodes and all 134,138 output records. The full search used `cover.cpp`. The optional numerical discovery scripts and their instructions are in `search/`. The [formal scope](index.md#formal-scope) lists the parts proved in Lean.

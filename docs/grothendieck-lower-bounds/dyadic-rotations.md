---
title: Dyadic rotations and the lower bound in dimension three
---

## Result

We give a computer-assisted proof that

$$
 \boxed{K_G(3)>1.44434386422.}
$$

For a real matrix $H$, let $Q_d(H)$ be the largest value of $\sum_{ij}H_{ij}\langle x_i,y_j\rangle$ for unit vectors in $\mathbb R^d$. Thus $Q_1$ is the sign maximum. The real constant $K_G(3)$ is the supremum of $Q_3(H)/Q_1(H)$ over finite nonzero real matrices. Already a matrix of order $810\,000$ below gives a ratio above $1.44433356346$.

This calculation starts from the published [paired-rotation construction](paired-rotations.md) and [four-rotation filter](four-rotations.md). We jointly optimize the harmonic coefficients and the 142 rows used to estimate the sign value. Changing these rows requires a fresh enumeration of all cyclic starts. We use a common set of samples for 16 rotations, then integrate over the axis with a bound that retains the same harmonic energies on every latitude interval.

### Structure of the proof

The rotation argument has two finite searches. A cyclic prefix test covers the starting signings of any violation of the mean bound. The next search extends each possible starting signing by successively doubling the number of rotations. A linear inequality forces most of the new signs. A secant of the absolute value bounds all completions of a partially specified signing. The last list is empty.

The 142 rows belong to an auxiliary estimate. The Grothendieck matrices themselves are given by (1), with the same points on both sides. All numerical cutoffs in the proof are rational. The [archive](certificate-k3-dyadic/verification.zip) includes the computation and all data. Its file `REPLAY.md` describes the inputs, the search procedure and the scope of each verification mode.

## The kernel and its classical score

Use probability area measure $\sigma$ on $S^2$. All functions are real and measurable. Let $P_l$ denote the Legendre polynomial with $P_l(1)=1$ and write $g_l$ for the degree-$l$ orthogonal projection. The addition theorem gives the projection kernel $(2l+1)P_l(x\cdot y)$. For a polynomial $T$, write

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
 k_0=0.999937,\qquad
 F_g=g_1+k_0\sum_{l\in\mathcal L}c_l g_l,\qquad
 \mathcal B(f,g)=\langle f,F_g\rangle,\qquad M=\sup_{f,g}\mathcal B(f,g)
$$

over odd sign functions. This form is symmetric. The same supremum holds for odd functions bounded by one in absolute value. For either fixed argument the other can be replaced by the sign of its field, choosing ties oddly. In particular $\int|F_g|\,d\sigma\le M$ for every odd sign $g$.

The ten integers $Dc_l$, in increasing order of $l$, are

```text
-677120330488512   483849243727984  -249662042304690
  85138888812188    -7551814167267    -9832431134753
   4823648804361    -1709154049270        2285278736
  -1344034909000
```

We will prove $M<U_0=0.692355902752$.

## Finite matrices and rank-three vectors

For even $m\ge12$, use the $m/2$ positive Gauss–Legendre nodes of order $m$ in increasing height and $2m$ longitudes $k\pi/m$ starting at zero. At each resulting point $x_i$ use the ordinary Gauss weight for $dt$ divided by $2m$, denoted by $v_i$. There are $m^2$ points. Adding their antipodes and halving all weights gives a full rule exact through degree $2m-1$ on $S^2$. Indeed, longitude averaging kills all nonzero frequencies in that range and leaves a polynomial in height. The half rule is therefore exact on even polynomials through the same degree.

Put $\lambda_1=1$ and $\lambda_l=k_0c_l$ for $l\in\mathcal L$. Define

$$
 H^{(m)}_{ij}=v_i v_j\!\!\sum_{l\in\{1\}\cup\mathcal L}
 (2l+1)\lambda_l\mu_l(m)^2 P_l(x_i\cdot x_j). \tag{1}
$$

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

For $m=900$, `shared_energy.py` checks $P_{900}(0.999996434097824)<0$, so $r_{900}>0.999996434097824$. At $t=a/b$ it uses $Q_j=j!\,b^j P_j(t)$ with $Q_0=1$, $Q_1=a$ and $Q_{j+1}=(2j+1)aQ_j-j^2b^2Q_{j-1}$. The bound $M<U_0$ proved below gives a ratio exceeding $0.999996434097824^2/U_0>1.44433356346$. The optional `witness.py` encloses individual entries and vector coordinates.

## Reduction to polynomial signs

For the supremum defining $M$ it suffices to consider pairs in which each sign is the sign of a nonzero odd spherical polynomial of degree at most 21. In fact for a pair of positive score first replace $f$ by the sign of $F_g$, then $g$ by the sign of the new $F_f$. Neither polynomial vanishes identically since the score stays positive. Choose odd values on their null sets. We assume this restriction for the rest of the estimate on $M$.

## Small first moments

Write $m(g)=\sqrt3\int xg(x)\,d\sigma(x)$, so $g_1(x)=\sqrt3\,x\cdot m(g)$ and $\|g_1\|_2=\|m(g)\|$. For $|g|\le1$ the latter is at most $\sqrt3/2$ by integrating $|x\cdot e|$ for a unit vector $e$ parallel to $m(g)$. For the two odd signs put

$$
 p_+=(f+g)/2,\qquad p_-=(f-g)/2,\qquad t=\|m(p_+)\|.
$$

We will show $\mathcal B(f,g)<0.691273$ if $t\le0.584$. For the other pairs, symmetry lets us arrange $\|m(g)\|\ge t>0.584$.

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
 \tag{2}
$$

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

Use the lower endpoint in the recurrence and round down in units of $1/B_0$. The computed values have absolute value at most two through $N=3601$ by direct check. Each step injects an error of at most $5/B_0$ in the second coordinate. The triangle inequality in $\sqrt{E_x}$ bounds the error in this norm by $5l/B_0$ at degree $l$. Since $1-x^2\ge0.01$, a scalar error of $50l/B_0$ suffices. The resulting lower bounds in (2) are nonnegative for odd $15\le l\le N$.

For $l>N$ the recurrence gives

$$
 |P_l(x)|^2\le E_x(P_{N-1}(x),P_N(x))/(1-x^2).
$$

The code adds $10^{-14}$ in the numerator for the node and value errors, each below $10^{-18}$, and rounds the square root up. For each sign, the constant terms including $P_l(1)=1$ dominate the sum of the absolute tails.

### Applying the inequality

For $l\in\mathcal L$ define $e_l=k_0c_l$. The program `shared_energy.py` checks $\pm e_l-w_l^\pm\le\epsilon$ with a common nonnegative $\epsilon=\max(0,\max_{l\in\mathcal L,\pm}(\pm e_l-w_l^\pm))$, as well as $w_1^-\ge-1$ and $1-w_1^+>\epsilon$. The degree-one coefficients of the form are $1,-1$ in the two squared norms. Subtracting (2) term by term gives

$$
 \mathcal B(f,g)\le C_0+\epsilon+(1-w_1^+-\epsilon)t^2.
$$

At $t=0.584$ the computed upper bound is below $0.691273$. This proves the claimed small-moment estimate.

## Choosing the axis for large moments

Now assume $m(g)=r e$ with $r>0.584$ and $e$ a unit vector. Take $u$ uniform on $S^2$, put $\xi=e\cdot u$ and $u_\perp=u-\xi e$. Define

$$
 s=r_{70},\quad \rho=0.898,\quad \kappa=(1-\rho)/s^2,\qquad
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
 \mathcal B(f,g)=\mathbb E_u Q_u[f W_u]. \tag{3}
$$

At any fixed dot product $t$ the law of the uniform pair $(u,x)$ with $u\cdot x=t$ is exchangeable. Integrate with $x$ as the outer variable. At fixed $x$, $W_u(x)$ is polynomial in $u$ of degree at most 138. Its average on the circle $u\cdot x=t$ is polynomial in $t$ of at most that degree. Indeed substitute $u=tx+\sqrt{1-t^2}\,v$ with $v$ uniform on the perpendicular unit circle. Odd powers of $v$ vanish.

The full order-70 Gauss rule therefore gives the integral in $t$ for $dt/2$ exactly. This is equivalent to integrating $u$ uniformly before applying the field. The result is $\int f(x)F_g(x)\,d\sigma(x)$, proving (3).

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
           -w_j\Lambda\Psi(p_j)\right\|_1<6\cdot10^{-12},
 \qquad \sum_i\|A_i/D\|_2<4. \tag{4}
$$

In the expectation of $f(Rx_i')A_i b_R/D$ change variables to $R'=RZ_{\phi_i}$. It has the same conditional law and $b_R=O_{\phi_i} b_{R'}$ by substitution. The combined coefficient errors in (4) therefore give

$$
 Q_u[f S_u]\le6\cdot10^{-12}+\mathbb E_R\sum_i |A_i b_R|/D. \tag{5}
$$

The bounds returned in (4) are below $3.806\cdot10^{-12}$ and $3.082$, respectively.

## The cap estimate

Let $h=0.996494$. With $J=16$ and $u_*=0.692350$, the central claim for $|\xi|\ge h$ is

$$
 \frac1J\sum_{j=0}^{J-1} \frac{\|A b_{R Z_{2\pi j/J}}\|_1}{D}\le u_* .\tag{6}
$$

Here $A$ without an argument denotes the integer matrix with rows $A_i$. This claim is proved below by the two searches. The conditional law of $R$ is invariant under right multiplication by each of the $J$ rotations. Applying (5) with either choice of sign of $f$ therefore gives

$$
 |Q_u[fS_u]|\le G_* = u_*+6\cdot10^{-12}=0.692350000006 .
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

Both $W_u$ and $Q_u$ are unchanged when $u$ is replaced by $-u$. Hence we may take $\xi\ge0$ and integrate it with uniform measure on $[0,1]$ in (3).

## The same harmonic energies on every interval

Let $f_l^Q$ denote the vector of inner products of $f$ with the degree-$l$ harmonics using $Q_u$. The odd harmonics through degree 21 are jointly orthonormal under this rule by exactness. Thus $\sum_l\|f_l^Q\|^2\le1$ for these blocks. The first block satisfies

$$
 \|f_1^Q\|^2\le 3\left(\sum_{j=1}^{35} w_j t_j\right)^2<\omega=0.75025 .
$$

Indeed, the projection on any unit vector $v$ is at most $\sqrt3\, Q_u|v\cdot x|$. Use the polynomial $L$ of degree at most 69 matching $\sqrt z$ and its first derivative at the 35 positive squared nodes $t_j^2$. The Hermite remainder for $\sqrt z-L(z)$ is nonpositive on $(0,1]$ since the 70th derivative is negative and all node factors occur squared. Continuity covers zero. Now $L((v\cdot x)^2)$ has degree at most 138, so $Q_u$ gives its spherical integral. The order-70 rule with pole $v$ evaluates this as $\sum_j w_j t_j$. The strict comparison uses interval arithmetic.

The [moment lemma](#lem-grothendieck-lower-bounds-dyadic-first-moment) gives
a second proof of the bound by $\omega$. Take $X=v\cdot x$ under $Q_u$.
Exactness through degree 138 gives all the required moments. Choosing $v$
in the direction of the first harmonic coefficient vector bounds its squared
norm. If the vector is zero the estimate is immediate.

### A bound for the residual field

Write $p_l=\|g_l\|_2^2$. We have $\sum_l p_l\le1$ and $0\le p_1\le3/4$. For an odd field $R_*$ of degree at most 21 and $0<a_0\le b_0$, use $xy\le a_0 y^2+x^2/(4a_0)$ on degree one and the same inequality with $b_0$ on all remaining blocks. The result is

$$
 |Q_u[fR_*]|\le
 \frac{\omega}{4a_0}+\frac{1-\omega}{4b_0}
 +a_0\|(R_*)_1\|_2^2+b_0\!\!\sum_{l\in\mathcal L}\|(R_*)_l\|_2^2 .
$$

This follows because $1/a_0\ge1/b_0$, so the largest weighted contribution of the $f_l^Q$ is attained under our bounds by assigning mass $\omega$ to degree one and $1-\omega$ elsewhere. If the residual has just degree one, omit both terms involving $b_0$.

### Applying the inequality

On each interval in $\xi$ use the Bernstein basis of degree $n=138$ in the rescaled variable, with elements $\binom ni t^i(1-t)^{n-i}$. All basis functions are nonnegative. They have equal integrals, each the interval length divided by $n+1$.

Above $h$, let $k,x,y'$ be the Bernstein coefficients at one index of $K,A,E$. For the corresponding term of $W_u$, the cap estimate gives $|k|G_*$. The residual has just degree one, of squared norm $p_1(x^2+(1-\xi^2)(y')^2)$.

Below $h$, use coefficients of $K$, $A+(\rho-s+\kappa\xi^2)K$ and $E+\kappa\xi K$. Compare with $(k+\delta)R_s F_g$ for any real $\delta$. The coefficient on $M$ is $|k+\delta|$ and the residual squares are

$$
 \begin{aligned}
 \|(R_*)_1\|^2&=p_1[(x-s\delta)^2+(1-\xi^2)(y')^2],\\
 \|(R_*)_l\|^2&=p_l[c_l(k-(k+\delta)k_0\mu_l(70))]^2,\qquad l>1 .
 \end{aligned}
$$

Each index on each interval may use its own $a_0,b_0,\delta$. The code proposes the parameters numerically and checks the resulting inequalities with rational arithmetic.

For $\xi=L+wt$, $t\in[0,1]$, use the normalized Bernstein weight of index $i$. The integrals of $t$ and $t^2$ give exactly the following replacement for $1-\xi^2$ in the residual squares,

$$
 q_i=1-L^2-2Lw\frac{i+1}{n+2}
       -w^2\frac{(i+1)(i+2)}{(n+2)(n+3)} .
$$

This is valid because the $p_l$ are independent of $u$. No assumption about how $f_l^Q$ varies with the axis is needed.

## Integrating and comparing scores

The sum of the residual terms has the form $C_Y+\sum_l\beta_l p_l$ with nonnegative $\beta_l$. Put $\beta_*=\max_{l>1}\beta_l$. Maximizing over the remaining mass after $p_1$ and using $p_1\le3/4$ gives the upper bound

$$
 e_*=C_Y+\beta_*+\tfrac34\max(0,\beta_1-\beta_*).
$$

Denote the corresponding integrated weights on $G_*,M$ by $a,b$. The script `shared_energy.py` checks

$$
 0\le a\le0.998182929538,\quad 0\le b\le0.001765159846,\quad
 e_*\le0.000041832641 .
$$

The small-moment estimate and (3) give $M\le\max(0.691273,aG_*+bM+e_*)$. Hence

$$
 M\le\max\left(0.691273,\frac{aG_*+e_*}{1-b}\right)<U_0. \tag{7}
$$

In particular $1.44434386422\,U_0<(1-10^{-12})^2$. Taking any even $m\ge10^{12}$ in (1) suffices for the stated strict bound.

### Constructing the local coefficients

For degree $n=138$, the Bernstein coefficient of the monomial $\xi^j$ on $[0,1]$ at index $i$ is $\binom ij/\binom nj$ with zero for $i<j$. This follows by the binomial theorem. To split at parameter $s'$ repeatedly replace adjacent values $u,v$ by $(1-s')u+s'v$. Reading the left endpoints of the successive lists gives the left coefficients. Reading the right endpoints backwards gives the right coefficients. This is the de Casteljau identity, obtained by substituting the two affine changes of variable in the Bernstein expansion.

The first split at $h$ uses directed arithmetic. The program rounds the coefficients in units of $1/Q$, $Q=10^{22}$, to within one unit. Each subsequent bisection averages two integers with downward rounding. There are at most 20 bisections along a path and at most 138 averaging steps in one split. The error in any coefficient is at most $1+20\cdot138=2761$ units. The final partition has 32 intervals above $h$ and 1,448 below.

### Error bounds for each coefficient

Below $h$ take $\delta=d/Q$ for a proposed integer $d$. Floating point helps select $d$. Every choice satisfying the checked size bound is valid. Write $z$ for the stored integer for $k$. The verifier checks $|z|,|d|\le10^4 Q$. It approximates $s$, $|c_j|(1-k_0\mu_j(70))$ and $|c_j|k_0\mu_j(70)$ to within one unit, with all rounded magnitudes at most $Q$.

The error in $x-s\delta$ in these units is at most $2761+10^4$ before the final division rounding. For the higher multipliers it is at most $2761(1+1/Q)+2\cdot10^4$. The code takes absolute values, divides down and adds 14,000 and 24,000 units respectively. It uses ceilings for $q_i(y')^2$ and for the constant and energy terms. The proposed Young parameters are positive integers divided by $Q$, with $a_0\le b_0$ whenever both occur. The sums and integral weights use exact integers and fractions.

## The coarse grid and a change of filter

We turn to the proof of (6). At one orientation write $b=b_R$. Call its axial degree-one coordinate $z$ and the remaining pair $v$. Define $s_l=\mu_l(70)$ and, on the $80^2$-point half rule, $V_{ik}=v_i\Psi_k(x_i)/s_{l(k)}$, where $l(k)$ is the degree of the coordinate. For a sample vector $\gamma$ let $b_0=V^\top\gamma$ and denote its degree-one coordinates by $z_0,v_0$.

In the following coarse-grid calculation $E$ denotes a matrix of high-degree contributions and $p_l$ denotes a filter multiplier. The filter polynomial, the diagonal weights and the short-arc estimate come from the earlier four-rotation proof.

Let $c'_0,\ldots,c'_{119}$ be the entries of `filter.txt` divided by $10^{16}$. Form the nonnegative filter

$$
 W(t)=\frac{(\sum_{j=0}^{119} c'_j P_j(t))^2}
 {\int_{-1}^1(\sum_{j=0}^{119} c'_j P_j(x))^2\,dx/2}.
$$

Use $\gamma_i=(W*g)(Rx_i)$, so $|\gamma_i|\le1$. Write $p_l=\int_{-1}^1W P_l\,dt/2$, $d_l=p_l/s_l$ for the low degrees and $\Delta=\operatorname{diag}(d_{l(k)})$. Let $w$ be the moment vector of $g(R\,\cdot)$ in the odd degrees $139,\ldots,237$. The exact identity is

$$
 b_0=\Delta b+Ew,\qquad
 E_{kj}=\frac{p_{l(j)}}{s_{l(k)}}\sum_i v_i\Psi_k(x_i)\Psi_j(x_i).
 \tag{8}
$$

Indeed the filtered sign has odd degrees at most 237. Products of degree at most 159 are integrated exactly. Orthogonality leaves just the diagonal and the indicated possible high-degree terms. Also $\|b\|_2^2+\|w\|_2^2\le1$.

The interval calculations in `lifting.py` give $d_1>1$ and $1<d_l<1.1$ throughout. They use 240-point Gauss quadrature, exact through degree 479, for products of degree at most $238+237$. Let $\theta=3726\cdot10^{-8}$ and increase only the degree-one factor, setting

$$
 d'_1=(1+\theta)d_1>1.000206071,\qquad
 d'_l=d_l\ (l>1),\qquad \Delta'=\operatorname{diag}(d'_{l(k)}).
$$

For each harmonic of degree $l$ form a new integer column of $A_c$ by rounding $d'_1/d'_l$ times the corresponding column of $A$, with error at most one unit per entry. The degree-one columns stay fixed. For any row signing $a$,

$$
 |a^\top(A_c\Delta'-d'_1 A)b|/D\le142\sqrt{253}\cdot1.1/D<10^{-10}.
$$

The scaling only changes the coarse search. The multipliers in (1) are unchanged.

### A short arc

Set $x_*=4999/5000$ and $\alpha=\arccos x_*$. Take two points $X,Y$ at distance $\alpha$ with their joint distribution invariant under rotations. Write

$$
 \mathcal D = 1-\mathbb E[g(X)g(Y)].
$$

On almost every oriented great circle the polynomial for $g$ restricts to a nonzero trigonometric polynomial of degree at most 21. Indeed, the zero set on the sphere has area zero, so a uniform point on a random circle almost surely lies outside it. Such a restriction has at most 42 zeros around the circle, by multiplication by $e^{21 i t}$ and the polynomial root bound. For a uniform starting point the probability of crossing any zero on the short arc is at most $42\alpha/(2\pi)$. Consequently

$$
 \mathcal D \le 42\alpha/\pi < 42\cdot0.020001/3.14.
$$

The angle comparison follows from $\cos a\le1-a^2/2+a^4/24$ at $a=0.020001$.

The addition theorem for the circle mean gives

$$
 \mathcal D=\sum_{l\ge1} (1-P_l(x_*))\|g_l\|_2^2.
$$

The identity extends from polynomials by $L^2$ continuity since both marginals are uniform. Every term is nonnegative. By the exact Legendre recurrence, $P_l(x_*)<-0.18$ for odd $139\le l\le237$. Thus

$$
 1.18\|w\|_2^2\le \mathcal D,\qquad 4.4\|w\|_2^2<1.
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

Write $A_*=A_c/D$ for the scaled matrix in this section and $A_{*,1}$ for its three degree-one columns. Combining (8) with the weighted energy bound gives

$$
 a^\top A_*(\Delta'b-b_0)
 = a^\top(\theta d_1 A_{*,1} b_1-A_*Ew)
 \le\|[c\theta d_1 A_{*,1}, e_*' A_*E]^\top a\|_2.
$$

We now bound the right side for every signing.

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

All brackets use directed integer operations at scale $10^{410}$ as described below. For large factorials the program divides the interval endpoints directly.

The three degree-one rows of $e_*'E$ have disjoint support. The axial row has norm below $11\cdot10^{-6}$ and the others below $18\cdot10^{-6}$, by summing squared upper endpoints including rounding. With $\|w/e_*'\|\le1$ this gives, with slack,

$$
 |z_0-d_1z|\le0.000013,\qquad \|v_0-d_1v\|_2\le0.000021.
$$

### A rational matrix inequality

With $Q=10^{20}$, round the entries of $[c\theta d_1 I_1,e_*'E]$, with $I_1$ the degree-one inclusion, within $1/Q$. Multiply by $A_*$ and round within $1/Q$ once more to get $Y/Q$. The checked row $\ell_1$ norms of $A_*$ are below 64. Thus each entry error is at most $65/Q$. Omitting zero columns gives a $142\times5490$ array.

Let $\omega$ be the vector in `weights.txt` divided by $10^{12}$. Its entries are positive and sum to one. An integer matrix $L$ is proposed from a Cholesky factor. The verifier checks that

$$
 (49.49\cdot10^{-6}Q)^2\operatorname{diag}(\omega)-YY^\top-LL^\top
$$

is symmetric with positive diagonal strictly dominating the absolute off-diagonal row sums. This implies positive definiteness independently of floating point. For signs $a$, $\sum\omega_i a_i^2=1$. The norm is at most $49.49\cdot10^{-6}+142\cdot65\cdot84/Q<0.00004950$, using $\sqrt{5490}<84$.

### From the cap to the cone

By changing the sign of $g$ throughout (6) if necessary take $z=r|\xi|$ and $\|v\|=r\sqrt{1-\xi^2}$. The rational checks include

$$
 0.584h>0.581013,\qquad
 0.584(0.084h-\sqrt{1-h^2})>0.000021+0.084\cdot0.000013.
$$

Since $d_1>1$ and $r>0.584$, this implies $z_0\ge0.581$ and $\|v_0\|_2\le0.084z_0$. Set $C=692406000000000$. The comparison

$$
 1.000206071\,u_*>C/D+0.00004950+10^{-10}
$$

shows that $a^\top Ab>Du_*$ implies $a^\top A_cb_0>C$ for the very same signing $a$.

### Why checking prefixes suffices

The file `order.txt` gives 142 lines in a cyclic order. Each line contains a distinct original row number $i$ starting at zero, a positive integer $c_i'$ and an integer row $W_i$ of length 253. The program `table.py` verifies the permutation and

$$
 \sum_i c_i'=C,\qquad \sum_i W_i=0,\qquad
 \max_{i,\pm}\|W_i\pm A_{c,i}\|_1\le D.
$$

Suppose $a^\top A_c b_0>C$ for a signing $a$ with $b_0$ in this cone. The numbers

$$
 (W_i+a_i A_{c,i})b_0-c_i'
$$

have strictly positive total. In some cyclic shift all nonempty prefix sums are strictly positive. To see this, form the running sums starting at zero. Begin just after the last minimum before the final term. Subsequent sums stay strictly above that minimum, and every wraparound sum gains the positive total.

For each of 142 possible starts we therefore branch over the two signs at each row. At a prefix of length $k$, write $I_k$ for its set of rows. A necessary condition for this start to witness a violation is

$$
 \sum_{i\in I_k}(W_i+a_i A_{c,i})b_0>\sum_{i\in I_k}c_i'. \tag{9}
$$

A failed necessary condition eliminates every extension of that prefix for this start. The next section gives exact integer tests of (9).

## Eliminating prefixes on 6,400 points

Use $S=2^{36}$ and $L_*=4096$. Construct a rational approximation $\widehat V$ with denominator $D$ and coordinate errors at most $4/D$. A common permutation of the columns of the search tables is harmless. Round the following rows coordinatewise to nearest integers, resolving ties upwards.

$$
 R_i^\pm=\operatorname{round}\big((S/D)(W_i\pm A_{c,i})\widehat V^\top\big),
 \qquad
 P_j=\operatorname{round}\big((S/L_*)\widehat V_{:,j}^\top\big),\quad j=0,1,132.
$$

Each rounded row differs in $\ell_1$ from the expression with exact $V$ before rounding by at most

$$
 E=6400/2+4=3204.
$$

Indeed the rounding costs at most half a unit per entry. Using $\|(W_i\pm A_{c,i})/D\|_1\le1$, the input error costs at most $4S\cdot6400/D<4$. The $P_j$ have a smaller input error.

### Integer tests

Let $F=\sum_{i\in I_k}R_i^{a_i}$ and

$$
 c_*=\left\lfloor (S/D)\sum_{i\in I_k} c_i'\right\rfloor-kE.
$$

By (8) and (9), $F\gamma>c_*$, so $\|F\|_1>c_*$ is necessary. A further test uses integers $h',u',w',q'$ satisfying

$$
 h'\ge q'\ge0,\qquad 10^6(h'-q')^2\ge7056((u')^2+(w')^2).
$$

On the cone, $h'z_0+u'(v_0)_1+w'(v_0)_2\ge0.581q'$ by Cauchy–Schwarz. Add this inequality scaled by $S/L_*$ and deduct the rounding errors. It follows that

$$
 \begin{aligned}
 \|F+h'P_0+u'P_1+w'P_{132}\|_1
 &>c_*+\lfloor 0.581 q'S/L_*\rfloor\\
 &\quad -(h'+|u'|+|w'|)E .
 \end{aligned} \tag{10}
$$

Failure of either strict test prunes the prefix. Floating point only proposes multipliers and decides which tests to try. Each pruning decision uses integers and requires a valid multiplier. Skipping a test retains the branch.

The exhaustive search descends on both signs at each surviving internal node with no depth or time cutoff. At depth 142 it records the signing in the original row order. Every possible violation must appear in this list for at least one start.

## A common fine grid

Use the half rule of order $m=416$ with 208 positive heights and 832 equally spaced longitudes. For its points $y_i$ and weights $v_i$ put

$$
 \eta_i=(T_{406}*g)(Ry_i),\qquad Y_{ik}=v_i\Psi_k(y_i)/\mu_{l(k)}(406).
$$

All needed multipliers are positive. We have $|\eta_i|\le1$ and $b_R=Y^\top\eta$ exactly. The filtered sign is odd of degree at most 809. Its product with $\Psi_k$ is even of degree at most $809+21=830$. This is within the rule's exactness range, so orthogonality recovers each coefficient after division by the multiplier.

Replace $Y$ by $\widehat Y$ with errors at most $4/D$ per entry. Round $A\widehat Y^\top$ entrywise to the nearest integer to form $G$. For every signing the signed field error in $\ell_1$ is bounded by

$$
 (4\cdot4\cdot16+71)416^2<57000000
$$

by (4) and $\sqrt{253}<16$. The term 71 allows half a unit on each of 142 rows. The integer threshold per orientation is

$$
 U=D u_* -57000000=692349943000000 .
$$

### Selecting a chain of rotations

A rotation by $2\pi/J$ permutes the samples by $832/J$ positions on each ring. Translating the columns of $G$ accordingly gives the field for that rotation against the same sample vector $\eta$. Suppose (6) fails. Bisect the equally spaced set of phases by taking alternating points. One half has mean above $u_*$. Repeat on that half down to a single member. Take this member as the first orientation. Its true maximizing row signing belongs to the cyclic union by (9)–(10). At every other orientation, choose row signs maximizing the integer score against $\eta$. They perform at least as well on the integer table as the true maximizing signs.

For the resulting nested sums $H_k$ of $k$ signed fields the uniform error bound gives

$$
 H_k^\top\eta>kU,\qquad \|H_k\|_1>kU,\qquad k=1,2,4,\dots,J . \tag{11}
$$

At each step a common shift of the fields and samples preserves these tests. The first pair can be exchanged by a half turn. The program stores it at phases $(0,8)$ measured in sixteenths of a turn. In the next step it shifts the existing block by $8/k$ units and appends the new block at the original phases. Thus the four phases are $(4,12,0,8)$ and the eight are $(6,14,2,10,4,12,0,8)$. For 16, shift these eight by one and append their unshifted copies. No other permutation of the blocks is needed.

## Extending a retained signing

The program `end8.cpp` scores every distinct signing of the cyclic union. Starting from the all-positive field it updates the sum by twice the changed rows with the appropriate sign, maintaining the exact field in tiles. It records precisely the signings with norm greater than $U$.

For each doubling step, `groups.cpp` takes every retained $k$-block field and checks its norm again. It adds $142k$ signs, using the following necessary tests for an extension satisfying (11).

### Forcing a companion sign

For an existing field $h$ with $h^\top\eta>kU$, let $\delta=\|h\|_1-kU$. Put $\sigma_j=1$ when $h_j\ge0$ and $-1$ otherwise. For a companion row $y$ put $s=\operatorname{sign}(\sigma^\top y)$ with positive ties. For any positive integers $p,q$,

$$
 \|ph-qs y\|_1=p\|h\|_1-q|\sigma^\top y|
    +2q\sum_j(s\sigma_j y_j-p|h_j|/q)_+.
$$

If the right side is at most $pkU$, then $s y^\top\eta>0$. Indeed $(ph-qs y)^\top\eta\le pkU <p h^\top\eta$. This forces $s$ for every maximizing choice of the new signs.

The dot product is evaluated exactly from row prefix sums at changes of $\sigma$. In the positive part, round $|y_j|$ up to a multiple of 65536, preserving its sign, and round $p|h_j|/q$ down to such a multiple. Negative signed terms remain inactive. A column with $p|h_j|\ge q\max_i|G_{ij}|$ has zero correction for all rows in the new block, where the maximum includes the required rotations.

All rows first use $(p,q)=(2,1),(4,1)$. When more than six are undecided the verifier tries $(1,1)$, and for more than ten it also tries $(1,2)$. With more than 16 still undecided it adds $(1,4),(1,8),(1,3),(2,3),(3,2)$ and, for $k\ge2$, $(1,16)$. The number of tests affects the size of the retained lists. Any sign not forced by a test is left available to the following search.

### A bound for both children of a branch

Write a column as $b+x$ with $|x|\le v$, the sum of the magnitudes of its free entries. For $|b|\ge v$ its absolute value is affine in the remaining signs. For $|b|<v$, convexity bounds it by $v+(b/v)x$. Truncating $8192b/v$ toward zero costs at most $\lceil v/8192\rceil$ after division. The sum of the constants and the upward-rounded absolute values of the linear coefficients bounds the entire subtree.

If a linear coefficient before division is $L$, prescribing sign $z$ loses $2\max(0,-zL)/8192$ compared to optimizing that sign. The program subtracts twice the floor of $\max(0,-zL)/8192$ from the parent bound before deciding whether to enter the child. Both signs are accounted for. The bound is exact when no signs remain. The only possible output records are signings with exact norm greater than $2kU$.

## Integer arithmetic and table construction

### Generating the tables

Intervals in `basis.py` have integer endpoints in units of $10^{-410}$ and round outwards, including integer square roots. Newton steps propose roots. The proof checks opposite polynomial signs at the two endpoints, disjoint ordered brackets and the required root count. Parity supplies the other Gauss nodes. At a zero $x$ of $P_n$ the ordinary Gauss weight is $2(1-x^2)/(nP_{n-1}(x))^2$.

The interior cosines $\cos(k\pi/m)$ for $0<k<m$ are the descending roots of $U_{m-1}$. The central root is zero. Positive square roots give the sines on this interval, and antipodes complete the rule. Higher frequencies use complex multiplication. The code evaluates differentiated Legendre polynomials from their binomial coefficients.

For both grids each weighted latitude factor and each trigonometric factor is approximated within $10^{-18}$. Both magnitudes are at most $1+2\cdot10^{-18}$ by direct checks. After rounding their product to the nearest $1/D$, the error is less than $1/D$. On each grid we also approximate each multiplier ratio within $1/D$. The ratios lie in $(0,2)$ and the rounded weighted coordinates before rescaling have magnitude below one. Rounding the product once more gives the stated $4/D$ error.

To compute $\mu_l(m-10)$, `table.py` applies the full order-$m$ Gauss rule to the unnormalized filter times $P_l$ and divides by the computed mass. The degree is at most $2m-1$. The quotient at each node has a verified nonzero denominator. The permutation in `columns.bin` is checked to be a bijection. The first 1,280 columns serve to propose prices.

### Integer ranges

For $G$, `verify.py` splits entries of $A,Y$ into quotient and remainder in base $10^7$. It forms the three powers of the base separately in the dot products, propagating carries by floor division. Each part of a factor has magnitude at most $10^7$ and $3\cdot253\cdot10^{14}<2^{63}$. Since $D=10(10^7)^2$, adding five to the high part and dividing down by ten implements the required rounding even for negative entries.

The coarse rows and multipliers use arbitrary-precision integers before conversion. Costs are positive and total $C$. The prefix threshold multiplies by $S$ in signed 128-bit arithmetic before division by $D$. All subsequent scalar operations in the pruning comparisons fit signed 64 bits, with $q'\le1300$ and $h'+|u'|+|w'|\le3072$. Each of the three integer price rows has $\ell_1$ norm below $2^{25}$, which also bounds the signed sums used to suggest prices.

### Cyclic search

For each coarse column $j$, let

$$
 b_j^*=\sum_i\max(|R_{i,j}^+|,|R_{i,j}^-|)
 +3072\max_{k\in\{0,1,132\}}|P_{k,j}|.
$$

The optimized program `cover.cpp` checks that every $b_j^*$ is below $2^{31}-1$. This covers all intermediate signed fields, including products and partial sums when adding prices. It accumulates absolute values separately in 128 lanes. The verifier checks that the sum of $b_j^*$ over each residue class modulo 128 is below $2^{32}$. Thus the 32-bit modular additions compute the exact unsigned sums. They are widened as unsigned values before the final reduction.

The portable implementation `plain.cpp` uses ordinary integer loops and 64-bit norm sums. Both implementations try the zero price first and optionally use prices from signed moment sums. The exact cone test is required in either case.

### Ranges for the fine-grid solver

The entries of $G$ have magnitude at most $B_*=1.5\cdot10^9$. The rounded magnitudes in units of 65536 are at most 22889, and $173056\cdot22889<2^{32}$. Thus unsigned 32-bit correction counts suffice. Each scaled linear coefficient has magnitude at most $8192\cdot173056\cdot B_*$, less than half of $2^{63}$. The terms from stable and unstable columns use disjoint sets of columns. A sum of at most 2272 rows has total absolute mass at most $2272\cdot173056\cdot B_*$. This leaves room for the additions, rounding allowances and factor four on field norms in signed 64 bits. The factor 16 in a price multiplies only a single row contribution. All column offsets and index counts fit their displayed types.

### Entry oracle for the finite matrix

The optional `witness.py` brackets individual roots by counting sign variations of the consecutive Legendre or Chebyshev polynomials at rational endpoints. Interlacing gives the number of roots above the endpoint. To evaluate the filter moments, use the identity

$$
 (t-r_n)^2 T_n(t)=(1-r_n^2)P_n(t)^2.
$$

Indeed the Gauss rule of order $n$ integrates the squared quotient exactly, with only the node $r_n$ contributing. Its integral for $dt/2$ is $1/(1-r_n^2)$. Starting with moments $1,r_n$, the displayed identity generates the next moments. Integrals of $t^j P_n(t)^2$ follow by repeated multiplication of $P_n$ by $t$ in the Legendre basis. This gives a second method for the filter multipliers used in (1).

## Search results

| Check | Result |
|:---|---:|
| Cyclic starts | 142 |
| Internal nodes | 13,503,880,119 |
| Leaves before deduplication | 139,798,241 |
| Distinct signings | 2,711,727 |
| Largest single norm | 692,966,835,487,738 |
| Single norms above $U$ | 241,610 |
| 2 rotations, extensions above $2U$ after sign tests | 1,147,651 |
| Largest retained norm at 2 rotations | 1,385,426,145,772,390 |
| Pairs up to exchange | 643,303 |
| 4 rotations, extensions above $4U$ after sign tests | 507,520 |
| Largest retained norm at 4 rotations | 2,769,972,121,927,774 |
| 8 rotations, extensions above $8U$ after sign tests | 24 |
| Largest retained norm at 8 rotations | 5,538,861,195,772,622 |
| 16 rotations, extensions above $16U$ after sign tests | 0 |

A retained choice is a candidate for (11). Its norm alone need not give a feasible common sample vector.

The separate `final_check.py` program recomputes all 24 eight-rotation fields directly and considers the new rows in increasing phase order. It evaluates the positive parts in the price tests exactly and then uses a single affine bound on all completions of each field. Here it rounds each unstable slope down in units of $1/8192$ and adds the sum of the radii divided by 8192, rounded up. Its largest integer upper bound is $11{,}075{,}114{,}291{,}147{,}913$, below $16U=11{,}077{,}599{,}088{,}000{,}000$.

The empty last list contradicts (11). This proves (6) and completes the proof via (7) and the finite construction (1).

### What is checked

For the order-142 auxiliary problem every cyclic start was searched from the root to exhaustion. The reference dictionary stores all distinct signings with a bit for each start that retained them. Each ordered list is recovered by the corresponding cyclic order of the signs, with the positive branch first. The per-start hashes, node counts, depths and list sizes let a reader check the original records and compare an independent run.

The proof uses the exhaustive integer computations, interval calculations and analytic estimates above. The accompanying Lean results prove general inequalities and the lower-bound implications under the stated estimates. They do not execute the C++ or Python verifiers. Full reproduction instructions are in `REPLAY.md`.

(kg3-dyadic-replay)=
## Reproduction

Download the [verification archive](certificate-k3-dyadic/verification.zip)
and extract it into an empty directory. From that directory run

```sh
sha256sum --quiet -c SHA256SUMS
bash replay.sh 4 full
```

This regenerates the tables, replays all 142 starts, reconstructs the
lists, checks every doubling and verifies the analytic estimates. Use a
little-endian Linux system, Python 3.11 or newer with NumPy, GNU g++ with
OpenMP and Bash. The full search takes several hours. Allow 16 GB of RAM
and several GB of temporary space. The second cycle implementation can be
selected with `bash replay.sh 4 plain`.

The command `bash replay.sh 4 reuse` takes the cyclic lists as given and
reruns the rotation search. For the shorter integrity and analytic checks,
`bash replay.sh 4 quick` uses both sets of recorded search results. The
optional `witness.py` calculates individual matrix entries and vectors.
The optional `search/discover.sh` refits the kernel starting from the public
checkpoint in the [paired-rotation archive](certificate-k3-paired/verification.zip).

## Statements checked in Lean

The first five lemmas isolate steps of the proof. The final three
statements concern the scalar endpoint and its finite-matrix implications.
The assumptions about the two score bounds and the numerical estimates
are supplied by the preceding computer-assisted argument.

```{prf:lemma} A first harmonic estimate
:label: lem-grothendieck-lower-bounds-dyadic-first-moment

Let $X$ and $f$ be real random variables with $|X|,|f|\le 1$ almost surely.
If $\mathbb E X^{2k}=1/(2k+1)$ for $0\le k<70$, then
$3(\mathbb E[fX])^2<0.75025$.
```

```{prf:proof} of [](#lem-grothendieck-lower-bounds-dyadic-first-moment)
:nonumber:

Write $D=10^{300}$. The integer polynomials $R,Q$ in `DyadicMoment.lean`
satisfy $Q(t)\ge 0$ for $t\ge 0$ by coefficientwise positivity.
Write $Dt+R(t)^2Q(t)=\sum_{k=0}^{69}(a_k+b_kt)t^{2k}$.
For $0\le t\le1$, replacing $b_kt$ by $|b_k|$ gives an upper bound
for $Dt$. Apply this to $t=|X|$ and take expectations. Lean verifies
the polynomial identity and the integer comparison

$$
\sum_{k=0}^{69}\left\lceil\frac{a_k+|b_k|}{2k+1}\right\rceil
\le 0.500083D .
$$

Thus $|\mathbb E[fX]|\le\mathbb E|X|\le 0.500083$.
Squaring and multiplying by three proves the claim.
```

```{prf:lemma} A chain of high means
:label: lem-grothendieck-lower-bounds-dyadic-path

Let $F(d,j)$ be real numbers for $d,j\in\mathbb N$, with
$2F(d+1,j)\le F(d,2j)+F(d,2j+1)$ for $d<n$. If $F(n,i)>u$, there exists a path $p$ with $p(n)=i$, $F(d,p(d))>u$ for $d\le n$, and $p(d)\in\{2p(d+1),2p(d+1)+1\}$ for $d<n$.
```

```{prf:proof} of [](#lem-grothendieck-lower-bounds-dyadic-path)
:nonumber:

At least one child of a node with value above $u$ also has value above $u$. Apply induction to that child and extend the path by the parent. For the rotations, a node of level $d$ is an equally spaced block of $2^d$ orientations and its children are the alternating subblocks.
```

```{prf:lemma} Column bound under partial assignment
:label: lem-grothendieck-lower-bounds-dyadic-secant

If $|b|\le v$ and $|x|\le v$ then $v|b+x|\le v^2+bx$.
```

```{prf:proof} of [](#lem-grothendieck-lower-bounds-dyadic-secant)
:nonumber:

The two differences $v^2+bx\mp v(b+x)$ are $(v\mp b)(v\mp x)$, both nonnegative.
```

```{prf:lemma} Shared energy after integration
:label: lem-grothendieck-lower-bounds-dyadic-energy

For a finite family $p_i\ge0$, suppose $\beta_i\le y$, $y\ge0$, $0\le z\le3/4$ and $z+\sum_i p_i\le1$. Then

$$
 xz+\sum_i\beta_i p_i\le y+\tfrac34\max(0,x-y).
$$

```

```{prf:proof} of [](#lem-grothendieck-lower-bounds-dyadic-energy)
:nonumber:

The sum is at most $y(1-z)$. Add $xz$ and bound $z(x-y)$ using $0\le z\le3/4$.
```

```{prf:lemma} Passing to the coarse search
:label: lem-grothendieck-lower-bounds-dyadic-coarse

Suppose $x>0.692350$, $r\ge1.000206071$, $rx-z\le10^{-10}$ and $z-y\le0.00004950$. Then $y>0.692406$.
```

```{prf:proof} of [](#lem-grothendieck-lower-bounds-dyadic-coarse)
:nonumber:

Use $y\ge rx-10^{-10}-0.00004950$ and the two positive lower bounds. In the proof $r=d'_1$ and $y$ is the normalized coarse score for the same signing.
```

```{prf:lemma} Scalar consequence of the latitude estimates
:label: lem-grothendieck-lower-bounds-dyadic-endpoint

Suppose

$$
\begin{gathered}
a\le0.998182929538,\quad b\le0.001765159846,\quad e\le0.000041832641,\\
M\le\max(0.691273,\ a\cdot0.692350000006+bM+e).
\end{gathered}
$$

Then $M<0.692355902752$.
```

```{prf:proof} of [](#lem-grothendieck-lower-bounds-dyadic-endpoint)
:nonumber:

If $M$ reached the claimed upper endpoint it would be positive and would satisfy $(1-b)M\le a\cdot0.692350000006+e$. The rational bounds contradict this inequality.
```

```{prf:theorem} Transfer at order 900
:label: thm-grothendieck-lower-bounds-dyadic-grid

Assume a finite matrix has classical score at most $M\le0.692355902752$ and unit vectors in $\mathbb R^3$ on each side attain at least $r^2$ with $r\ge0.999996434097824$. Then $K_G(3)>1.44433356346$.
```

```{prf:proof} of [](#thm-grothendieck-lower-bounds-dyadic-grid)
:nonumber:

The square of the lower endpoint exceeds $1.44433356346\cdot0.692355902752$. Use the given vectors and the positive upper bound for the classical score.
```

```{prf:theorem} Transfer from the dyadic rotation estimates
:label: thm-grothendieck-lower-bounds-dyadic

Assume the hypotheses of the [scalar lemma](#lem-grothendieck-lower-bounds-dyadic-endpoint). Suppose a finite matrix has classical score at most $M$ and unit vectors in $\mathbb R^3$ on each side attain at least $r^2$ with $r\ge1-10^{-12}$. Then $K_G(3)>1.44434386422$.
```

```{prf:proof} of [](#thm-grothendieck-lower-bounds-dyadic)
:nonumber:

The scalar lemma gives $M<0.692355902752$. Now $(1-10^{-12})^2>1.44434386422\cdot0.692355902752$. Apply the definition using this positive classical upper bound. In the quadrature construction one may take $m=10^{12}$.
```

---
title: Exact tensor rank of two cross products with a common vector
---

```{include} ../_generated/provenance/batched-cross-product-rank.md
```

How many multiplications does it take to compute $u\times x^{(0)}$ and
$u\times x^{(1)}$ together? Write $X=[x^{(0)}\;x^{(1)}]$ and $J(u)x=u\times x$.
We want both columns of $J(u)X$.

We count products of a linear form in $u$ with a linear form in $X$.
Additions and multiplication by fixed scalars are free. For example,
$(u_1-u_2)(x^{(0)}_1+x^{(0)}_2+x^{(1)}_0)$ costs one multiplication and
contributes to both outputs in [](#prop-batched-cross-product-rank-upper-nine).

For one column, pairing the output with $z$ gives
$z\cdot(u\times x)=\det(u,x,z)$. @ilten2016product proved that this tensor has
rank five over $\mathbb C$. Theorem 1.3 of @krishna2021tensor gives rank five
over every field, including characteristic two.

For three columns with a common vector $u$, @khoruzhii2026faster give an
algorithm over $\mathbb Q$ that uses fourteen products, one fewer than
computing the three cross products separately.

Can sharing $u$ also save one product with just two columns? Nine
products suffice over $\mathbb C$, while all ten are necessary over
$\mathbb Q$ and $\mathbb R$. The key is a primitive cube root of unity.
We use one to evaluate three polynomials. Conversely, from any nine-product
algorithm in characteristic different from two we recover such a root
by taking a determinant.

## Main result

```{prf:definition} Two-column cross-product tensor
:label: def-batched-cross-product-rank-tensor

Over a field $K$, pair the output $J(u)X$ with $Z=[z^{(0)}\;z^{(1)}]$ using
the coordinate pairing $\langle Y,Z\rangle=\operatorname{tr}(Y^\top Z)$.
The resulting trilinear form

$$
\begin{equation*}
T(u,X,Z)=\sum_{j=0}^1\det(u,x^{(j)},z^{(j)})
\end{equation*}
$$

defines a $3\times6\times6$ tensor. Its coordinates are

$$
T_{a,(b,j),(c,k)}=\varepsilon_{abc}\delta_{jk},
$$

where $a,b,c\in\{0,1,2\}$, $j,k\in\{0,1\}$, $\varepsilon_{abc}$ is the
Levi-Civita symbol with $\varepsilon_{012}=1$, and $\delta_{jk}$ is the
Kronecker delta.
```

Each rank-one term $a_i\otimes B_i\otimes C_i$ contributes

$$
\begin{equation*}
(a_i^\top u)\,\operatorname{tr}(B_i^\top X)\,C_i
\end{equation*}
$$

to $J(u)X$. This costs one multiplication. Conversely, each product in a
bilinear algorithm gives such a term, with $C_i$ recording how the product
enters the two output columns. Thus the tensor rank $\mathrm{R}_K(T)$ is the
**bilinear complexity** of $(u,X)\mapsto J(u)X$, the minimum number of these
products. We write $\operatorname{rank}(F)$ for matrix rank.

All pairings in the proof are bilinear, even over $\mathbb C$.

```{prf:theorem} Exact rank classification
:label: thm-batched-cross-product-rank

Let $K$ have characteristic different from two. The tensor $T$ of
[](#def-batched-cross-product-rank-tensor) has rank **nine** if $3s^2+1=0$ has a
solution in $K$ and **ten** otherwise.
```

In characteristic different from two and three, **nine products suffice exactly
when $K$ contains a primitive cube root of unity**. Indeed, setting
$\omega=(-1+3s)/2$ gives $\omega^2+\omega+1=\tfrac34(3s^2+1)$. The inverse
substitution is $s=(2\omega+1)/3$. In characteristic three the equation
reduces to $1=0$.

**Why nine is special.** The Koszul flattening of $T$ has rank eighteen,
and each product contributes at most two. With nine products equality
must hold throughout. This forces the block identities in
[](#lem-batched-cross-product-rank-saturation), which rule out characteristic
three and determine the trace Gram matrix of nine projections.

```{figure} ./proof-roadmap.svg
:name: fig-batched-cross-product-rank-roadmap
:alt: Nine terms of rank two account for the full rank of the flattening. The block identity rules out characteristic three and relates the determinants of pairs of terms. Together these force a root of the quadratic.

Why nine products force a root. The diagonal blocks rule out characteristic
three in [](#lem-batched-cross-product-rank-char-three). Comparing distinct terms
in [](#lem-batched-cross-product-rank-minors) gives the trace products needed
for [](#lem-batched-cross-product-rank-gram).
```

```{prf:proof} of [](#thm-batched-cross-product-rank)
:nonumber:

By [](#lem-batched-cross-product-rank-lower) and
[](#prop-batched-cross-product-rank-upper-ten), $\mathrm{R}_K(T)\in\{9,10\}$.
If $3s^2+1=0$ has a solution in $K$, then
[](#prop-batched-cross-product-rank-upper-nine) gives $\mathrm{R}_K(T)\le9$,
so the lower bound is attained.

Conversely, suppose $\mathrm{R}_K(T)=9$. By
[](#lem-batched-cross-product-rank-char-three), $\operatorname{char}(K)\ne3$.
Write a nine-term decomposition (absorbing any scalar weights into $C_i$) as

$$
\begin{equation*}
T = \sum_{i=0}^8 a_i \otimes B_i \otimes C_i,
\end{equation*}
$$

where $a_i\in K^3$ and $B_i,C_i\in K^{3\times2}$. For each $j$, let
$N_j=B_j^{(0)}\times B_j^{(1)}$ be the cross product of the columns of $B_j$.
Set

$$
\begin{equation*}
m_{ij}=a_i^\top N_j
      =\det[\,a_i\; B_j^{(0)}\; B_j^{(1)}\,].
\end{equation*}
$$

By [](#lem-batched-cross-product-rank-minors), $m_{ii}\ne0$ for every $i$ and
$4m_{ij}m_{ji}=m_{ii}m_{jj}$ for $i\ne j$. The first condition says that
$a_i$ and the two columns of $B_i$ form a basis. Thus $K^3=Ka_i\oplus\operatorname{im}B_i$.
The rank-one projection onto $Ka_i$ along $\operatorname{im}B_i$ is

$$
\begin{equation*}
Q_i = \frac{a_i N_i^\top}{m_{ii}}.
\end{equation*}
$$

There are nine projections and $\dim K^{3\times3}=9$. If the $Q_i$ form a
basis, the Gram determinant of the trace pairing must agree up to a square
with its value in the basis of matrix units. The second identity for the
$m_{ij}$ gives every entry of the Gram matrix.

$$
\begin{equation*}
\begin{aligned}
\operatorname{tr}(Q_i Q_j)
&=\frac{m_{ij}m_{ji}}{m_{ii}m_{jj}}\\[4pt]
&=
\begin{cases}
1 & \text{if } i = j, \\[3pt]
\tfrac{1}{4} & \text{if } i \ne j.
\end{cases}
\end{aligned}
\end{equation*}
$$

In [](#lem-batched-cross-product-rank-gram) we show that this matrix is
nonsingular, so the $Q_i$ do form a basis. Comparing the two determinants
then gives a solution of $3s^2+1=0$ in $K$.
```

```{prf:corollary} Rational, real and complex ranks
:label: cor-batched-cross-product-rank-fields

The tensor has rank ten over $\mathbb Q$ and $\mathbb R$ and rank nine over $\mathbb C$.
```

```{prf:proof} of [](#cor-batched-cross-product-rank-fields)
:nonumber:

Over $\mathbb Q$ and $\mathbb R$, $3s^2+1\ge1$. Over
$\mathbb C$, take $s=\mathrm{i}/\sqrt{3}$ and apply
[](#thm-batched-cross-product-rank).
```

```{prf:corollary} Finite fields of odd characteristic
:label: cor-batched-cross-product-rank-finite

Over a finite field $\mathbb F_q$ of odd characteristic, $T$ has rank nine
if $q\equiv1\pmod3$ and ten otherwise.
```

```{prf:proof} of [](#cor-batched-cross-product-rank-finite)
:nonumber:

In characteristic three the rank is ten and $3\mid q$. Otherwise the
cube-root criterion above applies. The cyclic group $\mathbb F_q^\times$
has an element of order three exactly when $3\mid(q-1)$.
```

For example, over $\mathbb F_5$ the equation requires $s^2=3$, but the only
squares are $0,1,4$. Over $\mathbb F_7$, $s=3$ works. Even with the
characteristic fixed, extending $\mathbb F_5$ to $\mathbb F_{25}$ drops
the rank from ten to nine.

## Rank bounds

We use the **Koszul flattening** with $p=1$ in the first tensor factor
[@landsberg2015new; @derksen2018non]. In dimension three, the identification
$a\wedge v\mapsto a\times v$ turns exterior multiplication by $a$ into $J(a)$.
Writing $b,c\in K^6$ for the row-major vectorizations of $B,C$, define
the flattening $\mathcal F$ by linear extension of

$$
\begin{equation*}
\mathcal F(a\otimes B\otimes C)=J(a)\otimes(cb^\top).
\end{equation*}
$$

To see how this $18\times18$ matrix acts, identify
$K^3\otimes K^{3\times2}$ with $K^{3\times3}\oplus K^{3\times3}$ via
$v\otimes M\mapsto (vM^{(0)\top},\,vM^{(1)\top})$, where
$M^{(0)},M^{(1)}\in K^3$ are the columns of $M$. Then
$\mathcal F(a\otimes B\otimes C)$ sends $(Y_0,Y_1)$ to

$$
\begin{equation*}
\bigl(J(a)v\,C^{(0)\top},\; J(a)v\,C^{(1)\top}\bigr),
\end{equation*}
$$

where $v = Y_0 B^{(0)} + Y_1 B^{(1)}$.

```{prf:lemma} Koszul lower bound
:label: lem-batched-cross-product-rank-lower

For every field $K$ of characteristic different from two, $\mathrm{R}_K(T)\ge9$.
```

```{prf:proof} of [](#lem-batched-cross-product-rank-lower)
:nonumber:

For any pure tensor $a\otimes B\otimes C$, the skew-symmetric matrix $J(a)$ has
rank at most two (since $J(a)a=0$) and $cb^\top$ has rank at most one, so
$J(a)\otimes(cb^\top)$ has rank at most two. A sum of $r$ pure tensors
therefore flattens to a matrix of rank at most $2r$.

On $T$, the Levi-Civita identity

$$
\begin{equation*}
\sum_{a=0}^2 \varepsilon_{iaj}\varepsilon_{abc}
= \delta_{ic}\delta_{jb} - \delta_{ib}\delta_{jc}
\end{equation*}
$$

shows that $F=\mathcal F(T)$ is the direct sum of two copies of
$L(X) = \operatorname{tr}(X)I_3 - X^\top$ on $K^{3\times3}$. Since
$\operatorname{tr}(L(X)) = 2\operatorname{tr}(X)$ and $\operatorname{char}(K)\ne2$,
each copy has inverse

$$
\begin{equation*}
L^{-1}(Y) = \frac{1}{2}\operatorname{tr}(Y)I_3 - Y^\top.
\end{equation*}
$$

Thus $F$ is invertible of rank eighteen, so $2r\ge18$ and hence
$\mathrm{R}_K(T)\ge9$.
```

```{prf:proposition} Ten-term upper bound
:label: prop-batched-cross-product-rank-upper-ten

For every field $K$ of characteristic different from two, $\mathrm{R}_K(T)\le10$.
```

```{prf:proof} of [](#prop-batched-cross-product-rank-upper-ten)
:nonumber:

Derksen's five-term identity [@derksen2016nuclear] expresses $2\det(u,x,z)$
as a sum of five products with integer coefficients.

$$
\begin{equation*}
\begin{aligned}
&2\det(u,x,z) \\
&\; = (u_1+u_2)(x_0-x_1)(z_0+z_1) \\
&\quad + (u_2-u_1)(x_0+x_1)(z_1-z_0) \\
&\quad + (u_0+u_1)(x_1-x_2)(z_1+z_2) \\
&\quad + (u_0-u_1)(x_1+x_2)(z_2-z_1) \\
&\quad + 2u_1(x_2-x_0)(z_0+z_2).
\end{aligned}
\end{equation*}
$$

Since $\operatorname{char}(K)\ne2$, dividing by $2$ and applying this formula to
each of the two columns yields a ten-term decomposition of $T$.
```

```{prf:proposition} Explicit rank-nine decomposition
:label: prop-batched-cross-product-rank-upper-nine

Let $K$ be a field of characteristic different from two. If $s\in K$ satisfies
$3s^2+1=0$, then $\mathrm{R}_K(T)\le9$.
```

```{prf:proof} of [](#prop-batched-cross-product-rank-upper-nine)
:nonumber:

Write $x=x^{(0)}$ and $y=x^{(1)}$. The coefficient of $t$ in
$(u_1-tu_2)(x_1+t x_2)$ is $(u\times x)_0$. We can insert $t^2y_0$ in
the second factor without changing this coefficient. We will use the
constant and quadratic coefficients of three such products to recover
$u\times y$.

For each cyclic permutation $(i,j,k)$ of $(0,1,2)$, form

$$
\begin{aligned}
P_i(t)&=(u_j-tu_k)\\
      &\quad\cdot(x_j+t x_k+t^2y_i).
\end{aligned}
$$ (eq-batched-cross-product-rank-products)

Reduce $P_i$ modulo $t^3-1$ and write the remainder as
$\alpha_i+\beta_i t+\gamma_i t^2$. Replacing $t^3$ by $1$ gives

$$
\begin{equation*}
\begin{aligned}
\alpha_i &= u_jx_j-u_ky_i,\\
\beta_i  &= u_jx_k-u_kx_j,\\
\gamma_i &= u_jy_i-u_kx_k.
\end{aligned}
\end{equation*}
$$

The three middle coefficients give $u\times x$. To recover $u\times y$,
pair the outer coefficients of different remainders. For example,

$$
\begin{equation*}
\begin{aligned}
-\gamma_1-\alpha_2
 &= -(u_2y_1-u_0x_0)\\
 &\quad -(u_0x_0-u_1y_2)\\
 &= u_1y_2-u_2y_1.
\end{aligned}
\end{equation*}
$$

In general the two copies of $u_ix_i$ cancel, leaving
$-\gamma_j-\alpha_k=(u\times y)_i$.

Now $3s^2+1=0$ excludes characteristic three, so
$\omega=(-1+3s)/2$ is a primitive cube root of unity. Each $P_i$ agrees
with its remainder at $1,\omega,\omega^2$. These three values determine
the remainder by interpolation. Each evaluation costs one product, and
interpolation and recombination are linear. The three polynomials thus
cost nine products in all.
```

```{figure} ./coefficient-cancellation.svg
:name: fig-batched-cross-product-rank-cancellation
:alt: The middle coefficients beta zero, one and two give the first cross product. Pair gamma zero with alpha one, gamma one with alpha two, and gamma two with alpha zero. Negating these sums gives components two, zero and one of the second cross product.

Each column shows the coefficients of one remainder. The middle
coefficients give $u\times x$ directly. Each arc joins two coefficients
whose sum gives a component of $-u\times y$.
```

The Lean lemma `cyclic_recovery` proves both output identities after
multiplication by $3$. The rank proof in Lean and the calculator use
the coefficient table below. The accompanying change of coordinates
matches its rows to the nine evaluations $P_i(\omega^r)$.

::::{dropdown} Coefficient table and change of coordinates

Read $b_m$ as a $3\times2$ matrix $B_m$ in row-major order. Its columns
also determine the output matrix $C_m=[\,B_m^{(1)}\;\; -B_m^{(0)}\,]$.
The term has weight $w_m/96$. The Lean lemma
`certificate9` checks all $108$ coordinates of the identity

$$
\begin{equation*}
\sum_{m=0}^8 w_m a_m\otimes B_m\otimes C_m=96\,T.
\end{equation*}
$$

| $m$ | $(i,r)$ | $w_m$ | $a_m\in K^3$ | $b_m\in K^6$ |
| --- | --- | --- | --- | --- |
| $0$ | $(2,0)$ | $2$ | $(2,\,0,\,0)$ | $(0,\,0,\,4,\,0,\,0,\,4)$ |
| $1$ | $(2,2)$ | $-1$ | $(2,\,0,\,2)$ | $(0,\,6,\,4,\,0,\,0,\,-2)$ |
| $2$ | $(2,1)$ | $-1$ | $(2,\,0,\,-2)$ | $(0,\,-6,\,4,\,0,\,0,\,-2)$ |
| $3$ | $(0,0)$ | $-1$ | $(2,\,2,\,2s)$ | $(4,\,-6s,\,0,\,6s,\,-4s,\,2)$ |
| $4$ | $(0,1)$ | $-1$ | $(2,\,3s-1,\,2s)$ | $(-6s-2,\,-6s,\,0,\,-3s-3,\,2s-2,\,2)$ |
| $5$ | $(0,2)$ | $-1$ | $(2,\,-3s-1,\,2s)$ | $(6s-2,\,-6s,\,0,\,3-3s,\,2s+2,\,2)$ |
| $6$ | $(1,0)$ | $-1$ | $(2,\,-2,\,-2s)$ | $(-4,\,6s,\,0,\,6s,\,-4s,\,2)$ |
| $7$ | $(1,2)$ | $-1$ | $(2,\,1-3s,\,-2s)$ | $(6s+2,\,6s,\,0,\,-3s-3,\,2s-2,\,2)$ |
| $8$ | $(1,1)$ | $-1$ | $(2,\,3s+1,\,-2s)$ | $(2-6s,\,6s,\,0,\,3-3s,\,2s+2,\,2)$ |

The pair $(i,r)$ identifies the evaluation $P_i(t)$ in
[](#eq-batched-cross-product-rank-products) with $t=\omega^r$. For the
cyclic permutation $(i,j,k)$, define

$$
\begin{equation*}
\begin{aligned}
f &= e_j-t e_k,\\
D &= [\,e_j+t e_k\;\; t^2e_i\,],\\
E &= [\,t^2e_i\;\; -e_j-t e_k\,].
\end{aligned}
\end{equation*}
$$

Indeed, $P_i(t)=(f^\top u)\langle D,X\rangle$ contributes
$P_i(t)E/3$ to the output, since the weights for recovering
$\alpha_i,\beta_i,\gamma_i$ are $1/3,t^2/3,t/3$, respectively.

Use the matrices

$$
\begin{equation*}
\begin{aligned}
S&=\begin{pmatrix}1&0&3s\\-1&0&3s\\0&2&0\end{pmatrix},\\
M&=\begin{pmatrix}0&1\\-2s&0\end{pmatrix}.
\end{aligned}
\end{equation*}
$$

Applying $S$ to the three vector factors of each determinant multiplies
$T$ by $\det S=-12s$. Mixing the two columns by $M$ in the second
factor and $M^{-\top}$ in the third preserves their pairing.

Put $\rho=t^{-i}$. Substitution in each row gives

$$
\begin{equation*}
\begin{aligned}
w_m S a_m &= 4\rho f,\\
S B_m M &= 8\rho D,\\
S C_m M^{-\top} &= (\det S)\rho E.
\end{aligned}
\end{equation*}
$$

Since $\rho^3=1$, dividing the transformed term by $96\det S$ gives
$f\otimes D\otimes E/3$.
::::

Over $\mathbb C$ the calculator uses exact arithmetic with
$s=\mathrm{i}/\sqrt3$ and shows how the $s$-terms cancel. Switch from
$\mathbb F_7$ to $\mathbb F_5$ to see how the field changes the optimal count.

```{anywidget} ./widgets/explorer.mjs
:css: ./widgets/explorer.css
{"field": "C"}
```

## Block identities

In characteristic different from two, nine products can suffice only if
the ranks of the nine flattened terms add up to eighteen. The next lemma
explains what this equality forces when the sum is invertible.

```{prf:lemma} Equality in rank subadditivity
:label: lem-batched-cross-product-rank-saturation

Let $K$ be a field, let $F\in K^{n\times n}$ be invertible, and suppose
$F=\sum_{i=0}^{r-1} U_iV_i$ with $U_i\in K^{n\times d_i}$,
$V_i\in K^{d_i\times n}$, and $\sum_{i=0}^{r-1}d_i=n$. Then

$$
\begin{equation*}
V_i F^{-1} U_j =
\begin{cases}
I_{d_i} & \text{if } i = j, \\[3pt]
0 & \text{if } i \ne j.
\end{cases}
\end{equation*}
$$
```

```{prf:proof} of [](#lem-batched-cross-product-rank-saturation)
:nonumber:

Place the blocks $U_0,\dots,U_{r-1}$ side by side to form $U\in K^{n\times n}$ and
stack $V_0,\dots,V_{r-1}$ vertically to form $V\in K^{n\times n}$. Then $F=UV$, so
$(UV)F^{-1}=I_n$. Because $U$ and $VF^{-1}$ are square matrices over a field,
$U(VF^{-1})=I_n$ implies $(VF^{-1})U=I_n$. Reading off the $(i,j)$ block of size
$d_i\times d_j$ gives the stated identities.
```

Return to a field $K$ of characteristic different from two. Suppose
$T=\sum_{i=0}^8 t_i$ with $t_i=a_i\otimes B_i\otimes C_i$, and put
$F=\mathcal F(T)$ and $F_i=\mathcal F(t_i)$. By the proof of
[](#lem-batched-cross-product-rank-lower),

$$
\begin{equation*}
18=\operatorname{rank}(F)
\le\sum_{i=0}^8\operatorname{rank}(F_i)\le 9\cdot2.
\end{equation*}
$$

Thus every $F_i$ has rank two. Choose rank factorizations $F_i=U_iV_i$ with
$U_i\in K^{18\times2}$ and $V_i\in K^{2\times18}$. For any such choice,
[](#lem-batched-cross-product-rank-saturation) with $n=18$, $r=9$, and $d_i=2$
gives

$$
V_iF^{-1}U_j = \delta_{ij}I_2.
$$ (eq-batched-cross-product-rank-block)

```{prf:lemma} Characteristic-three obstruction
:label: lem-batched-cross-product-rank-char-three

If $K$ is a field of characteristic three, then $T$ has no nine-term decomposition over $K$.
```

```{prf:proof} of [](#lem-batched-cross-product-rank-char-three)
:nonumber:

Suppose $T=\sum_{i=0}^8 t_i$ with $t_i=a_i\otimes B_i\otimes C_i$. Taking the
trace of the diagonal block $i=j$ of [](#eq-batched-cross-product-rank-block) gives

$$
\begin{equation*}
\operatorname{tr}(F_i F^{-1}) = \operatorname{tr}(V_i F^{-1} U_i) = 2.
\end{equation*}
$$

On the other hand, on $K^{3\times3}\oplus K^{3\times3}$ the trace splits over
the two diagonal blocks as
$\operatorname{tr}(F_i F^{-1}) = \operatorname{tr}(\Phi_0) + \operatorname{tr}(\Phi_1)$,
where for $k=0,1$ the diagonal blocks are

$$
\begin{equation*}
\Phi_k(Y) = J(a_i) L^{-1}(Y) B_i^{(k)} C_i^{(k)\top}.
\end{equation*}
$$

For general $a,b,c\in K^3$, consider the operator
$\Phi(Y) = J(a)L^{-1}(Y)bc^\top$. Evaluating $\Phi$ on the matrix units
$Y = e_r e_s^\top$ via
$L^{-1}(e_r e_s^\top) = \tfrac{1}{2}\delta_{rs}I_3 - e_s e_r^\top$ and
skew-symmetry $J(a)^\top = -J(a)$ gives

$$
\begin{equation*}
\begin{aligned}
\operatorname{tr}(\Phi) &= \frac{1}{2}\, c^\top J(a)b - b^\top J(a)c \\
&= \frac{3}{2}\, c\cdot(a\times b).
\end{aligned}
\end{equation*}
$$

Write $\langle S,T\rangle=\sum_{a,\beta,\gamma}S_{a,\beta,\gamma}T_{a,\beta,\gamma}$
for the coordinate pairing of tensors. Summing over the two columns gives

$$
\begin{equation*}
\begin{aligned}
2 &= \operatorname{tr}(F_i F^{-1}) \\
  &= \frac{3}{2} \sum_{k=0}^1 C_i^{(k)} \cdot \bigl(a_i \times B_i^{(k)}\bigr) \\
  &= \frac{3}{2}\,\langle T, t_i \rangle.
\end{aligned}
\end{equation*}
$$

In characteristic three the right-hand side vanishes, contradicting $2\ne0$.
```

In characteristic different from two and three, the same argument shows
that the contraction $\langle T,t_i\rangle$ is constant across all nine terms.
Each contributes $4/3$ to $\langle T,T\rangle=12$.

## Pairs of terms

To compare $m_{ij}$ and $m_{ji}$ for $i\ne j$, we choose a nonzero covector
$n^\top$ annihilating both $a_i$ and $a_j$. This reduces the two $3\times3$
determinants to $2\times2$ determinants. The block identities force their
second rows to lie on the same line. Interchanging $i$ and $j$ inverts
the factor of proportionality, so we can eliminate it by multiplication.

:::::{figure}
:name: fig-batched-cross-product-rank-charts

::::{grid} 1 1 2 2
:::{grid-item}
![Nine pairs of columns in U and of rows in V give F. In the reverse product with the inverse of F, the diagonal blocks are two-dimensional identities and the other blocks are zero.](./saturation-charts.svg)
:::
:::{grid-item}
![A common normal to the two first factors gives two rows in the one-dimensional kernel of the same nonzero linear form.](./common-annihilator.svg)
:::
::::

In (a), each square in the lower grid represents a $2\times2$ block of
$VF^{-1}U$ in [](#eq-batched-cross-product-rank-block). In (b), the rows
$u_i=n^\top B_i$ and $u_j=n^\top B_j$ both lie in the kernel of
$w\mapsto w\cdot v_i$, where $v_i=n^\top C_i$.
:::::

```{prf:lemma} A determinant identity for pairs of rank-one terms
:label: lem-batched-cross-product-rank-minors

Let $K$ be a field of characteristic different from two, and suppose
$T = \sum_{i=0}^8 {a_i\otimes B_i\otimes C_i}$ is a nine-term decomposition
with $a_i\in K^3$ and $B_i,C_i\in K^{3\times2}$. Set
$m_{ij}=\det[\,a_i\; B_j^{(0)}\; B_j^{(1)}\,]$. Then $m_{ii}\ne0$ for every $i$,
and for each pair $i\ne j$ we have

$$
\begin{equation*}
4\,m_{ij}m_{ji}=m_{ii}m_{jj}.
\end{equation*}
$$
```

```{prf:proof} of [](#lem-batched-cross-product-rank-minors)
:nonumber:

**Step 1. Choose a common annihilator.** Fix $i\ne j$. Since $a_i,a_j$ span
at most a plane in $K^3$, some nonzero covector $n^\top$ annihilates both.
Choose $t$ with $t^\top n=1$ by scaling a standard basis vector at a nonzero
coordinate of $n$. This works even when $n^\top n=0$. Set
$p_k=t\times a_k$ for $k\in\{i,j\}$. The vector triple product identity gives

$$
\begin{equation*}
p_k \times n
= (t^\top n) a_k - (a_k^\top n) t
= a_k.
\end{equation*}
$$

Write $u_k=n^\top B_k$ and $v_k=n^\top C_k$ for the two-component rows
obtained from each term. For $k,\ell\in\{i,j\}$, the Binet–Cauchy identity
expresses $m_{k\ell}$ as a determinant of two rows.

$$
\begin{equation*}
\begin{aligned}
m_{k\ell} &= (p_k \times n) \cdot \bigl(B_\ell^{(0)} \times B_\ell^{(1)}\bigr) \\
&= \det\bigl(p_k^\top B_\ell,\; u_\ell\bigr).
\end{aligned}
\end{equation*}
$$

Since $J(a_k) = J(p_k\times n) = n p_k^\top - p_k n^\top$, we factor
$F_k = U_k V_k$ for $k\in\{i,j\}$ with

$$
\begin{equation*}
\begin{aligned}
U_k &= \begin{pmatrix} n & -p_k \end{pmatrix} \otimes c_k, \\[3pt]
V_k &= \begin{pmatrix} p_k^\top \\[3pt] n^\top \end{pmatrix} \otimes b_k^\top,
\end{aligned}
\end{equation*}
$$

where $b_k,c_k$ are the vectorizations of $B_k,C_k$. Choose any rank
factorization for each remaining term.

**Step 2. Read off the diagonal blocks.** To compute the entries in
[](#eq-batched-cross-product-rank-block), take $\xi,\eta\in K^3$ and let $b,c$
be the vectorizations of $B,C\in K^{3\times2}$. For each column $m$ we have
$L^{-1}(\eta C^{(m)\top})=\tfrac12(\eta\cdot C^{(m)})I_3-C^{(m)}\eta^\top$.
Summing over $m=0,1$ gives the contraction identity

$$
\begin{aligned}
&(\xi^\top \otimes b^\top)F^{-1}(\eta \otimes c)\\
&\quad = \tfrac12(\xi^\top B)\cdot(\eta^\top C)\\
&\qquad - (\xi^\top C)\cdot(\eta^\top B).
\end{aligned}
$$ (eq-batched-cross-product-rank-contraction)

Fix $k\in\{i,j\}$ and put $x=(p_k^\top B_k)\cdot v_k$ and
$y=(p_k^\top C_k)\cdot u_k$. By [](#eq-batched-cross-product-rank-contraction),
the two diagonal entries of the $(k,k)$ block in
[](#eq-batched-cross-product-rank-block) give

$$
\begin{equation*}
x-2y=2,\qquad y-2x=-2.
\end{equation*}
$$

Adding gives $y=-x$, and substitution gives $3x=2\ne0$.
Thus both $x$ and $y$ are nonzero, so $u_k,v_k\ne0$.
The lower-left entry gives $u_k\cdot v_k=0$. Hence

$$
\begin{equation*}
\ker(w\mapsto w\cdot v_k)=Ku_k,
\end{equation*}
$$

since the kernel of a nonzero linear form on $K^2$ is a line.
The first row $p_k^\top B_k$ lies outside this line since its dot product
with $v_k$ is $x\ne0$. Hence $m_{kk}=\det(p_k^\top B_k,u_k)\ne0$.

**Step 3. Show that the rows are proportional.** Now apply
[](#eq-batched-cross-product-rank-contraction) to the bottom row of the
$(j,i)$ block, which is zero. The left entry gives
$u_j\cdot v_i=0$. Since $u_j\ne0$ lies on the line $Ku_i$, we have
$u_j=ru_i$ for some $r\in K^\times$. The right entry gives

$$
\begin{equation*}
\begin{aligned}
2(p_i^\top B_j)\cdot v_i
  &= (p_i^\top C_i)\cdot u_j\\
  &= r(p_i^\top C_i)\cdot u_i\\
  &= -r(p_i^\top B_i)\cdot v_i,
\end{aligned}
\end{equation*}
$$

where the last equality uses $y=-x$ from Step 2 with $k=i$. Thus
$p_i^\top(2B_j+rB_i)$ also lies in $Ku_i=Ku_j$.

**Step 4. Compare the determinants.** The determinant of two rows on
the same line vanishes. Using $u_j=ru_i$, we obtain

$$
\begin{equation*}
\begin{aligned}
0 &= \det\bigl(p_i^\top(2B_j+rB_i),u_j\bigr)\\
  &= 2m_{ij}+r\det(p_i^\top B_i,ru_i)\\
  &= 2m_{ij}+r^2 m_{ii}.
\end{aligned}
\end{equation*}
$$

Interchanging $i$ and $j$ replaces $r$ by $r^{-1}$. Multiplying
$2m_{ij}=-r^2m_{ii}$ and $2m_{ji}=-r^{-2}m_{jj}$ now gives
$4m_{ij}m_{ji}=m_{ii}m_{jj}$.
```

## Gram determinant

The projections in the proof of [](#thm-batched-cross-product-rank) have
prescribed pairwise traces. We use these traces to compute the determinant
of the symmetric bilinear form $(X,Y)\mapsto\operatorname{tr}(XY)$ in two
bases of $K^{3\times3}$. A change of basis multiplies a Gram determinant
by a nonzero square, so both computations must give the same square class.

```{prf:lemma} Arithmetic obstruction for prescribed trace Gram matrices
:label: lem-batched-cross-product-rank-gram

Let $K$ be a field of characteristic different from two and three. Suppose nine
matrices $Q_0,\dots,Q_8\in K^{3\times3}$ satisfy

$$
\begin{equation*}
\operatorname{tr}(Q_i Q_j) =
\begin{cases}
1 & \text{if } i = j, \\[3pt]
\tfrac{1}{4} & \text{if } i \ne j.
\end{cases}
\end{equation*}
$$

Then $3s^2+1=0$ has a solution in $K$.
```

```{prf:proof} of [](#lem-batched-cross-product-rank-gram)
:nonumber:

Form the $9\times9$ matrix $G$ with entries $G_{ij} = \operatorname{tr}(Q_i Q_j)$.
We compute $\det G$ in two ways.

First, write

$$
\begin{equation*}
G = \frac{3}{4}\, I_9 + \frac{1}{4}\, \mathbf{1}\mathbf{1}^\top.
\end{equation*}
$$

This matrix multiplies the all-ones vector $\mathbf{1}$ by $3$ and every vector
with coordinate sum zero by $3/4$. The zero-sum hyperplane has dimension eight,
and $\mathbf{1}$ lies outside it because its coordinates sum to $9\ne0$ in $K$.
Thus $\det G = 3(3/4)^8\ne0$. In particular, the nine $Q_i$ are linearly
independent and hence form a basis of $K^{3\times3}$.

Second, let the $i$-th row of $W\in K^{9\times9}$ list the nine entries of
$Q_i$ in row-major order. Since
$\operatorname{tr}(Q_i Q_j) = \sum_{r,c} (Q_i)_{rc} (Q_j)_{cr}$, the trace
pairing in these coordinates has matrix $P$, the permutation matrix for
transposition. It swaps three off-diagonal pairs of coordinates, so
$\det P = (-1)^3 = -1$. Since $G = W P W^\top$, we also have
${\det G = -\det(W)^2}$. Equating the two values gives

$$
\begin{equation*}
3\left(\frac{3}{4}\right)^{\!8} = \det G = -\det(W)^2.
\end{equation*}
$$

Dividing by $(3/4)^8$ gives $d^2=-3$ for $d=\det(W)/(3/4)^4$.
Hence $s=d/3$ satisfies $3s^2+1=0$.
```

```{figure} ./determinant.svg
:name: fig-batched-cross-product-rank-determinant
:alt: The Gram matrix G has ones on the diagonal and quarters elsewhere. The permutation matrix P fixes three entries and swaps three pairs. The two determinants give 3(3/4)^8 = −det(W)^2, forcing −3 to be a square.

Two ways to compute $\det G$. Each dot on the right marks a $1$ in $P$.
The dashed lines pair the entries exchanged by transposition. These three
swaps give the minus sign in $\det G=-\det(W)^2$ via $G=WPW^\top$.
```

**Recovering the cube root.** Under the hypotheses of
[](#thm-batched-cross-product-rank), order the terms of any nine-term
decomposition and form $W$ as in [](#lem-batched-cross-product-rank-gram).
Then

$$
\begin{equation*}
\omega=\frac{-1+d}{2},
\qquad d=\frac{\det W}{(3/4)^4}
\end{equation*}
$$

is a primitive cube root of unity. Interchanging two terms reverses the sign
of $\det W$ and exchanges $\omega$ and $\omega^2$. The discriminant of
$t^3-1$ is $-27=9(-3)$, so the interpolation polynomial and the
determinant obstruction give the same square class.

**Over the reals.** The Gram matrix $G$ is positive definite, so a basis
with this Gram matrix would give $\operatorname{tr}(X^2)>0$ for every
nonzero real $3\times3$ matrix $X$. The cross-product matrix itself
contradicts this. For $X=J(e_0)$, we have
$X^2=\operatorname{diag}(0,-1,-1)$ and $\operatorname{tr}(X^2)=-2$.

### Hesse configuration

The proof uses only the trace products of the $Q_i$. The following
geometric interpretation of the complex algorithm is outside the Lean
formalization.

Take $s=\mathrm{i}/\sqrt3$ and $\omega=(-1+3s)/2$. The first factors in
[](#eq-batched-cross-product-rank-products) give the nine points of the
Hesse configuration directly. For each cyclic permutation $(i,j,k)$ and
$t\in\{1,\omega,\omega^2\}$, the corresponding unit vector is

$$
\begin{equation*}
\psi_{i,t}=\frac{e_j-t e_k}{\sqrt2}.
\end{equation*}
$$

These are the vectors in Equation (14) of @stacey2016sic up to phase and
order. Their twelve linearly dependent triples form the Hesse configuration,
with three points on each line and four lines through each point.

Why do the projections in the proof become orthogonal projections here?
The two columns of the second factor, $e_j+t e_k$ and $t^2e_i$, are
orthogonal to $\psi_{i,t}$ for the Hermitian inner product $v^*w$, since
$\overline t t=1$. Thus the projection along their span is
$\Pi_{i,t}=\psi_{i,t}\psi_{i,t}^*$. In the coordinates of the coefficient
table the same inner product has matrix $S^*S=2\operatorname{diag}(1,2,3)$,
where $S$ is the change of basis given with the table.

Index the nine vectors by $m=0,\ldots,8$. For $m\ne n$ we have

$$
\begin{equation*}
|\psi_m^*\psi_n|^2=\operatorname{tr}(\Pi_m\Pi_n)=\tfrac14.
\end{equation*}
$$

The trace pairing of $\sum_m\Pi_m$ with each $\Pi_n$ is $1+8/4=3$,
the same as for $3I_3$. Since the projections form a basis and the
trace pairing is nondegenerate, $\sum_m\Pi_m=3I_3$. Thus the operators
$\Pi_m/3$ form a symmetric informationally complete positive operator-valued
measure (SIC-POVM).

## Many columns

For $m$ columns the trilinear form of $(u,X)\mapsto J(u)X$ is

$$
\begin{equation*}
T_{K,m}(u,X,Z)=\sum_{j=0}^{m-1}\det(u,x^{(j)},z^{(j)}).
\end{equation*}
$$

In particular, $T_{K,2}=T$.

```{prf:corollary} Arbitrary number of columns
:label: cor-batched-cross-product-rank-many

Let $K$ be a field of characteristic different from two and let
$m\in\mathbb N$. Then

$$
\begin{equation*}
\mathrm{R}_K(T_{K,m}) \ge \left\lceil \frac{9m}{2} \right\rceil.
\end{equation*}
$$

If $3s^2+1=0$ has a solution in $K$, equality holds for every $m$.
```

```{prf:proof} of [](#cor-batched-cross-product-rank-many)
:nonumber:

The flattening is the direct sum of $m$ copies of the invertible operator
$L$ from [](#lem-batched-cross-product-rank-lower). Its rank is $9m$, while each
pure tensor still contributes at most two.

Given a root, apply [](#prop-batched-cross-product-rank-upper-nine) to each pair
of columns and Derksen's formula to the last column if $m$ is odd. This uses
$9\lfloor m/2\rfloor+5(m\bmod2)=\lceil9m/2\rceil$ products.
```

For $m=3$ the lower bound is fourteen. It matches the rational algorithm of
@khoruzhii2026faster. Grouping columns in triples and using five products per
remaining column gives the rational upper bound
$14\lfloor m/3\rfloor+5(m\bmod3)$.

| Columns $m$ | $\mathrm{R}_{\mathbb Q}(T_{\mathbb Q,m})$ | $\mathrm{R}_{\mathbb C}(T_{\mathbb C,m})$ | Source |
| --- | --- | --- | --- |
| $1$ | $5$ | $5$ | @ilten2016product, @krishna2021tensor |
| $2$ | $\mathbf{10}$ | $\mathbf{9}$ | [](#thm-batched-cross-product-rank) |
| $3$ | $\mathbf{14}$ | $\mathbf{14}$ | [](#cor-batched-cross-product-rank-many), @khoruzhii2026faster |
| $4$ | $18\text{–}19$ | $\mathbf{18}$ | [](#cor-batched-cross-product-rank-many), @khoruzhii2026faster |
| $m$ | $\ge\lceil 9m/2\rceil$ | $\mathbf{\lceil 9m/2\rceil}$ | [](#cor-batched-cross-product-rank-many) |

### Characteristic three

The following deduction combines the trace argument with a published
algorithm. The Lean results used here are the general lower bound and the
two-column trace obstruction. The extension to even $m$ is an informal argument.

Suppose $K$ has characteristic three and $m$ is positive and even. If
$9m/2$ products sufficed, [](#lem-batched-cross-product-rank-saturation) would give
$\operatorname{tr}(F_iF^{-1})=2$ for each term. The trace calculation in
[](#lem-batched-cross-product-rank-char-three) applies to each of the $m$ diagonal
blocks separately. Each contributes
$\tfrac32 C_i^{(k)}\cdot(a_i\times B_i^{(k)})=0$ in $K$, a contradiction.
Hence the rank is at least $9m/2+1$.

Table 3 of @khoruzhii2026faster (row $kg$, $n=3$) gives a fourteen-product
algorithm over $\mathbb F_3$, which also works over $K$. For four columns,
one triple and one single column cost $14+5=19$ products. For six columns,
two triples cost $28$. Both counts attain the strengthened lower bound.

## Remaining questions

- **Characteristic two.** The kernel of $L(X)=\operatorname{tr}(X)I_3+X^\top$
  consists of the scalar matrices. For two columns the flattening has rank
  sixteen, giving a lower bound of eight. The five-term formula of
  @krishna2021tensor gives an upper bound of ten. Which value is optimal?
- **Real border rank.** The flattening bound holds under limits because
  matrices of bounded rank form a closed set. This gives complex border rank
  $\lceil9m/2\rceil$ by [](#cor-batched-cross-product-rank-many). Over $\mathbb R$,
  can tensors of rank nine converge to $T$? The individual terms may grow
  unboundedly even when their sum converges, so passing to the limit in the
  exact decomposition argument requires further control.
- **More columns over $\mathbb Q$ and $\mathbb R$.** The bounds above leave
  two possibilities for four columns ($18$ or $19$) and for five ($23$ or
  $24$). For odd $m$, attaining $\lceil9m/2\rceil$ leaves one extra dimension
  in the factorization, so [](#lem-batched-cross-product-rank-saturation) no longer
  applies directly.
- **Uniqueness over $\mathbb C$.** Does every nine-term decomposition admit a
  common positive-definite Hermitian metric making its $Q_i$ self-adjoint?
  If so, must the resulting SIC be equivalent to the Hesse SIC?

## Formalization

The Lean proof imports the weighted tensor-rank definitions from
[Kirill Khoruzhii's Lemmata entry](../tensor-rank/index.md). Its
[attribution notice](../tensor-rank/NOTICE.txt) credits Jeroen Zuiddam's
earlier tensor formalizations. The formalization uses the row-major index
$mb+j$ for entry $(b,j)$ of a matrix with $m$ columns.

```{literalinclude} ../../lean/Lemmata/BatchedCrossProduct/Certificate.lean
:language: lean
:start-after: -- DOCS_BEGIN_CERT9
:end-before: -- DOCS_END_CERT9
```

```{literalinclude} ../../lean/Lemmata/BatchedCrossProduct/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/batched-cross-product-rank.md
```

---
title: Bounds for finite-order Grothendieck constants
---

```{include} ../_generated/provenance/grothendieck-lower-bounds.md
```

For the real Grothendieck constant of order three we obtain

$$
1.44434386422 < K_G(3) < 1.445215237167 .
$$ (eq-grothendieck-lower-bounds-bound)

The [lower bound](dyadic-rotations.md) uses a degree-21 spherical kernel.
We optimized its coefficients together with 142 auxiliary rows. A new
cyclic search identifies the possible signings at one orientation.
We then double the number of orientations at each step, using the same
samples for all 16 rotations. The [upper bound](profile-latitudes.md) uses the sign
profiles of @marseille2026real with a different probability distribution.
Their Theorem 1.1 gives $K_G(3)\le1.4452157418528$. Choosing the latitude
conditionally on the profile reduces that endpoint by $0.0000005046858$.

Both proofs are computer assisted. The [lower-bound archive](certificate-k3-dyadic/verification.zip)
contains the search, integer data and verification code. The
[upper-bound archive](certificate-k3-latitudes/verification.zip)
contains the original data, the new distribution and two evaluations.
The [formal scope](#kg3-formal-scope) details the Lean results.

The earlier [logarithmic threshold argument](logarithmic-threshold.md)
already gives $K_G(3)>1/\ln 2$. The $1202\times321$ integer witness
gives $K_G(3)>1.44063580573550098488089437$ by a different argument.
A separate matrix gives $K_G(5),K_G(6)>1.49936483533988$.

## The constants

For a nonzero real matrix $M\in\mathbb R^{n\times m}$, write

$$
\begin{aligned}
C(M)&=\max_{a\in\{\pm1\}^n,\,b\in\{\pm1\}^m}a^{\mathsf T}Mb
    =\max_{a\in\{\pm1\}^n}\|M^{\mathsf T}a\|_1,\\
Q_d(M)&=\max_{u_i,v_j\in\mathbb S^{d-1}}
       \sum_{i,j}M_{ij}\langle u_i,v_j\rangle.
\end{aligned}
$$ (eq-grothendieck-lower-bounds-definitions)

The real Grothendieck constant of order $d$ is
$K_G(d)=\sup_{n,m,M\ne0}Q_d(M)/C(M)$. The dimension restriction concerns the
real vectors. The unrestricted real and complex Grothendieck constants are
different quantities.

Lean expresses $K_G(d)>x$ by a finite witness. A matrix with a classical upper bound
$B>0$ has unit vectors in $\mathbb R^d$ whose value exceeds $xB$.

## The lower bound from dyadic rotations

The [classical score](dyadic-rotations.md) of the new kernel is below
$0.692355902752$. This gives $K_G(3)>1.44434386422$ by the
[transfer theorem](dyadic-rotations.md#thm-grothendieck-lower-bounds-dyadic).
Already the [order-900 rule](dyadic-rotations.md#thm-grothendieck-lower-bounds-dyadic-grid)
gives an $810\,000\times810\,000$ matrix with ratio above $1.44433356346$.

Of the 2,711,727 distinct signings from the 142 cyclic starts,
241,610 exceed the individual cutoff on the fine grid. If the mean
over 16 rotations exceeded the cutoff then a
[chain of nested subsets](dyadic-rotations.md#lem-grothendieck-lower-bounds-dyadic-path)
would have high means at every step. The final extension list is empty.
We integrate over the axes using the [same harmonic energies](dyadic-rotations.md#lem-grothendieck-lower-bounds-dyadic-energy)
on all latitude intervals.

Run `bash replay.sh 4 full` in the extracted [archive](certificate-k3-dyadic/verification.zip)
for a [complete replay](dyadic-rotations.md#kg3-dyadic-replay).

## The earlier lower bound from four rotations

The [four-rotation kernel](four-rotations.md) has classical score below
$0.692631675353$ and vector score one on the sphere. The corresponding
finite quadrature matrices give $K_G(3)>1.443768796$ by the
[transfer theorem](four-rotations.md#thm-grothendieck-lower-bounds-four).
Already the [order-900 example](four-rotations.md#thm-grothendieck-lower-bounds-four-grid)
has $810\,000$ rows and columns and ratio above $1.4437584993$.

We keep the 142 rows of the earlier cyclic search and change the
harmonic multipliers. Of 406,117 signings reaching the new fine grid,
13,253 exceed the individual cutoff. The [price test](four-rotations.md#lem-grothendieck-lower-bounds-four-price)
reduces the half-turn calculation to 3,877,525 choices. Of those, 239
exceed the pair cutoff. Completing each such pair with its quarter-turn
requires 959,104 choices in total. Every resulting sum satisfies the
four-rotation cutoff.

For a [full replay](four-rotations.md#kg3-four-replay), run
`bash replay.sh 4 full` in the extracted [archive](certificate-k3-four/verification.zip).
The default `bash replay.sh 4` checks the new calculation using
the archived cyclic lists.

## The earlier lower bound from paired rotations

For the [degree-21 kernel](paired-rotations.md), write $M$ for the
supremum of its classical scores. Its degree-one multiplier is one.
Positive quadrature gives a finite matrix with classical score at most
$M$ and vector score $r_m^2$, where $r_m$ is the largest root of the
Legendre polynomial of even degree $m\ge12$.

To bound $M$, we split pairs of sign functions according to the length
of their first moments. Regular polygons handle the smaller moments.
For large moments the two orientations share a single vector of harmonic
moments up to a known transformation. Of the 406,117 signings that reach
the fine grid, 531 exceed the individual threshold. Each forces all but
at most seven signs at the opposite orientation. The
[companion signing lemma](paired-rotations.md#lem-grothendieck-lower-bounds-paired-score)
reduces the remaining test to 3,890 pairs. Integrating over the axes gives
the two bounds on $M$ in the following lemma.

```{prf:lemma} Eliminating the exceptional axes
:label: lem-grothendieck-lower-bounds-paired-endpoint

Let $G_*=0.692720000004$ and suppose

$$
\begin{gathered}
  a\le0.998001210969,\quad b\le0.001974497465,\quad e\le0.000025427801,\\
  M\le\max\{0.692600,\ aG_*+bM+e\}.
\end{gathered}
$$ (eq-grothendieck-lower-bounds-paired-inputs)

Then $M<U=0.692728618$.
```

```{prf:proof} of [](#lem-grothendieck-lower-bounds-paired-endpoint)
:nonumber:

If $M\ge U$, the first term cannot attain the maximum. Replacing
$a,b,e$ by their displayed upper bounds $a_+,b_+,e_+$ would give
$(1-b_+)U\le a_+G_*+e_+$. Direct rational comparison gives the
strict reverse inequality.
```

```{prf:theorem} From the paired estimates to a finite witness
:label: thm-grothendieck-lower-bounds-paired

Assume [](#eq-grothendieck-lower-bounds-paired-inputs).
Suppose a finite matrix $H$ has $C(H)\le M$ and two families of unit
vectors in $\mathbb R^3$ with score at least $r^2$ for some
$r\ge1-10^{-12}$. Then $K_G(3)>1.44356675$.
```

```{prf:proof} of [](#thm-grothendieck-lower-bounds-paired)
:nonumber:

By [](#lem-grothendieck-lower-bounds-paired-endpoint) we may use $U$
as a positive upper bound for $C(H)$. The vector score exceeds
$1.44356675\,U$ since $(1-10^{-12})^2>1.44356675\,U$.
```

The [spherical argument and integer search](paired-rotations.md)
supply the hypotheses with $e=e_*$. Since $r_m\ge1-1/m$, one can take
$m=10^{12}$ in the formula for $H$ without listing its entries.
Already $m=900$ gives an $810\,000\times810\,000$ matrix with
[ratio above $1.44355635$](paired-rotations.md#thm-grothendieck-lower-bounds-paired-grid).
The auxiliary $142\times168\,100$ matrix only serves to bound the
classical score.

The [complete replay](paired-rotations.md#kg3-paired-replay) runs
`bash replay.sh 4` in the extracted lower-bound archive. The optional
`quick` mode uses the original search records and skips coverage.
The [upper-bound replay](profile-latitudes.md#kg3-latitude-replay)
runs `bash replay.sh full` in the separate `KG3-Marseille` directory.

## The earlier logarithmic threshold argument

Bhattiprolu and Heinävaara conjectured that $K_G(3)=1/\ln 2$ (see
@heinavaara2023research, Section 3.15). The following computer-assisted bound
rules out that value.

$$
  K_G(3)>1.44270670523>\frac{1}{\ln 2}+0.00001166434 .
$$ (eq-grothendieck-lower-bounds-log-result)

The [companion proof](logarithmic-threshold.md) constructs a polynomial kernel
on the sphere whose vector score is $P=\alpha r$ and whose classical score is
$M$. The key inequality is $M/P<0.693141576433$. To see why this is enough,
take a positive quadrature rule of even order $m\ge8$ and the largest root $r_m$
of the Legendre polynomial of degree $m$. The rule gives a matrix of size
$m^2\times m^2$ with classical score at most $M$ and a three-dimensional
vector score of $P r_m^2$. The loss $1-r_m^2$ tends to zero. Already $m=900$
gives a finite counterexample with ratio above $1.44269631$.

**Where the computation enters.** Averaging around a tilted axis lets us
distribute the harmonic coefficients at 35 latitudes among 142 rows.
A violation of the resulting row inequality would give a cyclic order in
which all nonempty prefix sums are positive. We test every possible start,
using 6,400 points to eliminate prefixes and 42,436 points to score all the
surviving signings. Both rules represent the same harmonic moments.
The $142\times42\,436$ integer matrix is used only for the last check.
The matrix giving the Grothendieck ratio comes from the positive quadrature rule.

```{prf:lemma} The logarithmic comparison
:label: lem-grothendieck-lower-bounds-log-margin

One has $1/\ln 2+0.00001166434<1.44270670523$.
```

```{prf:proof} of [](#lem-grothendieck-lower-bounds-log-margin)
:nonumber:

The first 48 terms of $\sum_{j\ge1}2^{-j}/j$ approximate $\ln 2$ with
absolute error at most $2^{-48}$. Rational comparison gives
$\ln 2>0.6931471805599$, which implies the claim.
```

The next statement isolates the final implication proved in Lean. In the
spherical argument $p$ is the probability of the exceptional directions
and $e$ bounds their integrated error. Write $U=0.693141576433$.

```{prf:theorem} From the spherical estimates to a strict lower bound
:label: thm-grothendieck-lower-bounds-log-threshold

Suppose

$$
\begin{gathered}
 P\ge0.99991898290808,\qquad e\le0.00001261102281,\\
 0.00063115489637\le p\le0.00063115489638 .
\end{gathered}
$$

Put $G_*=0.6930806801$ and assume

$$
 M\le\max\{0.693 P,\ (1-p)G_*+0.982pM+e\}.
$$ (eq-grothendieck-lower-bounds-two-ranges)

Suppose a finite matrix $H$ has $C(H)\le M$ and two families of unit
vectors in $\mathbb R^3$ with score at least $P R^2$ for some
$R\ge1-10^{-12}$. Then $K_G(3)>1.44270670523$ and $K_G(3)>1/\ln 2$.
```

```{prf:proof} of [](#thm-grothendieck-lower-bounds-log-threshold)
:nonumber:

By [](#lem-grothendieck-lower-bounds-kernel-endpoint), $M<UP$.
Use $UP$ as the positive classical upper bound. The vector score
exceeds $1.44270670523\,UP$ since
$(1-10^{-12})^2>1.44270670523\,U$.
Apply [](#lem-grothendieck-lower-bounds-log-margin).
```

The [spherical argument and integer search](logarithmic-threshold.md)
establish the hypotheses. In particular $r_m\ge 1-1/m$, so one can take
$m=10^{12}$ in the defining formula for $H$ without constructing its
entries individually. The smaller $m=900$ witness uses a direct estimate
of $r_{900}$ in [](#thm-grothendieck-lower-bounds-finite-grid).

**Reproduction.** Extract the [certificate and verification code](certificate-k3-log/verification.zip)
and run the following command in the extracted directory.

```bash
bash replay.sh 4
```

The full run visits all 142 starts. The optional `quick` mode uses the
archived lists and omits the coverage search. The
[reproduction instructions](logarithmic-threshold.md#kg3-log-replay)
describe the independent integer checks and the matrix entry calculator.

## The 1202-row lower witness

Let $M$ be the $601\times321$ integer matrix `parentRows` of `Data3Charged.lean`
and $V$ the integer matrix `displacementRows` of the same size. The witness is
the stacked matrix

$$
W=\begin{pmatrix}M+V\\ M-V\end{pmatrix}\in\mathbb Z^{1202\times321}.
$$ (eq-grothendieck-lower-bounds-charged-stack)

The signed symmetries act on the 601 rows of $M$ in 16 orbits. Their action
on the first 301 rows agrees with the signed row action of the earlier
301-row witness. Four additional orbits have sizes 60, 60, 30 and 60, and
the last two have sizes 30 and 60. The search refitted the parent
coefficients and both families of vector directions. Every row of $M$
and every row of $V$ is nonzero.

```{prf:lemma} Score of a split matrix
:label: lem-grothendieck-lower-bounds-charged-split

For integer matrices $M,V$ of the same size and every real vector $b$,

$$
\Bigl\|\begin{pmatrix}M+V\\ M-V\end{pmatrix}b\Bigr\|_1
 =2\sum_i\max\bigl(|M_ib|,|V_ib|\bigr).
$$
```

```{prf:proof} of [](#lem-grothendieck-lower-bounds-charged-split)
:nonumber:

For real $h,x$ one has $|h+x|+|h-x|=2\max(|h|,|x|)$. Apply this to
$h=M_ib$ and $x=V_ib$ and sum over the rows.
```

In particular $C(W)\ge2C(M)$. For the matrices used here equality holds, as
shown below. On the vector side the two copies of a row may use different
directions, which is where the split gains.

Write $C_\circ=3851709641415792$.

```{prf:proposition} An attaining column signing for the split
:label: prop-grothendieck-lower-bounds-charged-attained

There is a Bob signing $b_\circ$ with $\|Wb_\circ\|_1=C_\circ$.
```

```{prf:proof} of [](#prop-grothendieck-lower-bounds-charged-attained)
:nonumber:

Take the 321 signs in `signingRows`. Integer evaluation of the 1202 row sums
and summation of their absolute values gives $C_\circ$.
```

At this signing $|V_i b_\circ|\le |M_i b_\circ|$ for every row, so
$\|Mb_\circ\|_1=C_\circ/2$. This is an integer evaluation outside Lean.

```{prf:theorem} A strict order-three bound from 1202 settings
:label: thm-grothendieck-lower-bounds-order-three-charged

If $2\sum_i\max(|M_ib|,|V_ib|)\le C_\circ$ for every Bob signing $b$, then
$K_G(3)>1.4406341981605324897358640445$.
```

```{prf:proof} of [](#thm-grothendieck-lower-bounds-order-three-charged)
:nonumber:

By [](#lem-grothendieck-lower-bounds-charged-split) the hypothesis says
$\|Wb\|_1\le C_\circ$ for every signing, that is $C(W)\le C_\circ$. The 1523
archived triples have integer numerators and common denominator $D=10^{60}$,
and each squared numerator norm is at most $D^2$. Their exact vector score is
$N/D^2$, where

$$
\begin{aligned}
N={}&5548904630808231630930925208648943\cdot10^{102}\\
    &+5215112716703140052105663223821264\cdot10^{68}\\
    &+2621612092116954015700217749579211\cdot10^{34}\\
    &+1348023118038898134489313269884992.
\end{aligned}
$$

The ratio $N/(D^2C_\circ)$ begins $1.4406341981605324897358640445028\ldots$. Lean
evaluates the integer numerator and proves the strict decimal comparison.
Passing to unit vectors can only increase the score, as in the proof of
[](#thm-grothendieck-lower-bounds-order-three-orbit).
```

**Classical upper bound.** The hypothesis of
[](#thm-grothendieck-lower-bounds-order-three-charged) is established outside
Lean, in two regions of Bob signings. Let $K$ be the 141-row reference matrix
and $T=639751292$.

*High region, $\|Kb\|_1>T$.* Choose an Alice signing $a$ maximizing
$a^{\mathsf T}Kb$ for this $b$. Then $\|K^{\mathsf T}a\|_1>T$, so a signed
symmetry takes $a$ to a listed record. For each listed $a$ the search
enumerates the Bob signings with $a^{\mathsf T}Kb>T$ by the exact cost of
flipping signs from a maximizing assignment. The list has 983,450 Alice
records, representing 126,520,920,188 eligible sign pairs.

All 60 signed column symmetries preserve
$b\mapsto\sum_i\max(|M_ib|,|V_ib|)$. The verifier checks the row
permutation for the two absolute fields together. For a displacement
supported on a single column, its absolute field equals its sole coefficient
in absolute value for every signing. This invariance allows the search to use
orbit representatives. The maximum in this region is $C_\circ$ for $W$ and
$C_\circ/2$ for $M$.

*Complement, $\|Kb\|_1\le T$.* For the parent, a signed row transport, a joint estimate for five signed
embeddings of the reference game, an integer Gram factor for the residual
and the sum of absolute rounding errors give the rational bound

$$
\|Mb\|_1\le\frac{6018296314275782856219630687661}{3125000000000000}
 <1925854820568251 .
$$ (eq-grothendieck-lower-bounds-charged-complement)

```{prf:lemma} Tangent bound
:label: lem-grothendieck-lower-bounds-charged-tangent

Let $A,B,U,t$ be real with $B\ge0$, $U>0$, $t\le A$ and $AB\le U^2$. Then
$\sqrt{(A-t)B}\le U-tB/(2U)$.
```

```{prf:proof} of [](#lem-grothendieck-lower-bounds-charged-tangent)
:nonumber:

Put $r=\sqrt{(A-t)B}$. From $(U-r)^2\ge0$ we get
$2Ur\le U^2+r^2=U^2+AB-tB\le2U^2-tB$. Divide by $2U$.
```

For the split, let $S$ contain the rows on which the maximum chooses
$|V_i b|$. On other rows choose Alice's sign to attain $|M_i b|$.
Set her sign to zero on $S$. The linear comparisons still apply at this
assignment. Filling the missing signs uniformly and independently gives
the zeroed payoff in expectation, with $b$ fixed in the complement.

In the Gram estimate write $d_i$ for the positive row diagonals, $w_j$ for
the positive column weights and $R$ for the residual of the Gram
factorization. Set $A=\sum_i d_i+\sum_{ij}|R_{ij}|$ and $B=\sum_j w_j^{-1}$.
The certified value $U=13777272925$ satisfies $AB\le U^2$.
Zeroing the rows in $S$ replaces $A$ by $A-t$, where $t=\sum_{i\in S}d_i$.
By [](#lem-grothendieck-lower-bounds-charged-tangent), the residual estimate
then decreases by at least $tB/(2U)$.
The residual enters the parent matrix with coefficient $300$, and the
verifier checks $\|V_i\|_1\le 300\,d_i B/(2U)$ for every row. The total
saving therefore covers $\sum_{i\in S}|V_i b|$. The split satisfies twice
the bound in [](#eq-grothendieck-lower-bounds-charged-complement). Its
integer score obeys

$$
\|Wb\|_1\le3851709641136501=C_\circ-279291 .
$$

Together the two regions give the hypothesis, and with
[](#prop-grothendieck-lower-bounds-charged-attained) they give $C(W)=C_\circ$
and $C(M)=C_\circ/2$. The exhibited ratio for the parent begins $1.4406340078179913\ldots$.
The split raises it by about $1.9\times10^{-7}$.

A rational Gram certificate for $W$ bounds the gain from changing both sets of
vectors on this matrix, in arbitrary real dimension, by $7.3\times10^{-35}$ in
the ratio. For this parent and its row allowances, every real choice of
displacements has ratio below $1.44063562996047335677$, also in arbitrary
dimension. This ceiling applies to the split family with this parent. The
[polynomial kernel](logarithmic-threshold.md) uses a different construction.

**Independent check of the high region.** A second implementation, which
shares no code with the search and is written in another language (Rust),
enumerated all 126,520,920,188 eligible pairs on the 983,450 supplied
records. It obtained $C_\circ/2$ for $M$ and $C_\circ$ for $W$. For each
matrix it enumerated the 117,877 records above the earlier cutoff $640611292$
once. These records account for 124,367,866,382 of the eligible pairs.
On the other 865,573 records it also ran a branch-and-bound that
matched the enumeration on every record. The collaborator recomputed both
exact vector numerators and all ball conditions, checked the common attaining
signing and verified the split payoff symmetry. The Rust verifier did not
check that the record list is complete, and it did not check the bound on
the complement. Those two parts rest on the primary certificate alone.
The [verifier](certificate-k3-1202/kgverify.zip) and
[run logs](certificate-k3-1202/kgverify-addendum-601.zip) document these
checks.

**Reproduction.** The [proof archive](certificate-k3-1202/proof.zip) contains
the two matrices, the triples, the record list, the decomposition and Gram
data for the complement, and the checkers for both regions. In a
repository checkout the [replay script](certificate-k3-1202/reproduce.py) first
compares the five Lean tables with the archive and then replays the integer
computations. Run it with Python 3.11 or later and a C++17 compiler with
OpenMP.

```bash
python3 -B docs/grothendieck-lower-bounds/certificate-k3-1202/reproduce.py
```

Add `--from-scratch` to regenerate the 983,450 records from the 81-row base as
well. The [replay transcript](certificate-k3-1202/verification.txt) records the
default calculation. The [replay instructions](certificate-k3-1202/README.txt) give the
standalone commands and the commands for the independent verifier.

### Refitting the displacements on near-maximizing signings

Keeping the same $601\times321$ parent, refit the displacements against 122
near-maximizing Bob signings and all their signed translates. The resulting
$1202\times321$ matrix has the same classical maximum $C_\circ$ and gives

$$
 K_G(3)>1.4406345070863321887076224.
$$

The [new computation](rotation-residual/computation.zip) specifies all 601
integer displacement rows. It checks every row allowance, the 60 payoff
symmetries and the attaining signing. The preceding complementary bound applies.
On the high region the integer search checks all 983,450 reference records.
Starting with the published Bob vectors and alternating twelve pairs of
rational best responses gives a vector score above the displayed multiple of
$C_\circ$. A separate implementation reproduced the rational numerator and
the high-region maximum by enumerating all 126,520,920,188 eligible sign pairs.
The complete reference list and complementary bound come from the original
certificate. The original Lean tables certify the preceding witness. The
refitted tables are checked by the external exact-arithmetic replay.

In a checkout, run the [replay script](rotation-residual/reproduce.py) with
Python 3.11 or later and a C++17 compiler with OpenMP. To run from the
downloads alone, extract the [new computation](rotation-residual/computation.zip),
create a `base` directory inside it, and save the [original proof](certificate-k3-1202/proof.zip)
and [Rust verifier](certificate-k3-1202/kgverify.zip) there as `proof.zip` and
`kgverify.zip`. Run `python3 -B verify.py --threads 4` from the extracted
directory. In a checkout the corresponding command is

```bash
python3 -B docs/grothendieck-lower-bounds/rotation-residual/reproduce.py --threads 4
```

### Changing the parent on two signed orbits

Let $V$ be the refitted displacements. Add the integer correction $H$ to
the parent in both halves, giving
$W'=\bigl(\begin{smallmatrix}M+H+V\\ M+H-V\end{smallmatrix}\bigr)$. The correction is supported on two
signed row-column orbits. Its two zero-based representative entries are
$H_{81,274}=-1455$ and $H_{511,135}=3128$. All entries and the signed action
are in the [computation archive](rotation-residual/computation.zip).

```{prf:theorem} The changed-parent witness
:label: thm-grothendieck-lower-bounds-order-three-changed-parent

If $\|W'b\|_1\le 3851709641420152$ for every Bob signing $b$, then
$K_G(3)>1.44063450712296358157292919$.
```

```{prf:proof} of [](#thm-grothendieck-lower-bounds-order-three-changed-parent)
:nonumber:

Use the 1202 Alice triples and 321 Bob triples in `Data3ChangedParent.lean`,
with common denominator $10^{60}$. Lean checks their squared norms, their
integer objective and a Bob signing attaining $3851709641420152$. Dividing
the vector objective by the hypothesized classical maximum gives the strict
inequality. Maximization over the spheres gives at least the displayed
unit-ball score.
```

The perturbation changes $\|Wb\|_1$ at every signing by at most
$2\sum_{ij}|H_{ij}|=274980$. On the low-reference region the refit's
upper bound becomes $C_\circ-279291+274980=3851709641411481$.
On the high region a second exhaustive pass over all 983,450 records lists
every Bob mask whose refit score exceeds $C_\circ-25000000$, up to the
signed symmetries. All other high-region signings have changed-parent score
at most $3851709616690772$. There are 122 retained masks. The correction
respects the same symmetries, and the largest of the 122 exact scores is
$3851709641420152$. This proves the hypothesis and identifies $C(W')$ exactly.
The replay above regenerates the high-mask list, recomputes the rational
vectors, and compares all five new Lean tables with the certificate.
A weighted Gram factorization also bounds this exact matrix's ratio by
$1.44063450712296358157292992$ in every vector dimension. The gap to its
exhibited rank-three strategy is less than $7.21\times10^{-25}$.

### Changing the parent after accounting for rounding

Five terms of the parent decomposition are rounded averages of 60 signed embeddings.
For each exact average $A_\ell$, write $E_\ell=60(B_\ell-A_\ell)$, where $B_\ell$
is the rounded matrix. The old split certificate charged $26387373688.56$ for
these errors. On the nonzero rows and columns of each $E_\ell$, Cauchy–Schwarz
bounds its sign norm by
$\sqrt{n_\ell m_\ell\max_j\sum_k |(E_\ell^\mathsf{T}E_\ell)_{jk}|}$.
Summing the resulting bounds saves $18366749681.0069$ in the split score.

Let $R=\sum_\ell w_\ell E_\ell/20000$ be the aggregate rounding error in the
parent. For the new perturbation $H$ we bound $H+R$ by one rational
diagonal semidefinite certificate. On the complementary region the resulting
integer upper bound is $3851751645453008$. On the high-reference region the exhaustive
search over 983,450 records retains 161 Bob masks whose previous split score
exceeds $3851669641415792$. The new score at all omitted high signings is at
most $3851746053729995$. Its maximum on the retained masks is $3851751647504592$, attained by the
deposited signing.

```{prf:theorem} The comparison-rounding witness
:label: thm-grothendieck-lower-bounds-order-three-rounding

If the classical score of the displayed $1202\times321$ integer matrix is
at most $3851751647504592$ for every Bob signing, then $K_G(3)>1.44063580573550098488089437$.
```

```{prf:proof} of [](#thm-grothendieck-lower-bounds-order-three-rounding)
:nonumber:

The rational triples in `Data3Rounding.lean` lie in the three-dimensional
unit ball and have common denominator $10^{60}$. Lean checks their norms,
integer objective, an attaining signing and the division by the classical cap.
The integer search and the complementary estimate above prove its hypothesis.
The [verification packet](comparison-rounding/verification.zip) includes the
semidefinite weights, exact inputs, high-search transcript, C++ source and
the algebra for the complementary estimate.
```

This exceeds the proved $1.44063563013471443$ ceiling for the preceding family with perturbation budget $274980$.

The same packet includes an intermediate $1362\times321$ witness giving
$K_G(3)>1.44063451038401460153579434$. It retains every stabilizer translate
of the displacement at two row orbits. Averaging the admissible row choices
preserves the complementary estimate. Its exact classical score is
$23110257848520912$. The new fixed $1202\times321$ matrix has unrestricted
ratio at most $1.44063580573554412$.

```bash
python3 -B docs/grothendieck-lower-bounds/comparison-rounding/reproduce.py --threads 4 --orbit
```

## The 301-row lower witness

The earlier 301-row witness gives $K_G(3)>1.4397098471655953$. It uses the
same 141-row reference game at a higher cutoff.
In this section $W$ denotes the matrix in `Data3Orbit.lean`. Starting from the 141 reference
directions, add two neighbors to each direction in a 15-element orbit and to
each direction in a 30-element orbit. Three further orbits, of sizes 10, 30
and 30, place directions at centers of gaps in the intermediate configuration
on the sphere. The search optimizes the matrix coefficients and both players'
vector directions. The resulting integer matrix has 301 Alice settings and
321 Bob settings.

```{prf:lemma} Transport of the sign cutoff
:label: lem-grothendieck-lower-bounds-orbit-transport

If each column of $V$ has absolute sum at most $s$, then
$\|Vu\|_1\le s\|u\|_1$ for every real vector $u$.
```

```{prf:proof} of [](#lem-grothendieck-lower-bounds-orbit-transport)
:nonumber:

The triangle inequality bounds $\sum_i|\sum_k V_{ik}u_k|$ by
$\sum_k |u_k|\sum_i |V_{ik}|\le s\sum_k|u_k|$.
```

Write $C_*=641951269303647081416258863417$.

```{prf:proposition} An attaining column signing
:label: prop-grothendieck-lower-bounds-orbit-attained

There is a Bob signing $b_*$ with $\|Wb_*\|_1=C_*$.
```

```{prf:proof} of [](#prop-grothendieck-lower-bounds-orbit-attained)
:nonumber:

Take the 321 signs in `sOrbitRow`. Integer evaluation of the 301 row sums,
followed by summation of their absolute values, gives $C_*$.
```

```{prf:theorem} A strict order-three bound from 301 settings
:label: thm-grothendieck-lower-bounds-order-three-orbit

For the given $W$, the bound $\|Wb\|_1\le C_*$ for every Bob signing $b$
implies $K_G(3)>1.4397098471655953$.
```

```{prf:proof} of [](#thm-grothendieck-lower-bounds-order-three-orbit)
:nonumber:

The 622 archived triples have integer numerators and common denominator
$D=10^{40}$. Each squared numerator norm is at most $D^2$. The exact vector
score divided by $C_*$ begins $1.4397098471655953648981198686680622\ldots$.
Lean evaluates the integer numerator and proves the strict decimal comparison.
Choosing unit vectors successively in the direction of each player's linear
objective can only increase the score. Since $C(W)=\max_b\|Wb\|_1$, the
hypothesis gives the claimed Grothendieck lower bound.
```

**Classical upper bound.** Let $K$ be the 141-row reference matrix and
$T=641519292$. For any Bob signing with $\|Kb\|_1>T$, take Alice signs $a$
attaining that score. Then $\|K^{\mathsf T}a\|_1\ge a^{\mathsf T}Kb>T$,
so a signed symmetry takes $a$ to one of the 4,309 archived Alice records.
For a listed $a$, put $h=K^{\mathsf T}a$. Starting with the signs of $h$,
flipping signs on a set $J$ costs exactly $2\sum_{j\in J}|h_j|$, including
free flips at zeros. Enumerating every set that leaves the score above $T$
gives exactly 625,968 Bob representatives under the signed symmetries and
global sign reversal.

The new reference is $H=VK$, where the largest absolute column sum of the
integer transport $V$ is $s=984625626$. By
[](#lem-grothendieck-lower-bounds-orbit-transport), every $b$ with
$\|Hb\|_1>sT$ occurs in the preceding list up to symmetry. Exactly 101,967
representatives pass this test. The verifier checks the signed symmetries of
$W$ and evaluates $\|Wb\|_1$ on every retained representative. The largest
value is $C_*$.

For the complement, the reconstruction writes $W=qH+pF$ with
$q=10^{12}$ and $p=999999444607$. It bounds the classical value of $F$ by
$U$, using nonnegative combinations of certified games, signed relabelings,
an integer Gram factor for the perturbation, and the sum of absolute
rounding errors. The resulting exact inequality is

$$
 \|Wb\|_1\le qsT+pU
 = C_*-\frac{3331653634016345743803}{40000000}<C_* .
$$ (eq-grothendieck-lower-bounds-orbit-complement)

This establishes the classical hypothesis of
[](#thm-grothendieck-lower-bounds-order-three-orbit). Together with
[](#prop-grothendieck-lower-bounds-orbit-attained) it gives $C(W)=C_*$.
A separate Gram certificate bounds the gain from changing both sets of
vectors on this particular matrix, even in arbitrary real dimension, by
$7.2\times10^{-35}$ in the ratio. With the displayed directions fixed, the
certificate gives a ceiling of $1.4397119$ for the search using arbitrary
row transports, the specified perturbation bound, 24 comparison groups and
128 listed embeddings. This ceiling is below $1/\ln 2$.

**Reproduction.** The [computation archive](certificate-k3-301/computation.zip)
contains the matrix, triples, sign lists, solver checkpoints and
independent checkers. In a repository checkout the
[replay script](certificate-k3-301/reproduce.py) first compares the Lean
inputs with the archive, then regenerates both new sign lists and checks
the classical maximum. Run it with Python 3 and a C++17 compiler with OpenMP.

```bash
python3 -B docs/grothendieck-lower-bounds/certificate-k3-301/reproduce.py
```

Add `--from-scratch` to regenerate the 4,309 parent records from the 81-row
base as well. From the extracted archive, the corresponding standalone
command is `python3 -B certificate.py --from-scratch`.

## The 141-row lower witness

Split two orbits of 30 rows of an 81-row integer matrix. For a row $r_i$ in either
orbit the comparison matrix has the pair $r_i+d_i,r_i-d_i$. Each of the other
21 rows becomes $2r_i$. Equal signs on a pair recover the original row, and
opposite signs select its displacement. Optimizing a matrix around this comparison
gives a $141\times321$ integer matrix $M_*$ with 462 rational vector triples.
The triples have common denominator $10^{36}$. Their exact objective is $q_*=N/10^{72}$,
where

$$
\begin{aligned}
N={}&924161982767004923304275072475\cdot 10^{60}\\
 &+569794056604412473073157292179\cdot 10^{30}\\
 &+614339537187061744866701519909.
\end{aligned}
$$

The classical maximum and the witnessed ratio are

$$
\begin{aligned}
C(M_*)&=641951276514383746,\\
\frac{q_*}{C(M_*)}&=1.439613903075240450253037537110037145\ldots .
\end{aligned}
$$

```{prf:theorem} Order three with 141 rows
:label: thm-grothendieck-lower-bounds-order-three-split

For the matrix $M_*$ in `Data3Split.lean`, the bound
$C(M_*)\le641951276514383746$ implies $K_G(3)>1.4396139030752404$.
```

```{prf:proof} of [](#thm-grothendieck-lower-bounds-order-three-split)
:nonumber:

Direct integer computation gives the stated $N$ and bounds each squared
numerator norm by $10^{72}$. With one player's vectors fixed, each of the
other player's vectors can be taken on the unit sphere by maximizing its
linear objective. Apply this first to the rows and then to the columns.
The resulting unit-vector objective is at least $q_*$. Dividing by the
classical upper bound gives the strict inequality by rational comparison.
```

Here is how the exhaustive computation supplies the hypothesis. Write
$f_K(a)=\|K^{\mathsf T}a\|_1$ for the score on the comparison matrix $K$.
Verified signed symmetries reduce the search on the 21 protected row signs
to 17,504 prefixes. On each prefix a weighted cover bounds the gain from
choosing displacements. The resulting exhaustive search lists 7,832,114
base signings above $314271488$. Starting from these signings and testing
the eligible choices of displacement rows gives 4,309 representatives
covering every signing with $f_K(a)>641519292$. Both matrices respect
the symmetries used in this reduction. The proof of coverage, including
the reverse search on the split rows, is given [below](#sec-kg-split-coverage).

For the complementary signings, the checker reconstructs
$M_*=KW+E+\sum_g H_g$. If $t$ is the maximum absolute row sum of $W$,
then $f_{KW}(a)\le t f_K(a)$. An integer Gram factor and a bound on its
residual give a uniform bound on $f_E(a)$ by weighted Cauchy–Schwarz.
The $H_g$ are copies of small games or certified comparison games, with any
integer rounding error included in their bounds. Adding the bounds gives
$f_{M_*}(a)\le641951274320921384$ on the complement. On the 4,309
representatives the exact maximum is $641951276514383746$, and the stored
signing attains it. This proves the stated value of $C(M_*)$.

(sec-kg-split-coverage)=
### Coverage of the split rows

**Splitting both orbits.**

The base has 81 rows and 321 columns. Its first 21 rows form a protected set. The remaining two orbits of 30 rows each have integer displacements $d_i$. The endpoint matrix uses rows $r_i+d_i,r_i-d_i$ on these orbits and $2r_i$ on the protected set. Dividing scores by two, a strategy selects either $\pm r_i$ or $\pm d_i$ on each split slot. Write its column sum as $x+e$, with $x$ the sum of its signed original rows and $e$ the sum of the signed displacements on the other slots. Let $C=C(R)$. Every partial original sum has norm at most $C$, by convexity or by filling the missing signs.

The checker verifies each supplied signed row and column permutation on the actual base matrix and each transformed displacement up to sign. A negative displacement sign exchanges the two settings in a pair. The base checker verifies that images of the retained prefixes, together with global sign reversal, cover all normalized prefixes. We may therefore put a full enlarged strategy into a retained prefix **before** filling its missing original rows. Their indices are disjoint from the prefix.

**A bound on the signed displacement in each prefix.**

Fix a retained prefix $P$. In an auxiliary game use $\tau d_i$ for the alternative, with $\tau>1$. Suppose $U(P)$ bounds its reduced classical score in this prefix. Set

$$
 L(P)=\max\left(0,\left\lceil\frac{U(P)-C}{\tau-1}\right\rceil\right).
$$

For any endpoint strategy with score above $C$, choose maximizing Bob signs $b$. The same choices and the same $b$ give $(x+e)b+(\tau-1)eb$ in the auxiliary game. It follows that $eb\le L(P)$ and $\|x\|_1>C-L(P)$. This argument only needs an upper bound on a signed contribution in an improving strategy.

To compute $U(P)$, the certificate gives a small weighted subset of rows. The checker verifies that averaging its images under the supplied signed maps gives total weight one to every row. Thus, for any fixed enlarged strategy and any Bob signs, its amplified score equals the average of its signed scores on those weighted images. An upper bound is the average of the maximum norms of the individual weighted blocks. The prefix fixes the signs of every sampled protected row in every image. The variable rows within each image offer the four signed options. The verifier computes the exact block maximum for every local protected sign pattern, with one global sign fixed. It also accounts for rounding the rational block coefficients to integers by adding the sum, over slots, of the larger of the two row-wise one-norm errors. All averaging, ceilings, and error bounds use integers.

The block checker bounds a suffix by its already computed maximum, proceeding from the shortest suffix upwards. Convexity permits the initial lower bound from the next suffix. The triangle inequality justifies pruning a branch when its current norm plus the suffix bound cannot beat the incumbent.

**Exhausting the improving endpoint strategies.**

The base checker proves each proposed suffix bound and enumerates every full base signing above the supplied cutoff in the retained prefixes. The cutoff is at most $C-L(P)$ for each prefix. Starting from the partial sum $x$ of an improving strategy, fill its missing rows in reverse order of the split list, choosing a sign maximizing the one-norm after each addition. Each step preserves or increases the norm, by convexity. This constructs an enumerated base signing in the same prefix.

The second search walks those chains backwards. It tries removals in increasing order and admits a removal if the old sign could have attained the two-sign maximum. The residual norms decrease along the reverse chain. At every ancestor of an improving endpoint, its residual norm plus $L(P)$ exceeds $C$, since the endpoint's signed displacement against its maximizing Bob sign is at most $L(P)$. There is also a triangle-inequality bound on the norm of the available displacements. For this bound the checker tabulates all subsets and signs within blocks of eight displacements, then adds the block maxima. Enlarging a set of available rows cannot lower its maximum norm, by convexity. These two bounds justify the subtree and endpoint pruning rules.

Before trying every sign on the removed slots, the checker uses a sharper endpoint bound. With $b_j=\operatorname{sgn}(x_j)$ and $|e_j|\le s_j$, one has $|x_j+e_j|\le |x_j|+b_j e_j+2(s_j-|x_j|)_+$. Summing the linear parts over independent displacement signs gives at most $\sum_{i\in S}|d_i b|$. The checker may use $|S|\max_i|d_{ij}|$ for $s_j$. All remaining combinations are evaluated exactly. Every retained endpoint signing whose reduced score exceeds $C$ is written to a file. The incumbent in this step stays at $C$, so finding one violation cannot hide another.

**Enlarging the second list to a neighborhood of the classical maximum.**

A second integer endpoint uses the same 81 original rows and a new pair of 30-row displacement orbits. Its recipe combines the preceding integer displacements with the new equivariant direction and rounds the result by an odd nearest-integer map. The verifier reconstructs every row and checks the signed permutations.

Write $b_0=216{,}000$ and let $C=320{,}975{,}646$ as before. For each protected prefix the same 25-row weighted cover bounds the new amplified score by $U(P)$. The gain for a signing above $C-b_0$ in reduced units is at most $\lceil(U(P)-C+b_0)/(\tau-1)\rceil$. The computation uses the slightly looser sum of the original ceiling and $\lceil b_0/(\tau-1)\rceil$. It completes the monotone removal search at this lower threshold, retaining matched as well as opposite-sign strategies. On a tie it fills a missing row with the positive sign. Every original partial can use this deterministic completion. Its reverse chain is among the ones searched.

Denote this second endpoint in the original, doubled units by $K$. The resulting list covers every Alice signing with $\|a^\top K\|_1>2(C-b_0)$, up to the checked signed symmetries. The final perturbations respect the listed symmetries, so a single representative suffices.

The [141-row certificate](certificate-k3-split/README.txt) reads the matrix, vectors
and attaining signs from the Lean source. The full replay regenerates the list of
signings. The shorter replay checks the archived list and the remaining arithmetic.

```bash
python3 -B docs/grothendieck-lower-bounds/certificate-k3-split/reproduce.py --threads 4
python3 -B docs/grothendieck-lower-bounds/certificate-k3-split/reproduce.py --vectors-only
```

For this same matrix, a second rational Gram certificate bounds the increase
over $q_*/C(M_*)$ obtainable by reoptimizing *all* vectors, even in arbitrary
real dimension, by $7.31\times10^{-35}$. A separate dual certificate uses the
stored vectors and bounds the ratio obtainable by the specified invariant
matrix search (column contractions, a semidefinite remainder, and the
certified games) by $1.439613934233937$, less than $3.12\times10^{-8}$
above the exhibited ratio. These two estimates describe the limits of the
particular construction. A bound on $K_G(3)$ itself must hold for all matrices.

## A global upper bound from a rotated measurement grid

Designolle et al. construct a finite local model on 406 measurement directions
in $\mathbb S^2$. Changing the outcome sign extends it to the antipodes.
Let $P$ be the convex hull of those signed directions. Their supplement gives
the squared inradius $\eta^2$ and the squared approximation error $\upsilon$ as
exact rationals. The finite-model visibility is $w_{\rm D}=(173/250)/(1+\sqrt{\upsilon})$.
Using the ball of radius $\eta$ on both sides gives
$1/(w_{\rm D}\eta^2)=1.454633656718692947\ldots$ as the upper endpoint.
The authors give the parameters publicly and offer the explicit local decomposition
on request. We use their finite local-model result as an input. See @designolle2023improved,
in particular Eq. (4) and its supplement.

For a polytope $P$ with unit vertices $V\subset\mathbb S^2$, a *finite local model
at visibility $w$* means that $(w\langle u,v\rangle)_{u,v\in V}$ is a convex
combination of matrices of the form $(\varepsilon_u\delta_v)_{u,v\in V}$ with
all signs in $\{\pm1\}$. A common sign change on one side handles the singlet sign.
By independently writing each $p_i,q_j\in P$ as a convex combination of vertices,
every finite real matrix $M$ satisfies

$$
\sum_{ij}M_{ij}\langle p_i,q_j\rangle\le C(M)/w .
$$

Indeed, for each choice of vertices a deterministic assignment to the vertices
induces an assignment to the row and column settings of $M$. Averaging first
over that assignment and then over the vertex choices gives the inequality.

**Rotation bound.** Suppose $0<h<1$, $hB_2^3\subset P\subset B_2^3$, and all
vertices of $P$ have unit length. Let $a=19/20$ and put

$$
 b=\frac{1+h}{2},\qquad \delta=\frac{1-h}{2},\qquad
 r=h+\frac{h^3(1-h)}4,\qquad s=\sqrt{1-2ah+a^2}.
$$

If $\lambda=b^2+a(r-b)-s\delta>0$ and $P$ has a finite local model at
visibility $w>0$, then $K_G(3)\le 1/(w\lambda)$.

*Proof.* Write $h_P(z)=\max_{v\in V}\langle v,z\rangle$ and
$\rho(z)=\max\{t:tz\in P\}$ for unit $z$. Let $\alpha$ and $\beta$ be
their respective averages over the unit sphere with normalized area measure.

First, $\alpha\ge b$. Partition the sphere into the Voronoi cells of the
vertices. Each cell is an intersection of hemispheres and contains its
vertex $v$. All points of the cell have angular distance at most $\arccos h$
from $v$, since $h_P\ge h$. In polar coordinates about $v$, each meridian
therefore meets the cell in an interval $[0,T]$ with $T\le\arccos h$.
On this interval $h_P=\cos\theta$. Its mean with weight $\sin\theta$ equals
$(1+\cos T)/2\ge b$. Integrating over meridians and cells gives the claim.

Second, $\beta\ge r$. Triangulate each facet using its vertices. For one
triangle let $d\ge h$ be its plane's distance from the origin, and measure
planar coordinates $t$ from the perpendicular foot. The vertex coordinates
$t_1,t_2,t_3$ satisfy $\|t_k\|^2=1-d^2$. The mean with respect to uniform
planar area is

$$
 \mathbb E_{\rm area}\|t\|^2=
 \frac{3(1-d^2)+\|t_1+t_2+t_3\|^2}{12}\ge\frac{1-d^2}{4}.
$$

This follows from the barycentric moments $\mathbb E\lambda_i^2=1/6$ and
$\mathbb E\lambda_i\lambda_j=1/12$ for $i\ne j$. The radius
$u=\sqrt{d^2+\|t\|^2}$ lies in $[d,1]$. Radial projection onto the sphere
has area Jacobian $d/u^3$, between $d$ and $d^{-2}$. The mean of $\|t\|^2$
on the spherical patch is therefore at least $d^3(1-d^2)/4$. On this patch
$\rho=u=d+\|t\|^2/(u+d)\ge d+\|t\|^2/(1+d)$.
Its mean is at least $d+d^3(1-d)/4$. This function is increasing on $[0,1]$,
so averaging over all patches proves $\beta\ge r$.

Choose a maximizing family $x_i,y_j\in\mathbb S^2$ for $Q=Q_3(M)$.
Take one Haar-uniform $R\in{\rm SO}(3)$ common to both players. Choose a
maximizing vertex $v(z)$ for $h_P(z)$, breaking ties measurably, and set

$$
 A_R(x)=R^{-1}v(Rx),\qquad B_R(y)=\rho(Ry)y .
$$

Both $R A_R(x)$ and $R B_R(y)$ belong to $P$, so their unrotated bilinear
score is at most $C(M)/w$ for every $R$. Invariance under rotations fixing
$x$ makes $\mathbb E A_R(x)$ parallel to $x$, and its inner product with $x$
is $\alpha$. Likewise $\mathbb E B_R(y)=\beta y$.
The pointwise deviations satisfy

$$
 \|A_R(x)-ax\|^2=1-2a h_P(Rx)+a^2\le s^2,\qquad
 \|B_R(y)-by\|\le\delta .
$$

The bilinear objective on these two families of deviations is at least
$-s\delta Q$ for each $R$. Indeed, after rescaling they lie in the unit balls,
where the maximum absolute objective is $Q$ by linearity in each vector and
a sign change on one side. Expand this residual objective and take expectations.
The identities for the means give

$$
 \frac{C(M)}{w}\ \ge\
 \mathbb E\sum_{ij}M_{ij}\langle A_R(x_i),B_R(y_j)\rangle
 \ \ge\ (b\alpha+a\beta-ab-s\delta) Q
 \ \ge\ \lambda Q .
$$

This holds for every finite $M$. Taking the supremum proves the rotation bound.

```{prf:lemma} Averaging a centered bilinear score
:label: lem-grothendieck-lower-bounds-averaged

Write $F(X,Y)=\sum_{ij}M_{ij}\langle X_i,Y_j\rangle$ and $Q=F(x,y)$.
On any probability space take random vector families $A,B$ for which the
mixed scores $F(A,y)$ and $F(x,B)$ are integrable and have means $\alpha Q$
and $\beta Q$. Suppose pointwise that $F(A,B)\le U$ and
$F(A-ax,B-by)\ge-eQ$. Then $(b\alpha+a\beta-ab-e)Q\le U$.
```

```{prf:proof} of [](#lem-grothendieck-lower-bounds-averaged)
:nonumber:

Expand $F(A-ax,B-by)$ bilinearly to obtain
$bF(A,y)+aF(x,B)\le U+(ab+e)Q$ for every sample. Integrate the two
mixed scores and use their means. In the rotation proof the variables are
bounded and measurable, $e=s\delta$, and $U=C(M)/w$.
```

With $h=0.9967561175483381$ and $w=0.6919401772871383$, the published exact
inputs give $h^2\le\eta^2$ and $w^2\upsilon\le(173/250-w)^2$ with $w<173/250$.
Thus the finite model applies at $w$ (the zero correlation is local).

```{prf:theorem} Uniform numerical upper bound
:label: thm-grothendieck-lower-bounds-order-three-upper

Use these $h,w$ and the constants $a,b,\delta,s,r$ of the rotation bound. Let
$Q=F(x,y)$ be the maximum of the score on the three-dimensional unit balls,
and let $C>0$. Suppose the mixed scores $F(A,y),F(x,B)$ are integrable and
have means $\alpha Q,\beta Q$ with $\alpha\ge b$ and $\beta\ge r$.
If $F(A,B)\le C/w$, $\|A_i-ax_i\|\le s$, and $\|B_j-by_j\|\le\delta$
for every sample and setting, then $Q/C\le1.4512635753$.
```

```{prf:proof} of [](#thm-grothendieck-lower-bounds-order-three-upper)
:nonumber:

Rescale the two deviations by $-1/s$ and $1/\delta$. The resulting vectors
belong to the unit balls, so their score is at most $Q$. Apply the averaging
lemma with $e=s\delta$. Use the rational
$S=9307726176761760540/10^{20}$ and put $\ell=b^2+a(r-b)-S\delta$.
Squaring gives $S\ge s$. Exact rational comparison gives $\ell>0$ and
$1.4512635753\,w\ell\ge1$. Now $\ell Q\le C/w$ implies the result.
```

The rounded grid satisfies these hypotheses with $C=C(M)$ for each nonzero
finite matrix. Its optimal unit-vector score equals its unit-ball optimum
by linearity in each vector. Taking the supremum preserves the uniform
bound $1.4512635753$, which is strictly below $1.451263576$. Hence

$$
 K_G(3)<1.451263576 .
$$ (eq-grothendieck-rotation-upper)

The [exact arithmetic checker](rotation-upper/verify.py) uses integer square roots
and the [three rationals from the supplement](rotation-upper/inputs.json).
Passing the original Julia supplement as an argument also checks the inputs
digit for digit.

```bash
python3 docs/grothendieck-lower-bounds/rotation-upper/verify.py
```

Omar extends the same 406-direction local model by pairing a nearest vertex
with a point on the radial boundary of its convex hull. Bounds on the spherical
averages of these two maps give $K_G(3)<1.4503918$, including the rounding
allowance for the published grid. The note includes an exact-arithmetic
certificate and verifier. See @omar2026rotation.

Márton et al. report the stronger global upper bound $K_G(3)\le1.44705$,
attributed to unpublished work of L. E. Porto et al. communicated by
Sébastien Designolle. Their preprint states the bound without its proof.
Taken with the refitted 1202-row witness, the reported upper bound leaves a gap of about $0.00641549$.
The grid-rotation proof above uses only the older published finite model.
See @marton2026exact and @designolle2023improved.

A global local model reaching the 1202-row witness ratio would need visibility
$0.6941387350632420\ldots$. The finite model used here has
$w_{\rm D}=0.6919401772871383\ldots$ even before extending it to all directions.
Improving only the geometric extension factor up to one would therefore
still leave a gap at this witness.

## Averaging the error in the finite local model

Omar's proof uses the shrunk finite visibility. Equation (D1) in Appendix D of
@designolle2023improved supplies an additional input. For the Gram matrix $G'$ of the
actual 406 unit directions there is a local matrix $L$ such that

$$
 v_0G'=L+E,\qquad v_0=173/250,\qquad \|E\|_F^2\le\upsilon.
$$

The Julia supplement gives $\upsilon$ as an exact rational and makes the
underlying local decomposition available from the authors on request. The
following argument averages $E$ before estimating its contribution. It allows
a displacement of $10^{-6}$ from each corresponding rational unit vertex.

For $z$ uniform on the sphere, write $s(z)$ and $c(z)$ for convex combinations
of signed coordinate vectors representing Alice's and Bob's choices of finite
settings. Use the same Haar rotation $R$ on both measurement inputs. In
$s(Rx)^\top Lc(Ry)$ each party uses a local mixture. Its Bell score is bounded
by the classical value $C$. For the error term, $E^\top s(Rx)$ and $c(Ry)$ are
vectors in $L^2(SO(3);\mathbb R^{406})$. If each unsigned Alice label is sampled
with probability at most $p_*$ and $s_B\ge\mathbb E\|c(z)\|^2$, Jensen's
inequality gives $\mathbb E\|E^\top s(Rx)\|^2\le p_*\upsilon$. Hence the
absolute error in the averaged score is at most
$k\sqrt{p_*s_B\upsilon}\,C$, where $k$ bounds the unrestricted real Grothendieck constant.

Alice starts with the nearest vertex. Triangulate each gnomonic normal cell by
joining its vertex to consecutive polar corners. On the triangle with neighboring
vertex $w$, let $r$ be the barycentric coordinate of the cell vertex $v$. Give
$w$ weight $\max(0,1-50r)/2$ and give $v$ the remaining weight. Reflection in
$(v-w)^\perp$ exchanges the two triangles across the edge, so their mass
transfers cancel. The original nearest-vertex probabilities still apply. The
planar polar triangle areas bound their solid angles, giving $p_*\le0.0026922413385$.

For Bob let $q=\rho(z)z$ lie on a facet and let $p$ be the origin's perpendicular
projection on its plane. If all barycentric coordinates of $q$ are at least
$1/200$, use $q+(13/1000)(q-p)$. Use $q$ elsewhere. The three resulting weights
are nonnegative on every facet. Use them on the corresponding actual vertices.
Exact simplex integration gives $s_B\le0.5091538008714$. If the mean projection
of a selected unit vertex on $z$ is $g$, moving it by at most $\varepsilon$
costs at most $\varepsilon\sqrt{1-g^2}+\varepsilon^2/2$ in mean projection.
This follows by resolving its displacement into normal and tangential components
and applying Cauchy–Schwarz.

Write $Q$ for the rank-three optimum and $S$ for the mean score of the two
rounded vector strategies. Haar equivariance makes the mean rotated responses
scalar multiples of the input directions. Subtracting these means leaves a
Hilbert-space score bounded by the product of the two residual norms times
$kC$. The [integrals below](#sec-kg-rotated-integrals)
give the following constants for $k=1.7799$ from @heilman2026primaldual.

```{prf:theorem} From the averaged scores to the order-three upper endpoint
:label: thm-grothendieck-lower-bounds-haar-residual

Put $g=996487592497427012/10^{18}$, $d=5697372926552/10^{18}$ and
$h=70908000414603/10^{18}$. If $C>0$,
$v_0 S\le(1+d)C$ and $gQ\le S+hC$, then $Q/C<1.450259749626$.
```

```{prf:proof} of [](#thm-grothendieck-lower-bounds-haar-residual)
:nonumber:

Multiply the second inequality by $v_0$ and use the first. Exact rational
comparison gives $((1+d)/v_0+h)/g<1.450259749626$.
```

The two score estimates hold for every finite matrix. Their common rational
upper endpoint is strictly below $1.450259749626$, so taking the supremum gives
$K_G(3)<1.450259749626$. With Krivine's classical upper bound in both
Hilbert-space estimates the same calculation gives $K_G(3)<1.450259852877$.
The [computation supplement](rotation-residual/computation.zip) includes the
exact arithmetic, frozen geometry, original Julia supplement, and its source
verifier and license. The 406-setting residual is a cited input. Run the
following from a checkout for the upper endpoints and both method obstructions.

```bash
python3 -B docs/grothendieck-lower-bounds/rotation-residual/reproduce.py --upper-only
```

(sec-kg-rotated-integrals)=
### Integrals for the randomized responses

**Bounding the contribution of the finite residual.**

Encode a signed vertex by a signed coordinate vector in $\mathbb R^{406}$. Let $s(z)$ be Alice’s code and $c(z)$ Bob’s, both convex combinations of signed coordinate vectors. Let $a'(z)$ and $b'(z)$ be the associated combinations of the actual vertices. Use a common Haar rotation $R$. For arbitrary unit settings $x,y$,

$$
 v_0\langle a'(Rx),b'(Ry)\rangle=s(Rx)^\top Lc(Ry)+s(Rx)^\top E c(Ry).
$$

The first term defines a local correlation at every rotation, by linearity in the vertex mixtures. In the second term take $E^\top s(Rx)$ and $c(Ry)$ as vectors in $L^2(SO(3);\mathbb R^{406})$. Let $p_i$ be the probability of choosing the unsigned label $i$ when Alice’s convex combination is sampled, and $p_*\ge\max_i p_i$. Jensen’s inequality gives $\mathbb E\|E^\top s(Rx)\|^2\le\sum_i p_i\|E_{i,:}\|_2^2\le p_*\upsilon$. Put $s_B\ge\mathbb E\|c(Ry)\|^2$. The contribution of the second term to any Bell score is at most $k\sqrt{p_*s_B\upsilon}\,C(M)$ in absolute value, where $k$ is Krivine’s upper bound on the real Grothendieck constant.

For nearest-vertex Alice, the probability $p_i$ is the combined solid angle of the two opposite normal cells, divided by $4\pi$. For a cell at $v$ triangulate its gnomonic image in the plane $v\cdot x=1$ by joining $v$ to adjacent polar vertices $q_F,q_{F'}$. Each such triangle has planar area $|\det(v,q_F,q_{F'})|/2$. This bounds its solid angle above because the radial Jacobian is $\|x\|^{-3}\le1$. The sum gives $p_*\le0.0026922413385$.

Bob keeps the face response from the preceding section. On the modified triangle his weights are $\lambda'_i=(1+t)\lambda_i-tp_i^{F}$, where $p_i^{F}$ are the nonnegative barycentric coordinates of the foot. Put $u=(1-3/200)^2$, the fraction of the area of each face where the modification applies. With respect to uniform planar barycentric measure, the full-triangle mean of $\sum_i\lambda_i^2$ is $1/2$. On the inner triangle its mean is $1/3+u/6$, and the mean of $\sum_i\lambda_i p_i^{F}$ is $1/3$. Since $\sum_i(p_i^{F})^2\le1$, comparison of solid-angle density with planar density, using $1\le\rho^{-3}\le\eta^{-3}$, gives

$$
 s_B\le\eta^{-3}\left(\frac12+u\left[(2t+t^2)(1/3+u/6)-2t(1+t)/3+t^2\right]\right)
 \le 0.5091538008714.
$$

**Interpolating Alice across Voronoi edges.**

Consider a normal-cell triangle $(v,q_F,q_{F'})$ and the vertex $w$ in the neighboring cell across its polar edge. Denote the barycentric coordinate of $v$ in this triangle by $r$. Write $x$ for the point on its plane and $z=x/\|x\|$ for the corresponding sphere direction. Both polar vertices satisfy $(v-w)\cdot q_F=(v-w)\cdot q_{F'}=0$. Consequently $\langle v-w,z\rangle=r(1-v\cdot w)/\|x\|$.

Use the weight $d=(1-r/\zeta)/2$ on $w$ when $0\le r\le\zeta=1/50$, and take $d=0$ elsewhere. The response is $(1-d)v+dw$. Reflection in $(v-w)^\perp$ exchanges the two triangles on that edge, preserves spherical area and preserves $r$. The mass transferred from $v$ to $w$ equals the mass transferred from $w$ to $v$. Hence every marginal label probability $p_i$ stays equal to its nearest-vertex value.

For each cell triangle let $D=|\det(v,q_F,q_{F'})|$ and $e=1-v\cdot w$. Write $H=\sum D e/(4\pi)$ and $H'=\sum D(e-2\varepsilon)/(4\pi)$, summing over all the triangles on both sides of every edge. The checker verifies $e>2\varepsilon$ throughout. The projection lost by mixing the nominal vertices is at most

$$
 L_1=H(\zeta^2/12-\zeta^3/24).
$$

Indeed the gap is $der/\|x\|$, and the area density $D\|x\|^{-3}$ is at most $D$. Integrating over the other barycentric coordinate supplies the factor $1-r$. For the corresponding actual vertices $v',w'$, the squared response norm is $1-2d(1-d)(1-v'\cdot w')$. Since $1-v'\cdot w'\ge e-2\varepsilon$ and $\|x\|^{-3}\ge\eta^3$, the mean squared norm decreases by at least

$$
 L_2=H'\eta^3(\zeta/3-\zeta^2/8).
$$

These calculations use $\int_0^\zeta (1-r)d(r)r\,dr=\zeta^2/12-\zeta^3/24$ and $\int_0^\zeta (1-r)2d(r)(1-d(r))\,dr=\zeta/3-\zeta^2/8$.

**Returning to the actual model directions.**

Suppose a random signed unit vertex $v$ is chosen at $z$ with mean projection $g=\mathbb E(v\cdot z)>0$. The corresponding $v'$ has $\|v'-v\|\le\varepsilon$. The unit-length identity $v\cdot(v'-v)=-\|v'-v\|^2/2$ bounds the mean loss of projection by

$$
 \delta(g)=\varepsilon\sqrt{1-g^2}+\varepsilon^2/2.
$$

To see this, decompose $z$ along $v$ and its orthogonal complement and use $\mathbb E\sqrt{1-(v\cdot z)^2}\le\sqrt{1-g^2}$. The function $g-\delta(g)$ increases on $[0,1]$. Thus $a=(\alpha-L_1)-\delta(\alpha-L_1)$ and $b_0=(\beta+tU)-\delta(\beta+tU)$ are lower bounds on the actual mean projections. The actual Alice residual has mean-square norm at most $1-L_2-a^2$. For Bob, $\|b'-b\|\le\varepsilon$ by using identical barycentric weights on corresponding vertices. Removing the projection onto $z$ is an orthogonal projection in $L^2(S^2;\mathbb R^3)$, so his residual norm is at most $\sqrt{v_b}+\varepsilon$.

Haar equivariance now gives $\mathbb E R^\top a'(Rx)=g_a x$ and $\mathbb E R^\top b'(Ry)=g_b y$. Subtract these means. The two centered functions define a second Hilbert-space score, bounded in absolute value by the product of their norms times $k C(M)$. Applying both estimates to vectors attaining the three-dimensional optimum proves

$$
 K_G(3)\le \frac{(1+k\sqrt{p_* s_B\upsilon})/v_0
 + k\sqrt{1-L_2-a^2}\,(\sqrt{v_b}+\varepsilon)}{a b_0}
 < 1.450259852877.
$$

The script `check_haar_upper.py` uses rational arithmetic with outward rounding. Keeping Alice on the single nearest vertex throughout gives $1.450260707572$ with the same bound on $s_B$. Putting the separate theorem $K_G(\infty)\le 1.7799$ of @heilman2026primaldual into the same inequality gives $K_G(3)<1.450259749626$. The archive checks both substitutions. It takes the unrestricted bound as a cited theorem in the second calculation.

## The earlier 81-row order-three witness

The 81-row matrix $M$ was obtained from the $81\times321$ example of @marton2026exact, see
below. It is stored in `Data3.lean` of the Lean source, one row per line, with
$81+321$ rational vectors in $\mathbb R^3$ (numerators over $10^{15}$) and an attaining
classical assignment. Written with single spaces between entries and a line feed after
every row, $M$ has SHA-256 digest

```text
51739169f4c104a1bc98cdc7bd13ac3f652a551af1835c867c49ac8e66ba0822
```

The values are

$$
\begin{aligned}
B=C(M)&=320975296,\\
q&=\frac{461845159210737970564046146266219485493}{10^{30}},\\
\frac{q}{B}&=1.438880701930213254056929497\ldots.
\end{aligned}
$$ (eq-grothendieck-lower-bounds-values)

```{prf:theorem} Order three
:label: thm-grothendieck-lower-bounds-order-three

For the matrix $M$ above, if $C(M)\le320975296$, then $K_G(3)>1.43888070193021$.
```

```{prf:proof} of [](#thm-grothendieck-lower-bounds-order-three)
:nonumber:

Every vector has squared numerators summing to at most $10^{30}$, so it lies in the unit
ball, and the value of the vectors is exactly $q$; Lean checks both by computation. For
fixed column vectors $v_j$ the value is $\sum_i\langle u_i,w_i\rangle$ with
$w_i=\sum_jM_{ij}v_j$, so replacing every $u_i$ by the unit vector in the direction of
$w_i$ does not decrease it, by the Cauchy–Schwarz inequality; the same then holds for the
$v_j$. Hence unit vectors in $\mathbb R^3$ attain at least $q$, and
$q>1.43888070193021\cdot320975296$ by exact rational comparison.
```

The exhaustive search below proves $C(M)\le320975296$, and the signs in the data attain
this value, so $C(M)=320975296$ and this witness gives $K_G(3)>1.43888070193021$.

## The 81-row exhaustive classical certificate

Put $f_M(a)=\|M^{\mathsf T}a\|_1$. At a node of the search, let $v$ be the
column-sum vector of the rows already assigned signs. If the remaining rows
have classical value at most $c_k$, every completion has value at most

$$
\|v\|_1+c_k.
$$ (eq-grothendieck-lower-bounds-pruning)

The triangle inequality proves this pruning bound. The checker re-establishes
all supplied tail bounds from shorter tails before using them in the full
search. It also checks that the reordered matrix is an exact row permutation
of the supplied witness. No optimizer output is accepted as a classical upper
bound.

The symmetry certificate supplies 60 signed row-and-column permutations. Each
is checked entry by entry against the integer matrix. They preserve a prefix
of 21 rows. After global sign reversal fixes one prefix sign, the checker
verifies that images of 17,504 retained prefixes cover all $2^{20}$ assignments.
The unrestricted remaining signs are then searched for every retained prefix.
Coverage and invertibility suffice; the checker does not assume group closure.

All partial sums and pruning operations use integer arithmetic, with explicit
range checks. A fixed cutoff avoids reliance on an asynchronously updated
incumbent. The search establishes $C(M)\le320975296$. The supplied sign vector
attains this value, proving equality.

From a clone of the repository, the [order-three certificate](certificate-k3/README.txt) runs
with

```bash
python docs/grothendieck-lower-bounds/certificate-k3/reproduce.py
```

It requires Python 3.9 or later and a C++17 compiler with OpenMP, uses two CPU threads by
default, and needs no network connection or Python packages. It writes the matrix from
`Data3.lean` (and its rows in the search order) to a temporary directory, checks both
against the hashes of the recorded run, compiles the checker, proves the classical upper
bound, and replays the vector checks. `--enumerate-near` additionally regenerates the
retained assignments of the next section. The supplied tests compare the search with
brute force on small instances, reject incorrect tail bounds and row permutations, check
arithmetic limits, and compare complete near-set enumeration and signed-symmetry coverage
with exhaustive lists. These tests support the implementation; the mathematical argument
for exhaustive coverage and pruning is given above.

## Reusing a classical certificate

An exhaustive search can also retain all assignments above a threshold rather
than only certify a maximum. This produces a reusable certificate for nearby
matrices. The following elementary perturbation estimate is the only analytic
ingredient.

For a matrix $D$, write $\|D\|_{\mathrm{ent},1}=\sum_{i,j}|D_{ij}|$.
This denotes the entrywise absolute sum.

```{prf:lemma} Perturbation bound
:label: lem-grothendieck-lower-bounds-perturbation

For real matrices $M_0,Y$ of the same size, $a\in\{\pm1\}^n$, and $t\ge0$,

$$
f_Y(a)\le t f_{M_0}(a)+\|Y-tM_0\|_{\mathrm{ent},1}.
$$
```

```{prf:proof} of [](#lem-grothendieck-lower-bounds-perturbation)
:nonumber:

Apply the triangle inequality to
$Y^{\mathsf T}a=tM_0^{\mathsf T}a+(Y-tM_0)^{\mathsf T}a$ and use
$|a_i|=1$ to bound the second term by the entrywise absolute sum.
```

```{prf:theorem} Reusable classical upper bound
:label: thm-grothendieck-lower-bounds-reuse

Let $M_0,Y\in\mathbb R^{n\times m}$, $T,R\in\mathbb R$, $t\ge0$, and let
$S$ be a finite set of real $n$-vectors. Suppose that:

1. For every sign vector $a$ with $f_{M_0}(a)>T$, there exists a sign vector
   $s\in S$ with $f_Y(a)=f_Y(s)$.
2. $f_Y(s)\le R$ for every $s\in S$.

Then

$$
C(Y)\le\max\left\{R,\ tT+\|Y-tM_0\|_{\mathrm{ent},1}\right\}.
$$ (eq-grothendieck-lower-bounds-reuse)
```

```{prf:proof} of [](#thm-grothendieck-lower-bounds-reuse)
:nonumber:

If $f_{M_0}(a)>T$, the retained representative bounds $f_Y(a)$ by $R$.
Otherwise, [](#lem-grothendieck-lower-bounds-perturbation) and $t\ge0$
bound it by $tT+\|Y-tM_0\|_{\mathrm{ent},1}$. Maximizing over $a$ proves
the assertion. Equality at the threshold belongs to the second case.
```

For a nonempty retained set of sign vectors one may take
$R=\max_{s\in S}f_Y(s)$. If representatives were obtained using signed
symmetries of $M_0$, those maps must preserve $f_Y$ as well. Invariance of
$M_0$ alone does not imply the first hypothesis. A heuristic collection of
near-optimal assignments likewise does not establish coverage.

For the order-three witness, an exhaustive search above $T=319975296$ produces
15,497 retained assignments, sufficient for coverage under the supplied signed
maps. They are not claimed to be distinct full group orbits. The certificate's
optional enumeration mode (`--enumerate-near`) reproduces this set. The numerical bound in the first
section also has a direct full-search certificate and does not depend on a
perturbation argument.

With fixed feasible vectors, the reuse bound gives a linear-programming search:
normalize both branches of the maximum to at most one, preserve the required
symmetries, and maximize the vector objective. Absolute values admit the usual
linear epigraph formulation. After numerical optimization, rationalize the
candidate and evaluate both branches and the numerator exactly. No assertion
that the numerical LP solution is optimal is needed.

## Orders five and six

```{prf:remark} Orders five and six
:label: rem-grothendieck-lower-bounds-orders-five-six

Let $M_5$ be the $80\times269$ matrix of @marton2026exact, credited there to Sébastien
Designolle. New rational vectors in $\mathbb R^5$ have value
$q_5=1379089182810903048332452323838491520594/10^{30}$ on $M_5$. If
$C(M_5)\le919782264$, the classical value computed in @marton2026exact (Table 4), then
$K_G(5),K_G(6)>1.49936483533988$.
```

We do not recompute the classical value: @marton2026exact obtained it with their
branch-and-bound program in about 4.6 days on 64 cores. The new part is the vectors, with
the matrix unchanged: their value improves the reported $q_5\approx1.3786657706\times10^9$
(ratio $1.498904$) to $1.379089182810903\ldots\times10^9$. Lean checks the vectors and their
value as for order three, and appending a zero coordinate gives the bound for order six.
`Data5.lean` stores $M_5$ in its own row format; written with single spaces and a line
feed after every row it has SHA-256
`ac9545ece717e182693d0b2e704060689040a42dbc42da03434dac2b7c6e3554`, the normalized form of
`Examples/M80x269.txt` in the
[IBB repository at revision `6f17e2f`](https://github.com/istvanmarton/IBB/tree/6f17e2f073ccbe2de9cd0a7d062c25bff59ba844).
The [order-five certificate](certificate-k5/README.txt) replays the vector checks with the
Python standard library and, given a downloaded copy of that file, compares the matrices
entry by entry:

```bash
python docs/grothendieck-lower-bounds/certificate-k5/verify.py [M80x269.txt]
```

Further vector optimization on $M_5$ cannot help much. Write $Q_\infty(M_5)=\sup_d Q_d(M_5)$ and

$$
H=\frac12\begin{pmatrix}0&M_5\\M_5^{\mathsf T}&0\end{pmatrix}.
$$

The order-five certificate contains rational $y\in\mathbb R^{349}$ and
$R\in\mathbb R^{349\times349}$. Put

$$
E=\operatorname{diag}(y)-H-R^{\mathsf T}R,\qquad
\eta=\max_i\sum_j|E_{ij}|.
$$

Since $E$ is symmetric, $E+\eta I\succeq0$. Indeed,
$2|x_ix_j|\le x_i^2+x_j^2$ gives
$|x^{\mathsf T}Ex|\le\eta\|x\|^2$.
Consequently $\operatorname{diag}(y+\eta\mathbf1)-H\succeq0$.
For the Gram matrix $X$ of any unit-vector strategy, $X\succeq0$ and
$X_{ii}=1$, so

$$
\langle H,X\rangle\le\sum_i y_i+349\eta
=\frac{689544591405532440504120517535361}{500000000000000000000000}
=:U.
$$ (eq-grothendieck-lower-bounds-dual)

The checker evaluates every entry of $E$ and the displayed upper bound exactly.
An attaining classical assignment gives $C(M_5)\ge919782264$, hence

$$
\frac{Q_\infty(M_5)}{C(M_5)}
\le\frac{U}{919782264}
=1.499364835340057047466878568\ldots
<1.49936483534006.
$$

This upper bound uses only the attaining assignment for its denominator.
Using the cited equality $C(M_5)=919782264$, the gap to the new lower witness
is less than $1.8\times10^{-13}$. A larger improvement requires changing the
matrix. This bounds the ratio for $M_5$ only; it gives no upper bound on any
$K_G(d)$, whose definition ranges over all matrices.

This ceiling is checked by `certificate-k5/verify_ceiling.py` with exact integer arithmetic;
it is not formalized.

## Limits of the certified constructions

These limits specify what can still be gained while holding particular data fixed.

| Fixed construction | Certified limit | Scope |
| --- | --- | --- |
| 601-row parent and its row allowances | Ratio below $1.44063562996047335677$ | All real displacements within those allowances, including weighted zero-mean splits, in every vector dimension. Relative to the refitted witness, less than $0.000001123$ remains. |
| Comparison-rounding $1202\times321$ witness | At most $1.44063580573554412$ | All real vector dimensions on this fixed matrix. |
| Changed-parent $1202\times321$ matrix | Ratio below $1.44063450712296358157292992$ | Allowing any dimension gains less than $7.21\times10^{-25}$ in the ratio over the exhibited rank-three vectors. |
| The same two-part split family plus any entrywise perturbation of total absolute size $274980$ or less | Ratio below $1.44063563013471443$ | Includes the changed parent. Both sets of vectors may vary in any dimension. |
| Fixed $32768\times32768$ integer harmonic matrix | Ratio below $1.4450306599141$ | All strategies in every vector dimension. |
| Eight harmonic weights with the printed vectors | Ratio below $1.4455194850984$ | All eight real coefficients may change, with the two feature tables and the rank-three strategy fixed. |
| Eight harmonic weights dominated in magnitude by the first | Ratio below $1.4455342011688$ | The two feature tables are fixed. Every vector may change in any dimension. Allowing higher weights up to $1.001$ times the magnitude of the first instead gives a ceiling of $1.4469797354597$. |
| Eleven harmonic weights on the $49152$-setting grids | Ratio below $1.4451078676575$ with the printed vectors | With all vectors free, first-degree dominance gives $1.4454316117514$. The particular printed matrix has unrestricted ceiling $1.4451026363631$. |
| Published 301-row comparison family | Ratio below $1.4397119$ | The displayed directions, the specified perturbation bound, the 24 comparison groups and 128 listed embeddings. Row transports may vary. |
| Matrix used for orders five and six | Ratio below $1.49936483534006$ | All real vector dimensions on this fixed matrix. The Gram certificate and an attaining classical signing suffice. |

```{prf:lemma} A ratio bound under a uniform perturbation
:label: lem-grothendieck-lower-bounds-perturbed-family-ceiling

Suppose $F\ge0$, $0\le B<c\le s$, $q\le Fs+B$ and $D\ge s-B$.
Then $q/D\le(Fc+B)/(c-B)$.
```

```{prf:proof} of [](#lem-grothendieck-lower-bounds-perturbed-family-ceiling)
:nonumber:

First bound $q/D$ by $(Fs+B)/(s-B)$. After clearing positive denominators,
the remaining inequality is $(F+1)B(s-c)\ge0$.
```

For the bounded perturbations, let $F=1.44063562996047335677$ and $B=274980$.
Every allowed two-part split $W$ has $Q_\infty(W)\le F C(W)$ and
$C(W)\ge 2C(M)=C_\circ$. A perturbation $E$ with
$\sum|E_{ij}|\le B$ increases the numerator and decreases the denominator
by at most $B$ each. The function $(Fs+B)/(s-B)$ decreases for $s>B$.
Evaluation at $s=C_\circ$ gives the stated ceiling. It leaves less than
$0.000001124$ above the changed-parent lower witness.

The new complementary estimate also limits the lower endpoints obtainable by
changing the parent again. Keep the displacement table, the exact comparison
averages and the reference cutoff fixed. For the unrounded split $W_*$ a
diagonal dual gives $Q_\infty(W_*)\le q=110978096295051627497/20000$, and
a signing gives $C(W_*)\ge s=19258545315297683349/5000$. Both are checked
by the [same verifier](comparison-rounding/verification.zip).

```{prf:lemma} Ceiling for the comparison-rounding proof
:label: lem-grothendieck-lower-bounds-rounding-ceiling

For $0<a\le s$, $a\le q$, $x\ge0$, $s-x\le c$ and $a+x\le c$,
one has $(q+x)/c\le(2q+s-a)/(s+a)$.
```

```{prf:proof} of [](#lem-grothendieck-lower-bounds-rounding-ceiling)
:nonumber:

Expand $(q-a)(2c-s-a)+(s+a)(c-a-x)\ge0$ and divide by $c(s+a)>0$.
```

Here $x$ bounds $2Q_\infty(H+R)$ and $a$ is the unrounded complementary
constant minus one to allow for integer flooring. The new vector score is
at most $q+x$. The signing and the complementary estimate give the two
lower constraints on the certified classical endpoint $c$. Substitution
bounds every lower endpoint obtainable in this way by $1.44064263929113$.

There is also a lower limit on **upper estimates** obtainable from a uniform
grid comparison. Suppose $0<\lambda\le1$, $e\ge0$, and for every finite game
$Q_{P'}\ge\lambda Q_3-eC$, where $P'$ is the 406-direction hull and
$Q_{P'}$ its two-sided vector optimum. A finite local visibility $w$ then gives
the inferred upper estimate $(w^{-1}+e)/\lambda$. With the published shrunk
visibility, every such estimate is at least $1.448509982409$, or at least
$1.448795607796$ if $e=0$. Even allowing any local visibility on the same
grid, the estimate is at least $1.440659063778$. These figures bound the stated
method. The raw-residual proof uses additional information about $L+E$.

For the test game $M(x,y)=x\cdot y$ on the probability sphere, $C=1/4$ and
$Q_3\ge1/3$. By Frobenius duality its hull score is
$\frac13(\sup_{\|B\|_F^2=3}\mathbb E h_{P'}(Bx))^2$. Finite equal-weight
Gram games approximate these three values. A rational upper bound $H$ on
the squared supremum therefore implies $\lambda-3e/4\le H$.

```{prf:lemma} Floor for a uniform finite-grid comparison
:label: lem-grothendieck-lower-bounds-comparison-floor

For $0<\lambda\le1$, $s\ge4/3$, $H\le1$ and
$\lambda-3e/4\le H$, one has $s+(4/3)(1-H)\le(s+e)/\lambda$.
```

```{prf:proof} of [](#lem-grothendieck-lower-bounds-comparison-floor)
:nonumber:

Use $e\ge4(\lambda-H)/3$ and $(1-\lambda)(s-4H/3)\ge0$, then divide by $\lambda$.
```

For $e=0$ the lower limit is $s/H$. Take $s=w^{-1}$. The finite-strategy
certificate also gives $w^{-1}>1.437360723682$ for every local visibility
of the grid. The [support-defect estimate](#sec-kg-support-defect)
bounds $H$ using the support defect and spherical fourth moments, with outward
rounding on 8192 intervals. The supplement checks the separate finite strategy
at the same $10^{-6}$ tolerance.

(sec-kg-support-defect)=
### Bounding the support defect

Consider arguments that prove, for every real matrix $A$, a uniform comparison
$$
 Q_{P'}(A)\ge\lambda Q_3(A)-e C(A),
 \qquad 0<\lambda\le1,\quad e\ge0,
$$
and then use the finite model to conclude $K_G(3)\le(w^{-1}+e)/\lambda$. With the published shrunk visibility $w_D=v_0/(1+\sqrt{\upsilon})$, every bound obtained in this way from this grid is at least **1.448509982409**. When $e=0$ the floor is **1.448795607796**. These numbers concern the stated method. The proof uses a test game with classical-to-vector ratio $3/4$. The sharper Haar proof above has the additional input $L+E$ from before shrinking the finite visibility.

Take the continuum kernel $A(x,y)=x\cdot y$ on two copies of the uniform probability sphere. Its classical optimum is $1/4$. Indeed $\sup_{|f|\le1}\|\int x f(x)\,d\sigma(x)\|=\mathbb E|x_1|=1/2$. Playing the two unit vectors themselves gives $Q_3(A)\ge1/3$. For the polytope score, Frobenius duality and the identical feasible sets on the two sides give
$$
 Q_{P'}(A)=\frac13\left(\sup_{\|B\|_F^2=3}\mathbb E h_{P'}(Bx)\right)^2.
$$
In detail, the score for two maps is the Frobenius inner product of their matrices $\int p(x)x^\top\,d\sigma(x)$. The maximum is the square of the maximum Frobenius norm. Dualizing that norm allows one to choose a support-maximizing $p(x)$ pointwise. These three tests also follow as limits of finite Gram matrices with equal empirical weights tending weakly to the uniform sphere. The functions $|u\cdot x|$ and $h_{P'}(Bx)$ are jointly continuous in $x$ and their compact parameter sets, so the finite averages converge uniformly in the optimizations.

Put $E=BB^\top-I$ and $S=\|E\|_F$. For $X=\|Bx\|^2$, spherical fourth moments give $\mathbb E X=1$ and $\operatorname{Var}X=2S^2/15$. Therefore
$$
 1-\mathbb E\sqrt X=\frac12\mathbb E\frac{(X-1)^2}{(1+\sqrt X)^2}.
$$
For $S\le1/2$, use $X\le1+S$ in this equation. For $S\ge1/2$, the bound $X\le3$ already gives a uniform deficit of at least $1/[60(1+\sqrt3)^2]$.

Write $g(u)=1-h_{P'}(u)$ and $d'=\mathbb E g$. On the unit sphere, $0\le g\le m=1-\eta+\varepsilon$ and $d'\ge d=1-\alpha-\varepsilon$. Define $T_0=\mathbb E[g(u)uu^\top]/d'$. Its eigenvalues sum to one. For each unit vector $v$, $|v\cdot u|$ is uniform on $[0,1]$. At a fixed mean $d'$, the smallest possible weighted average of $|v\cdot u|^2$ assigns weight $m$ to the initial interval of length $d'/m$. The largest assigns it to the final interval of the same length. With $p=d/m$ this gives
$$
 p^2/3\le v^\top T_0v\le1-p+p^2/3.
$$
The certified geometry places these eigenvalues in $[1/20,2/3]$. The extreme triples with this restriction and sum one are the permutations of $(2/3,17/60,1/20)$. Thus $\|T_0-I/3\|_F\le9/20$.

For $S\le1/2$, set $A=I+E$ and $D_0=A^{-1}$. The image direction $u=Bx/\|Bx\|$, weighted by $\|Bx\|$, has density $1/(|\det B|(u^\top D_0u)^2)$ relative to the uniform sphere. This follows by the solid-angle change of variables under a linear map. Since $|\det B|\le1$, Jensen’s inequality under the probability density $g/d'$ bounds the integrated support defect from below by $d/(\operatorname{tr}(T_0D_0))^2$. The identity $D_0=I-E+E^2(I+E)^{-1}$ and $\operatorname{tr}E=0$ give
$$
 \operatorname{tr}(T_0D_0)\le1+(9/20)S+\frac{2S^2}{3(1-S)}.
$$
Here the trace of the last positive semidefinite term is bounded using $\|T_0\|_{\rm op}\le2/3$. Altogether,
$$
 1-\mathbb E h_{P'}(Bx)\ge
 \frac{S^2}{15(1+\sqrt{1+S})^2}
 +\frac{d}{[1+(9/20)S+2S^2/(3(1-S))]^2}
 \qquad(0\le S\le1/2).
$$
The checker uses the upper endpoint of Omar’s interval for $\alpha$. On each of 8192 subintervals of $[0,1/2]$ it gives a rational lower bound on this expression. Let $L$ be the minimum of these bounds and the bound derived for $S\ge1/2$, and put $H=(1-L)^2$. The continuum test game forces $\lambda-3e/4\le H$. For $w^{-1}>4/3$ and $\lambda\le1$, the inferred upper bound is at least $w^{-1}+(4/3)(1-H)$. With $e=0$ it is at least $w^{-1}/H$. This proves the two numerical floors above.

### An eight-coefficient spherical-harmonic family

Take the two integer feature tables $H,G$ in the [matrix and verification
code](rotation-residual/zonal-matrix.zip). Each has 32,768 rows and 136
columns, grouped by the odd harmonic degrees $\ell=1,3,\ldots,15$.
Write $H_\ell,G_\ell$ for the blocks and set
$Z(k)=\sum_\ell k_\ell H_\ell G_\ell^{\mathsf T}$. The archive gives an
integer choice of $k$, rank-three ball strategies $X,Y$, and a pair of signs.
The respective exact vector and sign scores are

$$
q=\frac{144115160859272941265049507803571590727}{12500000000000},
\qquad s=7978532923620396052610807.
$$

Both players' signs are exact best responses to each other. The quotient
$q/s=1.4450291775584047\ldots$ compares the two exhibited strategies.
Proving $K_G(3)>1.445$ with these vectors would require
$C(Z(k))<q/1.445$, only $20.193$ parts per million above $s$.
The global classical maximum of this matrix is open.

```{prf:lemma} A signed mixture of attained scores
:label: lem-grothendieck-lower-bounds-sign-mixture

For a finite family of real weights $w_t$ and scores $|e_t|\le C$,
$|\sum_t w_t e_t|\le C\sum_t |w_t|$.
```

```{prf:proof} of [](#lem-grothendieck-lower-bounds-sign-mixture)
:nonumber:

Apply the triangle inequality and bound each summand by $C|w_t|$.
```

For each degree let $q_\ell$ be the score of $X,Y$ on $H_\ell G_\ell^{\mathsf T}$.
For eight further explicit sign pairs let $e_{t\ell}$ be their scores on the
same block. An exact linear solve gives $q_\ell=\sum_t w_t e_{t\ell}$ for all
eight degrees and $L=\sum_t|w_t|<1.4455194850984$. Thus these fixed vectors
have score at most $L C(Z(k))$ for every real choice of the eight coefficients.

There is also a ceiling when the vectors vary in any dimension. Let $p_i>0$
be the archived integer quadrature weights, $A=\sum_i 1/p_i$, and
$D_k$ the block diagonal matrix with entries $|k_\ell|$. Weighted
Cauchy–Schwarz bounds the unrestricted score by

$$
Q_\infty(Z(k))\le A\sqrt{B_H(k)B_G(k)},\qquad
B_H(k)=\lambda_{\max}\!\left(D_k^{1/2} H^{\mathsf T}
  \operatorname{diag}(p) H D_k^{1/2}\right),
$$

with the analogous $B_G(k)$. Indeed, if $U$ is the matrix of Alice's unit
vectors, then $\|D_k^{1/2}H^{\mathsf T}U\|_F^2\le B_H(k)A$. Apply the same
estimate on Bob's side and take the Frobenius inner product. The verifier
upper-bounds these eigenvalues by integer row sums after a positive diagonal
scaling. For the printed integer $k$ this yields
$Q_\infty(Z(k))/s<1.4450306599141$.

For a nonzero game with $|k_\ell|\le t|k_1|$ at every higher degree and $t\ge1$, normalize
$k_1=1$ by rescaling and, if necessary, changing sign. The all-ones diagonal
gives $B_H(k)\le tB_H(\mathbf1)$ and the analogous bound for $G$.
The fixed strategy has score at least
$q_1-t\sum_{\ell>1}|q_\ell|>0$ for the two values of $t$ below.
Dividing by $L$ bounds the classical maximum from below. Together these
inequalities give $Q_\infty(Z(k))/C(Z(k))<1.4455342011688$ for $t=1$
and $<1.4469797354597$ for $t=1.001$. Both conclusions allow every vector on
both sides to change. Reaching the reported $1.44705$ on these same grids
therefore requires leaving even the latter coefficient range.

To reproduce the two exhibited scores and all these ceilings, extract the
[matrix archive](rotation-residual/zonal-matrix.zip) and run the command
below with Python 3.11 or later and NumPy.

```bash
python3 -B verify.py
```

### A 49,152-setting matrix with eleven harmonic degrees

On a second pair of grids take the odd degrees
$1,3,5,7,9,11,13,15,17,21,25$. A fixed-point recurrence reconstructs both
$49152\times265$ integer tables from the printed three-component coordinates.
The [matrix, strategies and verifier](rotation-residual/eleven-degrees.zip)
give the exact vector score $q'$ and an attained classical score $s'$,

$$
q'=\frac{81064770916460246414758987052063494053}{3125000000000},
\qquad s'=17950791945408718420227504.
$$

Here $q'/s'=1.44510207528209\ldots$. The signing is an exact best response
for each party with the other fixed. It was found while testing 1,252
transfers from the collaborator's 181-direction grid. A proof of
$K_G(3)>1.445$ from these vectors would require showing
$C(Z)<q'/1.445$, which allows a further $70.641$ parts per million above
$s'$. That classical upper bound remains open.

The fixed matrix has $Q_\infty(Z)/C(Z)<1.4451026363631$. An exact
eleven-sign-pair decomposition gives a ceiling of $1.4451078676575$ for the
displayed vectors across all eleven real coefficients. For arbitrary vectors
and dimensions the ceiling is $1.4454316117514$ when the first coefficient
dominates in magnitude, and $1.4461543275573$ when the others may be up to
$1.0005$ times its magnitude. These limits apply to these two integer feature
tables.

For the last two estimates put $d=49152\cdot32768^2$ and
$T=H^{\mathsf T}H-dI$. Then
$\lambda_{\max}(H^{\mathsf T}H)\le d+\|T^4\|_\infty^{1/4}$, where the
matrix infinity norm is the maximum absolute row sum. The integer verifier
uses the same estimate for $G$ and applies the sign-mixture argument above.
Extract the [eleven-degree archive](rotation-residual/eleven-degrees.zip)
and run `python3 -B verify.py` with NumPy to regenerate the matrices, both
scores and all four ceilings.

### Classical upper certificate for the 49,152-setting matrix

For the displayed rank-three payoff $q$, averaging two finite Bell inequalities over rotations gives

$$
C(Z)\le19187072374859300833198981,\qquad
1.35198982869618 < q/C(Z)\le1.44510207528210 .
$$

The upper endpoint uses the attained signing. Improving the global lower bound
with $q$ would require $C(Z)\le18006459351770296113962120$.
One auxiliary inequality comes from an $81\times126$ integer game supplied by
the KG3 collaborator and the other from CHSH. We smooth the two sign arrays by
the odd part of a nonnegative spherical kernel of degree 60. The auxiliary
classical optima bound their rotation averages. A weighted Gram estimate
controls the remaining harmonic coefficients.

```{prf:lemma} Ceiling for a comparison with an additive residual
:label: lem-grothendieck-lower-bounds-transfer-ceiling

Suppose $R\ge1$, $r,q\ge0$, $D>0$, $1\le Rt+r$ and $t+r\le D$.
Then $q/D\le qR$.
```

```{prf:proof} of [](#lem-grothendieck-lower-bounds-transfer-ceiling)
:nonumber:

Since $(R-1)r\ge0$, one has $1\le R(t+r)\le RD$. Multiply by $q/D$.
```

For the two rectangular pilots of width 126 with 46 or 81 rows, and for
CHSH, the degree-one coefficient bounds $1$ by $Rt+r$. Here $t$ is the sum
of the absolute comparison weights and $r$ bounds the residual coefficient in
degree one. The normalized classical-score estimate is at least $t+r$ because
the degree-one Gram block on each grid has trace three. The lemma gives a
ceiling of $1.42945469210879$ for lower bounds on the displayed strategy
obtained by this comparison with the printed kernel. Allowing arbitrary
integral-one nonnegative smoothing kernels gives $1.43781783662094$.

| Auxiliary matrix | Attained classical score | Upper bound on $Q_\infty/C$ |
| --- | ---: | ---: |
| $46\times126$ | $14335373469542$ | $1.4331142778866606$ |
| $81\times126$ | $19824502844868$ | $1.4378182335000169$ |
| $96\times126$ | $22873104234556$ | $1.4385487764580394$ |
| $96\times321$ | $54658265666428$ | $1.4399184424388734$ |
| $106\times321$ | $63355344236078$ | $1.4404189814772760$ |

The same comparison using any of the five matrices and any normalized
nonnegative kernels has ceiling $1.44041858388032$. In general, write
$\bar q=q/(49152^2\,32768^2\,10^7)<1$. Each auxiliary degree-one coefficient
$\mu_1$ is itself a rank-three Bell payoff divided by a certified classical
upper bound. Applying the lemma with $R=\max(1,\max_j|\mu_{1j}|)$ bounds the
returned lower endpoint by $\bar qR$, since a normalized nonnegative kernel
has $|h_1|\le1$. Thus an auxiliary witness must already exceed any global
record above one that this comparison could certify. For the printed kernel
the bound improves to $\bar q\max(1,h_1^2\max_j|\mu_{1j}|)$. Using the
global upper bound in this entry gives a ceiling of $1.4418238380752$ with
that kernel for any choice of auxiliary Bell games.

Each upper bound uses an attained signing and a rational diagonal semidefinite
certificate. A second run of the collaborator's search reproduced the first two
classical maxima. Polished rank-three witnesses on those two matrices attain
ratios above $1.4331142778863510$ and $1.4378182334997096$.
The collaborator’s subsequent $106\times721$ matrix also has fixed-game ratio at most $1.4405675196369573$ in every dimension, using an attained signing of $135335284854664$ and a diagonal Gram certificate. The data are in the [rectangular certificate](comparison-rounding/rectangular.zip).

The [rectangular and full-matrix archive](rotation-residual/classical-comparison.zip)
contains the proof, input matrices, solver and all verifiers. Extract it and
run `python3 -B replay.py --threads 4` with NumPy, Rust and GNU g++ with
libquadmath. Lean checks the scalar comparison lemma. The archive checks the
matrix inequalities and the harmonic estimates.

## Relation to earlier bounds and matrix construction

@designolle2026better develops finite-order Grothendieck witnesses using
Frank–Wolfe methods and records the order-three lower bound $1.43670$.
Its upper bound for the dimension-restricted ratio $K_G(3\mapsto2)$ compares
three-dimensional vector strategies with planar ones. The published local-model
bound for $K_G(3)$ is due to @designolle2023improved.
More recently, @marton2026exact reports the lower bound $1.438746$ from an
$81\times321$ example. The latter paper credits Sébastien Designolle for that
matrix and for the order-five matrix used here. Its order-five lower bound is
$1.498904$, which also applies to order six by monotonicity. The present
witnesses improve these lower bounds. The rotation argument strengthens the
published local-model estimate for order three.

| Order | Previously reported ratio | New rigorous lower bound |
| --- | --- | --- |
| $3$ | $\approx1.438746$ | $>1.44434386422$ |
| $5$ | $\approx1.498904$ | $>1.49936483533988$ |
| $6$ | $\approx1.498904$, by monotonicity | $>1.49936483533988$ |

The previous ratios are quoted to the precision reported in @marton2026exact.
The new strict inequalities are obtained by exact rational comparison.

The starting data for the earlier 81-row order-three witness are `Examples/M81x321.txt` from the
[IBB repository at revision `6f17e2f`](https://github.com/istvanmarton/IBB/tree/6f17e2f073ccbe2de9cd0a7d062c25bff59ba844).
The 81-row witness was found by symmetrizing with signed icosahedral actions,
optimizing the invariant coefficients and three-dimensional vector strategy,
and rounding to integers while preserving the signed symmetries. Numerical
optimization supplies the candidate. The final integer matrix and rational
vectors, rather than numerical optimality or the optimization trajectory,
are the witnesses used in the proof.

For order five, the matrix is `Examples/M80x269.txt` at the same repository
revision. It is used without modification. Its published classical upper-bound
computation remains a cited input to this result.

(kg3-formal-scope)=
## Formal scope

For [dyadic rotations](dyadic-rotations.md), `DyadicRotations.lean` proves
the chain of high means, the secant bound, the shared energy inequality,
the coarse comparison, the scalar endpoint and both lower-bound transfers.
`DyadicMoment.lean` proves the [first harmonic estimate](dyadic-rotations.md#lem-grothendieck-lower-bounds-dyadic-first-moment)
from the even moments through degree 138. Exactness for the quadrature rule,
the remaining analytic estimates, the matrix construction and both exhaustive
searches are external to Lean.

For [four rotations](four-rotations.md), `FourRotations.lean` proves
the diagonal dominance inequality on signs, the energy comparison for short arcs,
the score comparison outside
the retained list, the general price test, the four-way split, the
normalization and endpoint inequalities, and two conditional transfers
to strict lower bounds. The harmonic analysis, construction of the
finite matrices and large enumerations are external to Lean.

For [paired rotations](paired-rotations.md), `PairedRotations.lean` proves
the companion signing lemma, the scalar estimate on $M$ and the two
implications from classical and vector score bounds. The spherical
analysis, the quadrature construction, the numerical enclosures and the
exhaustive search are external to Lean. The [profile-dependent upper
bound](profile-latitudes.md) and its two degree-13 ceilings also use
external proofs and computation.

For the [logarithmic threshold](logarithmic-threshold.md), `LogThreshold.lean`
proves the numerical margin over $1/\ln 2$, the cyclic prefix lemma, the
inequality for eliminating prefixes, and the final implications for the
classical and vector scores. The last statements take the spherical estimates
and finite-grid bounds as hypotheses. The companion page derives them using
the polygon inequalities, the rotation argument and the external integer
search. Lean does not run that search or formalize the spherical integrals.

For the earlier order-three witnesses the Lean lower-bound theorems take the
classical upper bound for the explicit matrix as their single hypothesis. The data are in `Data3.lean`, `Data3Split.lean`,
`Data3Orbit.lean`, `Data3Charged.lean`, `Data3ChangedParent.lean` and `Data3Rounding.lean`. For the 301-row and 1202-row witnesses the
hypothesis ranges over Bob signings, as in the exhaustive computations. For the original 1202-row
witness it is stated for the row maxima $2\sum_i\max(|M_ib|,|V_ib|)$. Lean proves the
row-score identity and the tangent inequality $\sqrt{(A-t)B}\le U-tB/(2U)$.
The external certificate uses that inequality to establish the complementary bound.
Lean proves the change of signing
convention and the one-norm transport inequality. For orders five and six the hypothesis is the bound
cited from @marton2026exact for the matrix of `Data5.lean`. Lean checks by computation
(`native_decide`, declared in the manifest) that every vector lies in the unit ball, that
the value is the stated rational number, and that the signs attain the classical values.
It proves the passage to unit vectors, the passage from order five to six, the
perturbation lemma and the certificate-reuse theorem. The exhaustive classical computations
for order three use Python and C++. An independent Rust program also recomputed the
high-region maxima of the original 601-row parent, its 1202-row split and the intermediate refit. The changed-parent exhaustive scan is checked by C++ and exact integer arithmetic. For order five the classical bound comes from
@marton2026exact. For the upper bound, Lean proves the averaging lemma and derives the uniform
numerical ratio from the finite-model score bound, the mixed moments and the two
deviation bounds. The written spherical argument supplies the latter geometric
inputs. The Python checker verifies the radius and visibility against the published
supplement. The finite local model is a cited input, and the fixed-matrix ceilings
are checked separately by exact arithmetic. For the raw-residual upper bound Lean proves the final scalar implication from the two averaged score estimates. It also proves the algebraic comparison-floor lemma. The sphere integrals, the proof of the two score estimates, the refitted lower witness and the numerical family limits are supplied by the written arguments and external verifiers.

```{literalinclude} ../../lean/Lemmata/GrothendieckLowerBounds/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/grothendieck-lower-bounds.md
```

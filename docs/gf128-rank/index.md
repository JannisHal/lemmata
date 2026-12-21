---
title: Bilinear Complexity of GF(2^7) Multiplication Is 21
---

```{include} ../_generated/provenance/gf128-rank.md
```

Multiplication in $\mathrm{GF}(2^7)$ can be carried out as binary polynomial multiplication modulo the irreducible polynomial $t^7+t+1$. Write $a(t)=\sum_{j=0}^6 a_jt^j$ and $b(t)=\sum_{j=0}^6 b_jt^j$. The output is $c(t)=a(t)b(t)\bmod (t^7+t+1)$.

The corresponding $7\times7\times7$ tensor $T_{ijk}$ gives the output coefficients by $c_k=\sum_{i,j=0}^6 T_{ijk}a_i b_j$. The bilinear complexity $\mu_2(n)$ is the rank over $\mathrm{GF}(2)$ of the multiplication tensor of $\mathrm{GF}(2^n)$. Thus $\mu_2(7)$ is the least $r$ in a CP decomposition $T_{ijk}=\sum_{q=1}^r U_{qi}V_{qj}W_{qk}$.

::::{prf:theorem}
:label: thm-gf128-rank

The bilinear complexity of multiplication in $\mathrm{GF}(2^7)$ is $\mu_2(7)=21$.

::::

A symmetric decomposition is given by

$$
\begin{equation*}
U=V=\begin{pmatrix}
0&0&0&0&0&0&1 \\
0&0&1&0&1&1&1 \\
0&0&1&1&0&0&1 \\
0&0&1&1&0&1&0 \\
0&0&1&1&1&0&0 \\
0&0&1&1&1&0&1 \\
0&1&0&0&0&0&1 \\
0&1&0&0&0&1&0 \\
0&1&0&1&1&1&0 \\
1&0&0&0&0&0&0 \\
1&0&0&1&0&0&0 \\
1&0&0&1&1&1&0 \\
1&0&1&1&0&1&1 \\
1&1&0&0&1&0&1 \\
1&1&0&0&1&1&1 \\
1&1&0&1&0&1&0 \\
1&1&0&1&1&0&1 \\
1&1&1&0&0&0&1 \\
1&1&1&0&1&0&0 \\
1&1&1&1&1&0&1 \\
1&1&1&1&1&1&1
\end{pmatrix},\quad
W=\begin{pmatrix}
1&1&1&1&1&0&1 \\
1&0&0&1&0&0&1 \\
1&1&1&1&0&1&0 \\
0&0&0&1&1&1&0 \\
0&0&1&1&1&0&0 \\
0&1&1&0&1&0&1 \\
1&1&1&1&0&0&1 \\
0&0&1&1&1&0&1 \\
1&0&1&0&1&0&0 \\
0&1&1&1&0&0&0 \\
0&0&1&0&0&1&0 \\
1&0&1&0&0&1&0 \\
0&0&1&1&0&0&0 \\
1&0&1&0&1&1&1 \\
1&1&0&1&0&0&0 \\
0&0&1&1&1&1&1 \\
0&0&0&1&0&0&0 \\
1&1&0&1&0&0&1 \\
0&1&0&0&1&1&0 \\
1&1&1&1&0&0&0 \\
0&1&1&1&1&1&1
\end{pmatrix}.
\end{equation*}
$$

## Previous bounds

Degree seven was the smallest $n$ for which $\mu_2(n)$ was unknown. The previous bounds were $18\le\mu_2(7)\le22$ [@dumas2026semifields, Table 1]. @montgomery2005karatsuba gave a 22-product formula for multiplying binary polynomials with seven coefficients, and @fan2007karatsuba obtained the same count by Chinese remainder interpolation. Reducing the output modulo an irreducible polynomial of degree seven gives a field multiplication formula with the same bound. The upper bound for the field is recorded by @cenk2010multiplication, Table 1, and @ballet2021tensor, Table 2, and appears in work on symmetric decompositions and quantum circuits [@cotardo2026symmetric, Table 1; @khoruzhii2026nonclifford, Tables 2–3].

:::{table} Lower bounds (LB) and upper bounds (UB) on the bilinear complexity $\mu_2(n)$ of multiplication in $\mathrm{GF}(2^n)$. Asterisks mark bounds proved here.
:label: tab-gf128-previous-bounds

| $n$ | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| LB | [3](#gf128-table-lb2) | [6](#gf128-table-lb3) | [9](#gf128-table-lb4) | [13](#gf128-table-lb5) | [15](#gf128-table-lb6) | [21\*](#thm-gf128-rank) | [24](#gf128-table-lb8) | [26](#gf128-table-lb9) | [28](#gf128-table-lb10) | [31](#gf128-table-lb11) | [34](#gf128-table-lb12) |
| UB | [3](#gf128-table-ub2) | [6](#gf128-table-ub3) | [9](#gf128-table-ub4) | [13](#gf128-table-ub5) | [15](#gf128-table-ub6) | [21\*](#thm-gf128-rank) | [24](#gf128-table-ub8) | [30](#gf128-table-ub9) | [33](#gf128-table-ub10) | [39](#gf128-table-ub11) | [42](#gf128-table-ub12) |

:::

:::{admonition} Sources and bounds
:class: dropdown gf128-bound-sources

n = 2, LB

(gf128-table-lb2)=
The bound of @griesmer1960bound for a binary code of dimension and distance two gives three.

n = 2, UB

(gf128-table-ub2)=
Karatsuba's three products for two-term polynomials, followed by reduction [@karatsuba1962multiplication].

n = 3, LB

(gf128-table-lb3)=
The bound of @griesmer1960bound for a binary code of dimension and distance three gives six.

n = 3, UB

(gf128-table-ub3)=
@montgomery2005karatsuba, Section 2.1, gives six products for quadratic polynomials.

n = 4, LB

(gf128-table-lb4)=
Example 3.2 of @chudnovsky1987algebraic excludes rank eight using binary codes.

n = 4, UB

(gf128-table-ub4)=
Two quadratic extensions give $3\cdot3$ products [@chudnovsky1987algebraic, Example 3.2].

n = 5, LB

(gf128-table-lb5)=
@fontaine1959group exclude a binary $[12,5,5]$ code, as recorded in [Grassl's code table](https://www.codetables.de/BKLC/BKLC.php?q=2&n=12&k=5).

n = 5, UB

(gf128-table-ub5)=
@montgomery2005karatsuba, Section 3.3, gives 13 products for five-term polynomials.

n = 6, LB

(gf128-table-lb6)=
Example 3.3 of @chudnovsky1987algebraic uses the nonexistence of a binary $[14,6,6]$ code.

n = 6, UB

(gf128-table-ub6)=
Five products in $\mathrm{GF}(2^2)$ cost $5\cdot3$ binary products [@chudnovsky1987algebraic, Example 3.3].

n = 8, LB

(gf128-table-lb8)=
The [proof and verification code](https://khoruzhii.com/finite-problems#rank-heading) establish the lower bound of 24.

n = 8, UB

(gf128-table-ub8)=
Eight products in $\mathrm{GF}(2^2)$ cost $8\cdot3$ binary products [@rambaud2015finding, Table 2].

n = 9, LB

(gf128-table-lb9)=
Shortening a binary $[25,9,9]$ code and adding a parity bit would give a $[25,8,10]$ code, excluded by @ytrehus1990binary.

n = 9, UB

(gf128-table-ub9)=
Table 2 of @rambaud2015finding credits the Chinese remainder construction of @cenk2009improved.

n = 10, LB

(gf128-table-lb10)=
Shortening a binary $[27,10,10]$ code twice would give a $[25,8,10]$ code, excluded by @ytrehus1990binary.

n = 10, UB

(gf128-table-ub10)=
Eleven products in $\mathrm{GF}(2^2)$ cost $11\cdot3$ binary products [@rambaud2015finding, Table 2].

n = 11, LB

(gf128-table-lb11)=
Brouwer's residual code bound, recorded by [Grassl](https://www.codetables.de/BKLC/BKLC.php?q=2&n=30&k=11), excludes a binary $[30,11,11]$ code.

n = 11, UB

(gf128-table-ub11)=
The Chinese remainder bound of @cenk2009improved for the full eleven-term product, followed by reduction.

n = 12, LB

(gf128-table-lb12)=
Jaffe excludes a binary $[33,12,12]$ code, as recorded by [Grassl](https://www.codetables.de/BKLC/BKLC.php?q=2&n=33&k=12).

n = 12, UB

(gf128-table-ub12)=
Seven products in $\mathrm{GF}(2^3)$ cost $7\cdot6$ binary products [@cenk2010multiplication, Table 1, method (iii)].

:::

## Upper bound

The seven output coefficients $c_k$ are symmetric bilinear forms in the input coefficients. Their matrices span a seven-dimensional subspace $S$ of the 28-dimensional space of symmetric $7\times7$ matrices. A symmetric product contributes a matrix of the form $uu^{\mathrm T}$ on the input side. The output coefficients can be found once the chosen matrices span $S$, a viewpoint also used by @cotardo2026symmetric.

We search in the quotient by $S$, which has dimension 21. The exhaustive search of @barbulescu2012optimal also works modulo the slice space. A 14-dimensional subspace of the quotient specifies a 21-dimensional space upstairs and thereby determines which of the 127 nonzero matrices $uu^{\mathrm T}$ can be used. Starting from the 22-product construction, we vary the quotient subspace to increase the dimension of $S$ spanned by the available matrices. When their span contains $S$, a basis gives at most 21 products, and expressing the output slices in that basis gives the output coefficients. A [C++ implementation](https://github.com/ZIB-IOL/lemmata/blob/main/docs/gf128-rank/gf128-ub21.cpp) reproduces the search.

## Lower bound

For a nonzero first input $a$, multiplication $M_a\colon b\mapsto ab$ is invertible. Consequently, the first-input evaluations of any decomposition form a binary linear code of dimension seven and minimum distance at least seven. The previous lower bound of 18 follows since a binary linear $[17,7]$ code has minimum distance at most six [@grassl2007codetables]. If the rank were at most 20, the seven-dimensional space $V$ of multiplication operators $M_a$ could be embedded in a 20-dimensional span with a basis of rank-one matrices. Padding with independent rank-one matrices allows one argument to cover all lengths at most 20.

On a three-dimensional input subspace, each surviving term is active at four of the seven nonzero inputs. The seven slices have rank seven, so at least 13 terms survive. A finite check excludes the extension of every 13-term restriction to a full decomposition. A local argument on the evaluation code then gives a 14-term restriction whose nonzero linear forms have multiplicities $(1,1,2,2,2,3,3)$ or $(2,2,2,2,2,2,2)$, up to order.

Let $U$ be the span of the 14 matrices in such a restriction. The earlier exclusion gives $\dim(U\cap V)=3$. The six remaining matrices therefore project into a two-dimensional space modulo $U+V$. There are only three nonzero directions in this quotient plane. Zero projections and repeated directions impose relations involving at most two of the six matrices. An exhaustive calculation enumerates the two surviving types of restriction and rules out the required extensions by testing these relations. This gives $\mu_2(7)\ge21$.

Alongside the Lean formalization, we provide a [detailed write-up (.md)](https://github.com/ZIB-IOL/lemmata/blob/main/docs/gf128-rank/gf128-lb21.md) and a [C++ verifier](https://github.com/ZIB-IOL/lemmata/blob/main/docs/gf128-rank/gf128-lb21.cpp) for the finite checks. Together they give a self-contained proof of the lower bound.

## Circuits

We applied the parity-routing approach of @khoruzhii2026nonclifford to a rank-21 decomposition and refined the gate sequence with local circuit rewrites. The resulting [**reversible circuit**](https://github.com/ZIB-IOL/lemmata/blob/main/docs/gf128-rank/gf128-toffoli-cnot.qc) (.qc) implements $(a,b,c)\mapsto(a,b,c+ab)$ without ancillas, using 21 Toffoli and 82 CNOT gates (treating SWAP gates as free).

```{figure} ./gf128-toffoli-cnot.svg
:name: fig-gf128-toffoli-cnot
:alt: Reversible multiplication accumulator over GF(2^7)

Reversible multiplication accumulator over GF(2^7). Blue shading marks Toffoli gates.
```

We also optimized the input linear forms and the output recombination in a rank-21 decomposition by sharing intermediate XORs. The resulting [**XOR–AND straight-line program**](https://github.com/ZIB-IOL/lemmata/blob/main/docs/gf128-rank/gf128-and-xor.slp) (.slp) computes $ab$ using 21 AND and 71 XOR gates.

The known upper bound for the full product of two seven-term binary polynomials is 22 [@montgomery2005karatsuba; @fan2007karatsuba]. @chen2025flipgraphs obtained the same count by flip-graph search. Since reduction modulo $t^7+t+1$ is linear, [](#thm-gf128-rank) gives a lower bound of 21, improving the bound of 19 in @wang2026automated, Theorem 2. It remains open whether the full product has rank 21 or 22.

Extending these methods gives $\mu_2(8)=24$, $\mu_3(6)=15$, and $\mu_3(7)=18$. The proofs and decompositions can be found [here](https://khoruzhii.com/finite-problems#rank-heading).

```{include} ../_generated/verification/gf128-rank.md
```

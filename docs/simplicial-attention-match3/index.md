---
title: Rotation-invariant 2-simplicial attention and Match3 expressivity
---

```{include} ../_generated/provenance/simplicial-attention-match3.md
```

This entry formalizes the determinant-based $2$-simplicial attention theory of @roy2025fast
(Section 5 and Theorem 1 in Appendix A) and extends the analysis to the $\cos/\sin$-gated
matrix-trace trilinear form and learnable attention sinks.

## Determinant trilinear form and $SO(3)$ invariance

Let $\langle a, b, c \rangle = \sum_{l=1}^d a_l b_l c_l$ be the elementwise trilinear form and
$\hat{f}_3(a, b, c) = \det([a; b; c])$ be the $3 \times 3$ determinant trilinear form for
$a, b, c \in \mathbb{R}^3$.

```{prf:lemma} Sarrus' rule
:label: thm-simplicial-attention-match3-sarrus

For all $a, b, c \in \mathbb{R}^3$,

$$
\hat{f}_3(a, b, c) = \langle a, (b_2, b_3, b_1), (c_3, c_1, c_2) \rangle
  - \langle a, (b_3, b_1, b_2), (c_2, c_3, c_1) \rangle.
$$
```

```{prf:proof} of [](#thm-simplicial-attention-match3-sarrus)
:nonumber:

Direct expansion of the $3 \times 3$ determinant.
```

```{prf:lemma} $SO(3)$ rotation invariance of the determinant form
:label: thm-simplicial-attention-match3-det-rotinv

For every $R \in \mathbb{R}^{3 \times 3}$ with $\det(R) = 1$ (in particular every $R \in SO(3)$)
and all $a, b, c \in \mathbb{R}^3$, $\hat{f}_3(Ra, Rb, Rc) = \hat{f}_3(a, b, c)$.
```

```{prf:proof} of [](#thm-simplicial-attention-match3-det-rotinv)
:nonumber:

The row matrix $[Ra; Rb; Rc]$ equals $[a; b; c] R^\top$, so
$\det([Ra; Rb; Rc]) = \det([a; b; c]) \det(R^\top) = \det([a; b; c])$.
```

```{prf:lemma} Non-invariance of the elementwise trilinear form
:label: thm-simplicial-attention-match3-simple-not-rotinv

There exist $R \in SO(3)$ ($R^\top R = I$ and $\det(R) = 1$) and $a, b, c \in \mathbb{R}^3$ such
that $\langle Ra, Rb, Rc \rangle \neq \langle a, b, c \rangle$.
```

```{prf:proof} of [](#thm-simplicial-attention-match3-simple-not-rotinv)
:nonumber:

Take a $90^\circ$ rotation around the third axis and $a = b = c = (0, 1, 0)$; then
$Ra = (-1, 0, 0)$, giving $\langle Ra, Ra, Ra \rangle = -1 \neq 1 = \langle a, a, a \rangle$.
```

## $\mathsf{Match3}$ expressivity of determinant attention

For angles $\theta_1, \theta_2, \theta_3 \in \mathbb{R}$, define the $3 \times 3$ matrices

$$
M_1(\theta_1, \theta_2, \theta_3) =
\begin{pmatrix}
\cos\theta_1 & \sin\theta_1 & 0 \\
\sin\theta_2 & \cos\theta_2 & 0 \\
0 & 0 & \cos\theta_3
\end{pmatrix},
\qquad
-M_2(\theta_1, \theta_2, \theta_3) =
\begin{pmatrix}
-\sin\theta_1 & \cos\theta_1 & 0 \\
-\sin\theta_2 & -\cos\theta_2 & 0 \\
0 & 0 & -\sin\theta_3
\end{pmatrix}.
$$

```{prf:lemma} Sum-of-determinants trigonometric identity
:label: thm-simplicial-attention-match3-cos-det

For all $\theta_1, \theta_2, \theta_3 \in \mathbb{R}$,
$\cos(\theta_1 + \theta_2 + \theta_3) = \det(M_1(\theta_1, \theta_2, \theta_3)) + \det(-M_2(\theta_1, \theta_2, \theta_3))$.
```

```{prf:proof} of [](#thm-simplicial-attention-match3-cos-det)
:nonumber:

Expanding the two $3 \times 3$ determinants gives
$\cos(\theta_1 + \theta_2)\cos\theta_3 - \sin(\theta_1 + \theta_2)\sin\theta_3 = \cos(\theta_1 + \theta_2 + \theta_3)$.
```

```{prf:theorem} Determinant 2-simplicial attention computes $\mathsf{Match3}$
:label: thm-simplicial-attention-match3-det-match3

For all $N \ge 1$ and $M \ge 1$, there exists a scale $c \in \mathbb{R}$ such that for every
sequence $x \in \mathbb{Z}^N$ and every index $i$, the single-head softmax output $z_i$ with
regular logits $A_{i, j_1, j_2} = c\bigl(\det(M_1) + \det(-M_2)\bigr)$ at
$\theta_k = 2\pi x_k / M$ (value $1$) and a blank slot of logit $c$ (value $0$) satisfies

$$
z_i \ge \tfrac{1}{2} \iff \exists j_1, j_2 \in \{1, \dots, N\},\; M \mid (x_i + x_{j_1} + x_{j_2}).
$$
```

```{prf:proof} of [](#thm-simplicial-attention-match3-det-match3)
:nonumber:

By [](#thm-simplicial-attention-match3-cos-det),
$A_{i, j_1, j_2} = c \cos(2\pi (x_i + x_{j_1} + x_{j_2}) / M)$.
For $M = 1$, $c = 0$ suffices since every triple matches and $N^2 / (N^2 + 1) \ge 1/2$.
For $M \ge 2$, let $\delta = 1 - \cos(2\pi / M) > 0$ and set $c = (\ln(N^2) + 1) / \delta$.
If a matching pair exists, its unnormalized weight is $e^c$, so the regular sum $Z$ satisfies
$Z \ge e^c$ and $Z / (Z + e^c) \ge 1/2$. If no match exists, every pair has cosine at most
$1 - \delta$, giving $Z \le N^2 e^{c - c\delta} = e^{c - 1} < e^c$ and $Z / (Z + e^c) < 1/2$.
```

## Rotation-gated matrix-trace trilinear form and sinks

For $m \times m$ matrices $Q, K_1, K_2$ and a rotation gate angle $g_k \in \mathbb{R}$, define

$$
T_{g_k}(Q, K_1, K_2) = \mathrm{Tr}\bigl(Q K_1 (\cos g_k \, I + \sin g_k \, K_2)\bigr).
$$

```{prf:theorem} $O(m)$ conjugation invariance of the gated matrix-trace form
:label: thm-simplicial-attention-match3-trace-conjinv

For every $R \in O(m)$ ($R^\top R = R R^\top = I$) and every gate angle $g_k \in \mathbb{R}$,
$T_{g_k}(R Q R^\top, R K_1 R^\top, R K_2 R^\top) = T_{g_k}(Q, K_1, K_2)$.
```

```{prf:proof} of [](#thm-simplicial-attention-match3-trace-conjinv)
:nonumber:

Because $R I R^\top = I$, the gate commutes with conjugation. Cancelling interior $R^\top R = I$
factors and applying cyclic invariance of trace yields $T_{g_k}(Q, K_1, K_2)$.
```

```{prf:lemma} Relative-position property under matrix RoPE
:label: thm-simplicial-attention-match3-trace-relpos

For $R_i, R_j, R_k \in \mathbb{R}^{m \times m}$ with $R_k R_k^\top = I$,

$$
T_{g_k}(R_i Q R_i^\top, R_j K_1 R_j^\top, R_k K_2 R_k^\top)
  = \mathrm{Tr}\bigl(Q (R_i^\top R_j) K_1 (R_j^\top R_k) (\cos g_k I + \sin g_k K_2) (R_k^\top R_i)\bigr).
$$
```

```{prf:proof} of [](#thm-simplicial-attention-match3-trace-relpos)
:nonumber:

Use $R_k I R_k^\top = I$, associativity of matrix multiplication, and cyclic invariance of trace.
```

```{prf:lemma} Reduction to bilinear trace and elementwise trilinear forms
:label: thm-simplicial-attention-match3-trace-reductions

For diagonal matrices $Q = \mathrm{diag}(q)$, $K_1 = \mathrm{diag}(k)$, $K_2 = \mathrm{diag}(k')$,
$T_{\pi/2}(Q, K_1, K_2) = \langle q, k, k' \rangle$. For arbitrary $Q, K_1, K_2$,
$T_0(Q, K_1, K_2) = \mathrm{Tr}(Q K_1)$.
```

```{prf:proof} of [](#thm-simplicial-attention-match3-trace-reductions)
:nonumber:

Direct evaluation at $\cos(\pi/2) = 0, \sin(\pi/2) = 1$ and $\cos(0) = 1, \sin(0) = 0$.
```

```{prf:theorem} Gated matrix-trace 2-simplicial attention computes $\mathsf{Match3}$
:label: thm-simplicial-attention-match3-trace-match3

For all $N \ge 1$ and $M \ge 1$:
1. At $g_k = \pi/2$, $2 \times 2$ rotation matrices
   $Q_i = \frac{c}{2} R(\theta_i)$, $K_{1,j_1} = R(\theta_{j_1})$, $K_{2,j_2} = R(\theta_{j_2})$
   produce the exact cosine logit $c \cos(2\pi (x_i + x_{j_1} + x_{j_2}) / M)$ and compute
   $\mathsf{Match3}$ via thresholding at $1/2$.
2. For every gate angle $g_k$ with $\sin g_k \neq 0$, $4 \times 4$ block matrices with
   $\mathrm{Tr}(Q_i K_{1,j_1}) = 0$ annihilate the $\cos g_k$ term and produce the exact same
   cosine logit, computing $\mathsf{Match3}$ via thresholding at $1/2$.
```

```{prf:proof} of [](#thm-simplicial-attention-match3-trace-match3)
:nonumber:

For $2 \times 2$ rotations, $\mathrm{Tr}(R(\theta_1) R(\theta_2) R(\theta_3)) = 2 \cos(\theta_1 + \theta_2 + \theta_3)$.
For $4 \times 4$ block matrices, $\mathrm{Tr}(Q_i K_{1,j_1}) = 0$ and
$\mathrm{Tr}(Q_i K_{1,j_1} K_{2,j_2}) = \frac{c}{\sin g_k} \cos(\theta_i + \theta_{j_1} + \theta_{j_2})$.
In both cases the same softmax threshold argument as [](#thm-simplicial-attention-match3-det-match3) applies.
```

```{prf:lemma} Learnable attention sink equals a zero-value blank slot
:label: thm-simplicial-attention-match3-sink

For $N \ge 1$, logits $A_{j_1, j_2}$, values $v_{j_1, j_2}$, and sink logit $s \in \mathbb{R}$,
writing $Z = \sum_{j_1, j_2} e^{A_{j_1, j_2}}$ and $o = \frac{1}{Z} \sum_{j_1, j_2} e^{A_{j_1, j_2}} v_{j_1, j_2}$,

$$
o \cdot \sigma(\log Z - s) = \frac{\sum_{j_1, j_2} e^{A_{j_1, j_2}} v_{j_1, j_2}}{Z + e^s}.
$$
```

```{prf:proof} of [](#thm-simplicial-attention-match3-sink)
:nonumber:

Since $Z > 0$, $\sigma(\log Z - s) = (1 + e^s / Z)^{-1} = Z / (Z + e^s)$.
```

## Coverage

The first five results check Section 5 and Theorem 1 (Appendix A) of @roy2025fast directly over
$\mathbb{R}$: Sarrus' rule, $SO(3)$ invariance of the $3 \times 3$ determinant form, non-invariance
of the elementwise trilinear form, the two-block ($d = 6$) sum-of-determinants trigonometric
identity, and non-asymptotic $\mathsf{Match3}$ expressivity using a blank slot of logit $c$ and
value $0$. The formalization does not check the Triton kernel, scaling-law experiments, or the
standard-attention $\mathsf{Match3}$ lower bound cited from Sanford, Hsu, and Telgarsky.

The remaining five results—$O(m)$ conjugation invariance, matrix-RoPE relative-position dependence,
bilinear/elementwise reductions, $\mathsf{Match3}$ expressivity of the $\cos/\sin$-gated
matrix-trace trilinear form, and equivalence of learnable attention sinks with a zero-value blank
slot—are companion extensions not appearing in @roy2025fast.

## Lean formalization

```{literalinclude} ../../lean/Lemmata/SimplicialAttentionMatch3/Main.lean
:language: lean
:start-after: -- DOCS_BEGIN_MAIN
:end-before: -- DOCS_END_MAIN
```

```{include} ../_generated/verification/simplicial-attention-match3.md
```

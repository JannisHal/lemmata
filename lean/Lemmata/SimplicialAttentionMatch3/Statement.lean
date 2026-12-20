module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

noncomputable section

namespace Lemmata.SimplicialAttentionMatch3

open scoped BigOperators Matrix

/-! ### Trilinear forms and rotation invariance -/

/-- Elementwise trilinear form `<a, b, c> = ∑ l, a l * b l * c l`
(arXiv:2507.02754, Eq. 4). -/
def simpleTrilinear {d : ℕ} (a b c : Fin d → ℝ) : ℝ :=
  ∑ l : Fin d, a l * b l * c l

/-- The `3 × 3` matrix whose rows are `a`, `b`, `c`. -/
def rowMat3 (a b c : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    match i with
    | ⟨0, _⟩ => a j
    | ⟨1, _⟩ => b j
    | ⟨2, _⟩ => c j

/-- Determinant-based trilinear form `f̂₃(a, b, c) = det([a; b; c])`
(arXiv:2507.02754, Eq. 5). -/
def detTrilinear (a b c : Fin 3 → ℝ) : ℝ :=
  (rowMat3 a b c).det

/-- Cyclic shift of a 3-vector `(v 1, v 2, v 0)`. -/
def cycShift1 (v : Fin 3 → ℝ) : Fin 3 → ℝ
  | ⟨0, _⟩ => v 1
  | ⟨1, _⟩ => v 2
  | ⟨2, _⟩ => v 0

/-- Inverse cyclic shift of a 3-vector `(v 2, v 0, v 1)`. -/
def cycShift2 (v : Fin 3 → ℝ) : Fin 3 → ℝ
  | ⟨0, _⟩ => v 2
  | ⟨1, _⟩ => v 0
  | ⟨2, _⟩ => v 1

/-- Cos/sin rotation-gated matrix-trace trilinear form
`Tr(Q · K₁ · (cos g_k · I + sin g_k · K₂))`. -/
def gatedTraceTrilinear {m : ℕ} (g_k : ℝ) (Q K₁ K₂ : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  (Q * K₁ * (Real.cos g_k • (1 : Matrix (Fin m) (Fin m) ℝ) + Real.sin g_k • K₂)).trace

/-- Matrix RoPE conjugation `R * X * Rᵀ`. -/
def matConjugate {m : ℕ} (R X : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  R * X * Rᵀ

/-! ### Determinant Match3 construction (arXiv:2507.02754, Theorem 1 & Appendix A) -/

/-- Matrix `M₁(θ₁, θ₂, θ₃)` from Appendix A, Eq. (7) of arXiv:2507.02754. -/
def match3Mat1 (θ₁ θ₂ θ₃ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos θ₁, Real.sin θ₁, 0;
     Real.sin θ₂, Real.cos θ₂, 0;
     0,           0,           Real.cos θ₃]

/-- Matrix `-M₂(θ₁, θ₂, θ₃)` from Appendix A, Eq. (7) of arXiv:2507.02754. -/
def match3NegMat2 (θ₁ θ₂ θ₃ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-Real.sin θ₁,  Real.cos θ₁, 0;
     -Real.sin θ₂, -Real.cos θ₂, 0;
     0,             0,           -Real.sin θ₃]

/-- Sum-of-determinants attention logit for regular pair `(j₁, j₂)` with scale `c`. -/
def detMatch3Logit (c : ℝ) (M : ℕ) (x_i x_j₁ x_j₂ : ℤ) : ℝ :=
  let θ := fun k : ℤ => 2 * Real.pi * (k : ℝ) / (M : ℝ)
  c * ((match3Mat1 (θ x_i) (θ x_j₁) (θ x_j₂)).det +
       (match3NegMat2 (θ x_i) (θ x_j₁) (θ x_j₂)).det)

/-- Single-head softmax attention output with value `1` on all regular pairs `(j₁, j₂)` and
value `0` on a single blank slot with logit `s`. -/
def blankSlotSoftmaxOutput {N : ℕ} (logits : Fin N → Fin N → ℝ) (s : ℝ) : ℝ :=
  (∑ j₁ : Fin N, ∑ j₂ : Fin N, Real.exp (logits j₁ j₂)) /
    ((∑ j₁ : Fin N, ∑ j₂ : Fin N, Real.exp (logits j₁ j₂)) + Real.exp s)

/-- `Match3` predicate: there exist `j₁, j₂` with `x i + x j₁ + x j₂ ≡ 0 [ZMOD M]`. -/
def HasMatch3 {N : ℕ} (M : ℕ) (x : Fin N → ℤ) (i : Fin N) : Prop :=
  ∃ j₁ j₂ : Fin N, (M : ℤ) ∣ (x i + x j₁ + x j₂)

/-! ### Matrix-trace Match3 constructions -/

/-- `2 × 2` rotation matrix `R(θ)`. -/
def rot2 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, -Real.sin θ;
     Real.sin θ,  Real.cos θ]

/-- `4 × 4` block query matrix for the arbitrary-gate matrix-trace `Match3` construction. -/
def blockQ (α θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, α * Real.cos θ, -α * Real.sin θ;
     0, 0, α * Real.sin θ,  α * Real.cos θ;
     0, 0, 0,               0;
     0, 0, 0,               0]

/-- `4 × 4` block first-key matrix for the arbitrary-gate matrix-trace `Match3` construction. -/
def blockK1 (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0,            0;
     0, 0, 0,            0;
     0, 0, Real.cos θ,  -Real.sin θ;
     0, 0, Real.sin θ,   Real.cos θ]

/-- `4 × 4` block second-key matrix for the arbitrary-gate matrix-trace `Match3` construction. -/
def blockK2 (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0,           0,          0, 0;
     0,           0,          0, 0;
     Real.cos θ, -Real.sin θ, 0, 0;
     Real.sin θ,  Real.cos θ, 0, 0]

/-- Logistic sigmoid `σ(u) = (1 + exp(-u))⁻¹`. -/
def sigmoid (u : ℝ) : ℝ :=
  (1 + Real.exp (-u))⁻¹

/-! ### Statement propositions -/

/-- Sarrus' rule for `detTrilinear`. -/
def DetTrilinearSarrusProp : Prop :=
  ∀ a b c : Fin 3 → ℝ,
    detTrilinear a b c =
      simpleTrilinear a (cycShift1 b) (cycShift2 c) -
      simpleTrilinear a (cycShift2 b) (cycShift1 c)

/-- `SO(3)` rotation invariance of `detTrilinear`. -/
def DetTrilinearRotInvProp : Prop :=
  ∀ (R : Matrix (Fin 3) (Fin 3) ℝ), R.det = 1 →
    ∀ a b c : Fin 3 → ℝ,
      detTrilinear (R.mulVec a) (R.mulVec b) (R.mulVec c) = detTrilinear a b c

/-- Non-invariance of `simpleTrilinear` under `SO(3)`. -/
def SimpleTrilinearNotRotInvProp : Prop :=
  ∃ (R : Matrix (Fin 3) (Fin 3) ℝ) (a b c : Fin 3 → ℝ),
    Rᵀ * R = 1 ∧ R.det = 1 ∧
    simpleTrilinear (R.mulVec a) (R.mulVec b) (R.mulVec c) ≠ simpleTrilinear a b c

/-- Trigonometric sum-of-determinants identity (arXiv:2507.02754, Appendix A Eq. 7). -/
def CosSumDetProp : Prop :=
  ∀ θ₁ θ₂ θ₃ : ℝ,
    Real.cos (θ₁ + θ₂ + θ₃) =
      (match3Mat1 θ₁ θ₂ θ₃).det + (match3NegMat2 θ₁ θ₂ θ₃).det

/-- Theorem 1 of arXiv:2507.02754: exact `Match3` expressivity of determinant-based
2-simplicial attention with a blank pair. -/
def DetAttentionMatch3Prop : Prop :=
  ∀ (N M : ℕ), 1 ≤ N → 1 ≤ M →
    ∃ c : ℝ, ∀ (x : Fin N → ℤ) (i : Fin N),
      blankSlotSoftmaxOutput (fun j₁ j₂ => detMatch3Logit c M (x i) (x j₁) (x j₂)) c ≥ 1 / 2 ↔
        HasMatch3 M x i

/-- Simultaneous orthogonal conjugation invariance of the cos/sin-gated matrix-trace form. -/
def GatedTraceConjInvProp : Prop :=
  ∀ {m : ℕ} (g_k : ℝ) (R Q K₁ K₂ : Matrix (Fin m) (Fin m) ℝ),
    Rᵀ * R = 1 → R * Rᵀ = 1 →
    gatedTraceTrilinear g_k (matConjugate R Q) (matConjugate R K₁) (matConjugate R K₂) =
      gatedTraceTrilinear g_k Q K₁ K₂

/-- Relative-position dependence of the cos/sin-gated matrix-trace form under matrix RoPE. -/
def GatedTraceRelPosProp : Prop :=
  ∀ {m : ℕ} (g_k : ℝ) (R_i R_j R_k Q K₁ K₂ : Matrix (Fin m) (Fin m) ℝ),
    R_k * R_kᵀ = 1 →
    gatedTraceTrilinear g_k (matConjugate R_i Q) (matConjugate R_j K₁) (matConjugate R_k K₂) =
      (Q * (R_iᵀ * R_j) * K₁ * (R_jᵀ * R_k) *
        (Real.cos g_k • (1 : Matrix (Fin m) (Fin m) ℝ) + Real.sin g_k • K₂) *
        (R_kᵀ * R_i)).trace

/-- Reduction of the cos/sin-gated matrix-trace form on diagonal matrices (at `g_k = π/2`
to `simpleTrilinear`, and at `g_k = 0` to bilinear `Tr(Q K₁)`). -/
def GatedTraceReductionsProp : Prop :=
  (∀ {m : ℕ} (q k k' : Fin m → ℝ),
    gatedTraceTrilinear (Real.pi / 2) (Matrix.diagonal q) (Matrix.diagonal k) (Matrix.diagonal k') =
      simpleTrilinear q k k') ∧
  (∀ {m : ℕ} (Q K₁ K₂ : Matrix (Fin m) (Fin m) ℝ),
    gatedTraceTrilinear 0 Q K₁ K₂ = (Q * K₁).trace)

/-- Exact `Match3` expressivity of the cos/sin-gated matrix-trace form for any gate angle `g_k`
with `sin g_k ≠ 0` (using `4 × 4` block matrices), and at `g_k = π/2` using `2 × 2` rotations. -/
def GatedTraceMatch3Prop : Prop :=
  (∀ (N M : ℕ), 1 ≤ N → 1 ≤ M →
    ∃ c : ℝ, ∀ (x : Fin N → ℤ) (i : Fin N),
      let θ := fun k : ℤ => 2 * Real.pi * (k : ℝ) / (M : ℝ)
      blankSlotSoftmaxOutput
        (fun j₁ j₂ =>
          gatedTraceTrilinear (Real.pi / 2)
            ((c / 2) • rot2 (θ (x i))) (rot2 (θ (x j₁))) (rot2 (θ (x j₂)))) c ≥ 1 / 2 ↔
        HasMatch3 M x i) ∧
  (∀ (g_k : ℝ), Real.sin g_k ≠ 0 → ∀ (N M : ℕ), 1 ≤ N → 1 ≤ M →
    ∃ c : ℝ, ∀ (x : Fin N → ℤ) (i : Fin N),
      let θ := fun k : ℤ => 2 * Real.pi * (k : ℝ) / (M : ℝ)
      blankSlotSoftmaxOutput
        (fun j₁ j₂ =>
          gatedTraceTrilinear g_k
            (blockQ (c / (2 * Real.sin g_k)) (θ (x i)))
            (blockK1 (θ (x j₁)))
            (blockK2 (θ (x j₂)))) c ≥ 1 / 2 ↔
        HasMatch3 M x i)

/-- Equivalence between learnable sink scaling `o · σ(LSE - s)` and adding a zero-value
blank slot of logit `s` to the softmax denominator. -/
def SinkSoftmaxEqBlankSlotProp : Prop :=
  ∀ {N : ℕ}, 1 ≤ N → ∀ (logits : Fin N → Fin N → ℝ) (vals : Fin N → Fin N → ℝ) (s : ℝ),
    let Z := ∑ j₁ : Fin N, ∑ j₂ : Fin N, Real.exp (logits j₁ j₂)
    let o := (∑ j₁ : Fin N, ∑ j₂ : Fin N, Real.exp (logits j₁ j₂) * vals j₁ j₂) / Z
    o * sigmoid (Real.log Z - s) =
      (∑ j₁ : Fin N, ∑ j₂ : Fin N, Real.exp (logits j₁ j₂) * vals j₁ j₂) / (Z + Real.exp s)

end Lemmata.SimplicialAttentionMatch3

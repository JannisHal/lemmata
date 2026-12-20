module

public import Lemmata.SimplicialAttentionMatch3.Statement

@[expose] public section

namespace Lemmata.SimplicialAttentionMatch3

open scoped BigOperators Matrix

/-! ### Internal helpers -/

private lemma rowMat3_mulVec (R : Matrix (Fin 3) (Fin 3) ℝ) (a b c : Fin 3 → ℝ) :
    rowMat3 (R.mulVec a) (R.mulVec b) (R.mulVec c) = rowMat3 a b c * Rᵀ := by
  ext i j
  fin_cases i <;>
    simp [rowMat3, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

private lemma cos_two_pi_div_lt_one {M : ℕ} (hM : 2 ≤ M) :
    Real.cos (2 * Real.pi / (M : ℝ)) < 1 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hpos : 0 < 2 * Real.pi / (M : ℝ) := by positivity
  have hle : 2 * Real.pi / (M : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ hMpos]
    nlinarith [Real.pi_pos]
  have hlt := Real.strictAntiOn_cos
    (Set.left_mem_Icc.mpr Real.pi_pos.le)
    ⟨hpos.le, hle⟩ hpos
  simpa [Real.cos_zero] using hlt

private lemma cos_two_pi_int_mul_div_le {M : ℕ} (hM : 2 ≤ M) {k : ℤ}
    (hndvd : ¬ (M : ℤ) ∣ k) :
    Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ)) ≤ Real.cos (2 * Real.pi / (M : ℝ)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hMzpos : (0 : ℤ) < (M : ℤ) := by omega
  set q : ℤ := k / (M : ℤ)
  set r : ℤ := k % (M : ℤ)
  have hdiv : (M : ℤ) * q + r = k := Int.mul_ediv_add_emod k (M : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg k (ne_of_gt hMzpos)
  have hrM : r < (M : ℤ) := Int.emod_lt_of_pos k hMzpos
  have hrne : r ≠ 0 := fun h => hndvd (Int.dvd_iff_emod_eq_zero.mpr h)
  have hr1 : 1 ≤ r := by omega
  have hangle : 2 * Real.pi * (k : ℝ) / (M : ℝ) =
      2 * Real.pi * (r : ℝ) / (M : ℝ) + (q : ℝ) * (2 * Real.pi) := by
    have hk : (k : ℝ) = (M : ℝ) * (q : ℝ) + (r : ℝ) := by exact_mod_cast hdiv.symm
    rw [hk]
    field_simp [ne_of_gt hMpos]
    ring
  rw [hangle, Real.cos_add_int_mul_two_pi]
  by_cases hhalf : 2 * r ≤ (M : ℤ)
  · have h1 : 2 * Real.pi / (M : ℝ) ≤ 2 * Real.pi * (r : ℝ) / (M : ℝ) := by
      have hr1' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      have : 2 * Real.pi ≤ 2 * Real.pi * (r : ℝ) := by nlinarith [Real.pi_pos]
      exact div_le_div_of_nonneg_right this hMpos.le
    have h2 : 2 * Real.pi * (r : ℝ) / (M : ℝ) ≤ Real.pi := by
      have hhalf' : 2 * (r : ℝ) ≤ (M : ℝ) := by exact_mod_cast hhalf
      rw [div_le_iff₀ hMpos]
      nlinarith [Real.pi_pos]
    have h0 : 0 ≤ 2 * Real.pi / (M : ℝ) := by positivity
    exact Real.strictAntiOn_cos.antitoneOn ⟨h0, h1.trans h2⟩ ⟨h0.trans h1, h2⟩ h1
  · set r' : ℤ := (M : ℤ) - r
    have hr'1 : 1 ≤ r' := by omega
    have hr'half : 2 * r' ≤ (M : ℤ) := by omega
    have heq : 2 * Real.pi * (r : ℝ) / (M : ℝ) =
        2 * Real.pi - 2 * Real.pi * (r' : ℝ) / (M : ℝ) := by
      have hr'eq : (r' : ℝ) = (M : ℝ) - (r : ℝ) := by exact_mod_cast rfl
      rw [hr'eq]
      field_simp [ne_of_gt hMpos]
      ring
    rw [heq, Real.cos_two_pi_sub]
    have h1 : 2 * Real.pi / (M : ℝ) ≤ 2 * Real.pi * (r' : ℝ) / (M : ℝ) := by
      have hr'1' : (1 : ℝ) ≤ (r' : ℝ) := by exact_mod_cast hr'1
      have : 2 * Real.pi ≤ 2 * Real.pi * (r' : ℝ) := by nlinarith [Real.pi_pos]
      exact div_le_div_of_nonneg_right this hMpos.le
    have h2 : 2 * Real.pi * (r' : ℝ) / (M : ℝ) ≤ Real.pi := by
      have hhalf' : 2 * (r' : ℝ) ≤ (M : ℝ) := by exact_mod_cast hr'half
      rw [div_le_iff₀ hMpos]
      nlinarith [Real.pi_pos]
    have h0 : 0 ≤ 2 * Real.pi / (M : ℝ) := by positivity
    exact Real.strictAntiOn_cos.antitoneOn ⟨h0, h1.trans h2⟩ ⟨h0.trans h1, h2⟩ h1

private lemma cos_two_pi_int_mul_div_eq_one {M : ℕ} (hM : 1 ≤ M) {k : ℤ}
    (hdvd : (M : ℤ) ∣ k) :
    Real.cos (2 * Real.pi * (k : ℝ) / (M : ℝ)) = 1 := by
  obtain ⟨q, rfl⟩ := hdvd
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hangle : 2 * Real.pi * (((M : ℤ) * q : ℤ) : ℝ) / (M : ℝ) =
      0 + (q : ℝ) * (2 * Real.pi) := by
    push_cast
    field_simp [ne_of_gt hMpos]
    ring
  rw [hangle, Real.cos_add_int_mul_two_pi, Real.cos_zero]

private lemma cos_blankSlotSoftmax_iff_hasMatch3 {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) :
    ∃ c : ℝ, ∀ (x : Fin N → ℤ) (i : Fin N),
      blankSlotSoftmaxOutput
        (fun j₁ j₂ => c * Real.cos (2 * Real.pi * ((x i + x j₁ + x j₂ : ℤ) : ℝ) / (M : ℝ))) c
        ≥ 1 / 2 ↔ HasMatch3 M x i := by
  by_cases hM1 : M = 1
  · subst hM1
    refine ⟨0, fun x i => ?_⟩
    have hmatch : HasMatch3 1 x i := ⟨⟨0, hN⟩, ⟨0, hN⟩, one_dvd _⟩
    simp only [hmatch, iff_true, blankSlotSoftmaxOutput, zero_mul, Real.exp_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hN2 : (1 : ℝ) ≤ (N : ℝ) * (N : ℝ) := by nlinarith
    rw [ge_iff_le, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  · have hM2 : 2 ≤ M := by omega
    set δ : ℝ := 1 - Real.cos (2 * Real.pi / (M : ℝ))
    have hδ : 0 < δ := sub_pos.mpr (cos_two_pi_div_lt_one hM2)
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hN2pos : (0 : ℝ) < ((N : ℝ) * (N : ℝ)) := by positivity
    have hN2ge1 : (1 : ℝ) ≤ (N : ℝ) * (N : ℝ) := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      nlinarith
    have hlog_nonneg : 0 ≤ Real.log ((N : ℝ) * (N : ℝ)) := Real.log_nonneg hN2ge1
    set c : ℝ := (Real.log ((N : ℝ) * (N : ℝ)) + 1) / δ
    have hc : 0 < c := by positivity
    refine ⟨c, fun x i => ?_⟩
    set Z : ℝ := ∑ j₁ : Fin N, ∑ j₂ : Fin N,
      Real.exp (c * Real.cos (2 * Real.pi * ((x i + x j₁ + x j₂ : ℤ) : ℝ) / (M : ℝ)))
    have hZ_nonneg : 0 ≤ Z :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
    have hden_pos : 0 < Z + Real.exp c := by linarith [Real.exp_pos c]
    change Z / (Z + Real.exp c) ≥ 1 / 2 ↔ HasMatch3 M x i
    constructor
    · intro hge
      by_contra hno
      have hterm : ∀ j₁ j₂ : Fin N,
          Real.exp (c * Real.cos (2 * Real.pi * ((x i + x j₁ + x j₂ : ℤ) : ℝ) / (M : ℝ))) ≤
            Real.exp c * Real.exp (-(Real.log ((N : ℝ) * (N : ℝ)) + 1)) := by
        intro j₁ j₂
        have hndvd : ¬ (M : ℤ) ∣ (x i + x j₁ + x j₂) := fun hd => hno ⟨j₁, j₂, hd⟩
        have hcos : Real.cos (2 * Real.pi * ((x i + x j₁ + x j₂ : ℤ) : ℝ) / (M : ℝ)) ≤ 1 - δ := by
          have := cos_two_pi_int_mul_div_le hM2 hndvd
          dsimp only [δ]
          linarith
        have hexp_le : c * Real.cos (2 * Real.pi * ((x i + x j₁ + x j₂ : ℤ) : ℝ) / (M : ℝ)) ≤
            c + -(Real.log ((N : ℝ) * (N : ℝ)) + 1) := by
          have hcδ : c * δ = Real.log ((N : ℝ) * (N : ℝ)) + 1 := div_mul_cancel₀ _ (ne_of_gt hδ)
          nlinarith
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr hexp_le
      have hZ_le : Z ≤ ((N : ℝ) * (N : ℝ)) *
          (Real.exp c * Real.exp (-(Real.log ((N : ℝ) * (N : ℝ)) + 1))) := by
        calc Z ≤ ∑ _j₁ : Fin N, ∑ _j₂ : Fin N,
              Real.exp c * Real.exp (-(Real.log ((N : ℝ) * (N : ℝ)) + 1)) :=
            Finset.sum_le_sum fun j₁ _ => Finset.sum_le_sum fun j₂ _ => hterm j₁ j₂
          _ = ((N : ℝ) * (N : ℝ)) *
              (Real.exp c * Real.exp (-(Real.log ((N : ℝ) * (N : ℝ)) + 1))) := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      have hZ_lt : Z < Real.exp c := by
        have hsimp : ((N : ℝ) * (N : ℝ)) * Real.exp (-(Real.log ((N : ℝ) * (N : ℝ)) + 1)) =
            Real.exp (-1) := by
          rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log hN2pos]
          field_simp [ne_of_gt hN2pos]
        have hexp_neg1 : Real.exp (-1) < 1 := by
          rw [Real.exp_lt_one_iff]
          norm_num
        have hbound : ((N : ℝ) * (N : ℝ)) *
            (Real.exp c * Real.exp (-(Real.log ((N : ℝ) * (N : ℝ)) + 1))) =
            Real.exp c * Real.exp (-1) := by
          calc ((N : ℝ) * (N : ℝ)) *
                (Real.exp c * Real.exp (-(Real.log ((N : ℝ) * (N : ℝ)) + 1)))
              = Real.exp c *
                (((N : ℝ) * (N : ℝ)) * Real.exp (-(Real.log ((N : ℝ) * (N : ℝ)) + 1))) := by ring
            _ = Real.exp c * Real.exp (-1) := by rw [hsimp]
        rw [hbound] at hZ_le
        nlinarith [Real.exp_pos c]
      have hge' : Real.exp c ≤ Z := by
        rw [ge_iff_le, div_le_div_iff₀ (by norm_num) hden_pos] at hge
        linarith
      linarith
    · rintro ⟨j₁, j₂, hdvd⟩
      have hterm_eq : Real.exp
          (c * Real.cos (2 * Real.pi * ((x i + x j₁ + x j₂ : ℤ) : ℝ) / (M : ℝ))) = Real.exp c := by
        rw [cos_two_pi_int_mul_div_eq_one hM hdvd, mul_one]
      have hinner : Real.exp c ≤ ∑ j₂' : Fin N,
          Real.exp (c * Real.cos (2 * Real.pi * ((x i + x j₁ + x j₂' : ℤ) : ℝ) / (M : ℝ))) := by
        rw [← hterm_eq]
        exact Finset.single_le_sum
          (f := fun j₂' : Fin N =>
            Real.exp (c * Real.cos (2 * Real.pi * ((x i + x j₁ + x j₂' : ℤ) : ℝ) / (M : ℝ))))
          (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ j₂)
      have hZ_ge : Real.exp c ≤ Z := by
        exact hinner.trans (Finset.single_le_sum
          (f := fun j₁' : Fin N => ∑ j₂' : Fin N,
            Real.exp (c * Real.cos (2 * Real.pi * ((x i + x j₁' + x j₂' : ℤ) : ℝ) / (M : ℝ))))
          (fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ j₁))
      rw [ge_iff_le, div_le_div_iff₀ (by norm_num) hden_pos]
      linarith

private lemma trace_rot2_mul3 (θ₁ θ₂ θ₃ : ℝ) :
    (rot2 θ₁ * rot2 θ₂ * rot2 θ₃).trace = 2 * Real.cos (θ₁ + θ₂ + θ₃) := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply, rot2,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.cos_add, Real.sin_add]
  ring

private lemma trace_blockQ_blockK1 (α θ₁ θ₂ : ℝ) :
    (blockQ α θ₁ * blockK1 θ₂).trace = 0 := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_four, Matrix.mul_apply, blockQ, blockK1]

private lemma trace_blockQ_blockK1_blockK2 (α θ₁ θ₂ θ₃ : ℝ) :
    (blockQ α θ₁ * blockK1 θ₂ * blockK2 θ₃).trace = 2 * α * Real.cos (θ₁ + θ₂ + θ₃) := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_four, Matrix.mul_apply, blockQ, blockK1,
    blockK2, Real.cos_add, Real.sin_add]
  ring

-- DOCS_BEGIN_MAIN

/-- **Sarrus' rule (arXiv:2507.02754, Eq. 5):** the `3 × 3` determinant trilinear form equals
the difference of two elementwise trilinear forms on cyclically shifted arguments. -/
theorem detTrilinear_sarrus : DetTrilinearSarrusProp := by
  intro a b c
  simp only [detTrilinear, rowMat3, Matrix.det_fin_three, Matrix.of_apply,
    simpleTrilinear, cycShift1, cycShift2, Fin.sum_univ_three]
  ring

/-- **`SO(3)` rotation invariance (arXiv:2507.02754, Sec. 5):** `detTrilinear` is invariant
under simultaneous action of any `R ∈ SL(3, ℝ)` (in particular any `R ∈ SO(3)`). -/
theorem detTrilinear_rotation_invariant : DetTrilinearRotInvProp := by
  intro R hR a b c
  simp only [detTrilinear, rowMat3_mulVec, Matrix.det_mul, Matrix.det_transpose, hR, mul_one]

/-- **Non-invariance of the coordinate-wise trilinear form (arXiv:2507.02754, Sec. 5):**
there exist `R ∈ SO(3)` and `a, b, c ∈ ℝ³` with `⟨Ra, Rb, Rc⟩ ≠ ⟨a, b, c⟩`. -/
theorem simpleTrilinear_not_rotation_invariant : SimpleTrilinearNotRotInvProp := by
  let R : Matrix (Fin 3) (Fin 3) ℝ :=
    !![0, -1, 0;
       1,  0, 0;
       0,  0, 1]
  let a : Fin 3 → ℝ := ![0, 1, 0]
  refine ⟨R, a, a, a, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [R, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [R, Matrix.det_fin_three]
  · simp [R, a, simpleTrilinear, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    norm_num

/-- **Trigonometric sum-of-determinants identity (arXiv:2507.02754, Appendix A Eq. 7):**
`cos(θ₁ + θ₂ + θ₃) = det(M₁) + det(-M₂)`. -/
theorem cos_add_add_eq_det_sum : CosSumDetProp := by
  intro θ₁ θ₂ θ₃
  simp [match3Mat1, match3NegMat2, Matrix.det_fin_three, Real.cos_add, Real.sin_add]
  ring

/-- **Theorem 1 of arXiv:2507.02754 (`Match3` expressivity):** for every `N ≥ 1` and `M ≥ 1`,
there is a scale `c` such that 7-dimensional determinant-based 2-simplicial attention with a
blank slot outputs `≥ 1/2` at position `i` iff `∃ j₁, j₂, x i + x j₁ + x j₂ ≡ 0 (mod M)`. -/
theorem detAttention_computes_match3 : DetAttentionMatch3Prop := by
  intro N M hN hM
  obtain ⟨c, hc⟩ := cos_blankSlotSoftmax_iff_hasMatch3 (N := N) (M := M) hN hM
  refine ⟨c, fun x i => ?_⟩
  have hlog : (fun j₁ j₂ => detMatch3Logit c M (x i) (x j₁) (x j₂)) =
      (fun j₁ j₂ => c * Real.cos (2 * Real.pi * ((x i + x j₁ + x j₂ : ℤ) : ℝ) / (M : ℝ))) := by
    funext j₁ j₂
    dsimp only [detMatch3Logit]
    rw [← cos_add_add_eq_det_sum]
    congr 2
    push_cast
    ring
  rw [hlog]
  exact hc x i

/-- **Orthogonal conjugation invariance of the cos/sin-gated matrix-trace trilinear form:**
for every `R ∈ O(m)` and gate angle `g_k`, `Tr(Q K₁ (cos g_k · I + sin g_k · K₂))` is
invariant under `X ↦ R X Rᵀ`. -/
theorem gatedTraceTrilinear_conjugation_invariant : GatedTraceConjInvProp := by
  intro m g_k R Q K₁ K₂ hRtR hRRt
  dsimp only [gatedTraceTrilinear, matConjugate]
  have hgate : Real.cos g_k • (1 : Matrix (Fin m) (Fin m) ℝ) + Real.sin g_k • (R * K₂ * Rᵀ) =
      R * (Real.cos g_k • (1 : Matrix (Fin m) (Fin m) ℝ) + Real.sin g_k • K₂) * Rᵀ := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hRRt]
  rw [hgate]
  calc (R * Q * Rᵀ * (R * K₁ * Rᵀ) *
        (R * (Real.cos g_k • (1 : Matrix (Fin m) (Fin m) ℝ) + Real.sin g_k • K₂) * Rᵀ)).trace
      = (R * (Q * (Rᵀ * R) * K₁ * (Rᵀ * R) *
          (Real.cos g_k • (1 : Matrix (Fin m) (Fin m) ℝ) + Real.sin g_k • K₂)) * Rᵀ).trace := by
        simp only [Matrix.mul_assoc]
    _ = (R * (Q * K₁ * (Real.cos g_k • (1 : Matrix (Fin m) (Fin m) ℝ) + Real.sin g_k • K₂)) *
          Rᵀ).trace := by
        rw [hRtR, Matrix.mul_one, Matrix.mul_one]
    _ = (Rᵀ * R * (Q * K₁ *
          (Real.cos g_k • (1 : Matrix (Fin m) (Fin m) ℝ) + Real.sin g_k • K₂))).trace := by
        rw [Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
    _ = (Q * K₁ * (Real.cos g_k • (1 : Matrix (Fin m) (Fin m) ℝ) + Real.sin g_k • K₂)).trace := by
        rw [hRtR, Matrix.one_mul]

/-- **Relative-position property of matrix RoPE:** under `X̃_t = R_t X_t R_tᵀ` with `R_k ∈ O(m)`,
the cos/sin-gated matrix-trace logit depends only on `R_iᵀ R_j`, `R_jᵀ R_k`, and `R_kᵀ R_i`. -/
theorem gatedTraceTrilinear_relative_position : GatedTraceRelPosProp := by
  intro m g_k R_i R_j R_k Q K₁ K₂ hRk
  dsimp only [gatedTraceTrilinear, matConjugate]
  have hgate : Real.cos g_k • (1 : Matrix (Fin m) (Fin m) ℝ) + Real.sin g_k • (R_k * K₂ * R_kᵀ) =
      R_k * (Real.cos g_k • (1 : Matrix (Fin m) (Fin m) ℝ) + Real.sin g_k • K₂) * R_kᵀ := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hRk]
  rw [hgate]
  calc (R_i * Q * R_iᵀ * (R_j * K₁ * R_jᵀ) *
        (R_k * (Real.cos g_k • (1 : Matrix (Fin m) (Fin m) ℝ) + Real.sin g_k • K₂) * R_kᵀ)).trace
      = (R_i * (Q * (R_iᵀ * R_j) * K₁ * (R_jᵀ * R_k) *
          (Real.cos g_k • (1 : Matrix (Fin m) (Fin m) ℝ) + Real.sin g_k • K₂) * R_kᵀ)).trace := by
        simp only [Matrix.mul_assoc]
    _ = (Q * (R_iᵀ * R_j) * K₁ * (R_jᵀ * R_k) *
          (Real.cos g_k • (1 : Matrix (Fin m) (Fin m) ℝ) + Real.sin g_k • K₂) *
          (R_kᵀ * R_i)).trace := by
        rw [Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]

/-- **Reductions of the cos/sin-gated matrix-trace form:** on diagonal matrices at `g_k = π/2`
it equals `simpleTrilinear`; at `g_k = 0` it reduces to bilinear `Tr(Q K₁)`. -/
theorem gatedTraceTrilinear_reductions : GatedTraceReductionsProp := by
  constructor
  · intro m q k k'
    simp [gatedTraceTrilinear, simpleTrilinear, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  · intro m Q K₁ K₂
    simp [gatedTraceTrilinear, Real.cos_zero, Real.sin_zero]

/-- **Exact `Match3` expressivity of the cos/sin-gated matrix-trace trilinear form:**
at `g_k = π/2` via `2 × 2` rotation matrices, and for any gate angle with `sin g_k ≠ 0`
via `4 × 4` block matrices. -/
theorem gatedTraceAttention_computes_match3 : GatedTraceMatch3Prop := by
  constructor
  · intro N M hN hM
    obtain ⟨c, hc⟩ := cos_blankSlotSoftmax_iff_hasMatch3 (N := N) (M := M) hN hM
    refine ⟨c, fun x i => ?_⟩
    have hlog : (fun j₁ j₂ =>
        gatedTraceTrilinear (Real.pi / 2)
          ((c / 2) • rot2 (2 * Real.pi * (x i : ℝ) / (M : ℝ)))
          (rot2 (2 * Real.pi * (x j₁ : ℝ) / (M : ℝ)))
          (rot2 (2 * Real.pi * (x j₂ : ℝ) / (M : ℝ)))) =
        (fun j₁ j₂ => c * Real.cos (2 * Real.pi * ((x i + x j₁ + x j₂ : ℤ) : ℝ) / (M : ℝ))) := by
      funext j₁ j₂
      simp only [gatedTraceTrilinear, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul,
        one_smul, zero_add, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, trace_rot2_mul3]
      have harg : 2 * Real.pi * (x i : ℝ) / (M : ℝ) +
          2 * Real.pi * (x j₁ : ℝ) / (M : ℝ) +
          2 * Real.pi * (x j₂ : ℝ) / (M : ℝ) =
          2 * Real.pi * ((x i + x j₁ + x j₂ : ℤ) : ℝ) / (M : ℝ) := by
        push_cast; ring
      rw [harg]
      ring
    dsimp only
    rw [hlog]
    exact hc x i
  · intro g_k hsin N M hN hM
    obtain ⟨c, hc⟩ := cos_blankSlotSoftmax_iff_hasMatch3 (N := N) (M := M) hN hM
    refine ⟨c, fun x i => ?_⟩
    have hlog : (fun j₁ j₂ =>
        gatedTraceTrilinear g_k
          (blockQ (c / (2 * Real.sin g_k)) (2 * Real.pi * (x i : ℝ) / (M : ℝ)))
          (blockK1 (2 * Real.pi * (x j₁ : ℝ) / (M : ℝ)))
          (blockK2 (2 * Real.pi * (x j₂ : ℝ) / (M : ℝ)))) =
        (fun j₁ j₂ => c * Real.cos (2 * Real.pi * ((x i + x j₁ + x j₂ : ℤ) : ℝ) / (M : ℝ))) := by
      funext j₁ j₂
      simp only [gatedTraceTrilinear, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,
        Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, trace_blockQ_blockK1,
        trace_blockQ_blockK1_blockK2, mul_zero, zero_add]
      have harg : 2 * Real.pi * (x i : ℝ) / (M : ℝ) +
          2 * Real.pi * (x j₁ : ℝ) / (M : ℝ) +
          2 * Real.pi * (x j₂ : ℝ) / (M : ℝ) =
          2 * Real.pi * ((x i + x j₁ + x j₂ : ℤ) : ℝ) / (M : ℝ) := by
        push_cast; ring
      rw [harg]
      field_simp [hsin]
    dsimp only
    rw [hlog]
    exact hc x i

/-- **Learnable sink equals blank slot:** multiplying un-sunk softmax output `o` by
`σ(log Z - s)` equals adding a zero-value blank slot with logit `s` to the softmax denominator. -/
theorem sink_softmax_eq_blank_slot : SinkSoftmaxEqBlankSlotProp := by
  intro N hN logits vals s
  set Z : ℝ := ∑ j₁ : Fin N, ∑ j₂ : Fin N, Real.exp (logits j₁ j₂)
  set num : ℝ := ∑ j₁ : Fin N, ∑ j₂ : Fin N, Real.exp (logits j₁ j₂) * vals j₁ j₂
  have hZpos : 0 < Z := by
    let idx : Fin N := ⟨0, hN⟩
    have h0 : 0 < Real.exp (logits idx idx) := Real.exp_pos _
    have hinner : Real.exp (logits idx idx) ≤
        ∑ j₂ : Fin N, Real.exp (logits idx j₂) :=
      Finset.single_le_sum (f := fun j₂ : Fin N => Real.exp (logits idx j₂))
        (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ idx)
    have houter : ∑ j₂ : Fin N, Real.exp (logits idx j₂) ≤ Z :=
      Finset.single_le_sum (f := fun j₁ : Fin N => ∑ j₂ : Fin N, Real.exp (logits j₁ j₂))
        (fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ idx)
    linarith
  dsimp only [sigmoid]
  rw [neg_sub, Real.exp_sub, Real.exp_log hZpos]
  have hden : 0 < Z + Real.exp s := by linarith [Real.exp_pos s]
  field_simp [ne_of_gt hZpos, ne_of_gt hden]

-- DOCS_END_MAIN

end Lemmata.SimplicialAttentionMatch3

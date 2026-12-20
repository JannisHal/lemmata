module

public import Lemmata.RLModelMismatch.Proof.Weighted

@[expose] public section

namespace Lemmata.RLModelMismatch.Exploration
noncomputable section

variable {S A : Type*} [Fintype S] (E : Exploration S) {M : Simulator S A}
  (C : Uncertainty M) (π : S → A)

/-- Assumption 4.1 restricted to the actions of the policy under evaluation. -/
def Dominates (α : ℝ) : Prop :=
  ∀ i, ∀ x ∈ (C.trueOffsets (i, π i)).carrier, ∀ j,
    M.discount * (M.nominal (i, π i) + x) j ≤ α * E.kernel i j

/-- Allow a different upper bound on the weighted discrepancy in each policy row. -/
def RowBounds [Nonempty S] (b : StateValues S) : Prop :=
  ∀ i, E.discrepancy (C.trueOffsets (i, π i)) (C.proxyOffsets (i, π i)) ≤ b i

/-- Total incoming mass under the chosen weights, for every simultaneous
selection of true action rows. No comparison to individual exploration edges. -/
def ColumnBound (r : ℝ) : Prop :=
  ∀ P : S → StateValues S,
    (∀ i, P i ∈ ((C.trueOffsets (i, π i)).translate (M.nominal (i, π i))).carrier) →
    ∀ j, M.discount ^ 2 * ∑ i, E.weight i * P i j ≤ r ^ 2 * E.weight j

variable {C π} {α r : ℝ}

/-- The selected-action part of Assumption 4.1 suffices with the geometric
mean of discount and domination constant. -/
theorem dominates_columns (ha : 0 ≤ α) (hd : E.Dominates C π α) :
    E.ColumnBound C π (Real.sqrt (M.discount * α)) := by
  intro P hp j
  rw [Real.sq_sqrt (mul_nonneg M.discount_nonneg ha)]
  calc
    _ = M.discount * ∑ i, E.weight i * (M.discount * P i j) := by
      simp only [Finset.mul_sum, sq]
      apply Finset.sum_congr rfl
      intro i _; ring
    _ ≤ M.discount * ∑ i, E.weight i * (α * E.kernel i j) := by
      apply mul_le_mul_of_nonneg_left _ M.discount_nonneg
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨x,hx,he⟩ := hp i
      rw [← he]
      exact mul_le_mul_of_nonneg_left (hd i x hx j) (E.pos i).le
    _ = _ := by
      simp_rw [mul_left_comm (E.weight _) α, ← Finset.mul_sum, E.stationary]
      ring

lemma column_jensen (hr : 0 ≤ r) (hc : E.ColumnBound C π r) (P : S → StateValues S)
    (hp : ∀ i, P i ∈ ((C.trueOffsets (i, π i)).translate (M.nominal (i, π i))).carrier)
    (x : StateValues S) :
    E.wNorm (fun i => M.discount * |rowDot (P i) x|) ≤ r * E.wNorm x := by
  have hprob (i) : IsProbabilityRow (P i) := by
    obtain ⟨u,hu,he⟩ := hp i
    rw [← he]; exact C.true_prob _ _ hu
  have hj (i) : rowDot (P i) x ^ 2 ≤ ∑ j, P i j * x j ^ 2 := by
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (f := P i) (g := fun j => P i j * x j ^ 2) (r := fun j => P i j * x j)
      (fun j _ => (hprob i).1 j) (fun j _ => mul_nonneg ((hprob i).1 j) (sq_nonneg _))
      (by intro j _; exact le_of_eq (by ring))
    simpa only [rowDot, (hprob i).2, one_mul] using! h
  rw [← sq_le_sq₀ (E.wNorm_nonneg _) (mul_nonneg hr (E.wNorm_nonneg _)),
    mul_pow, E.wNorm_sq, E.wNorm_sq]
  calc
    _ ≤ ∑ i, E.weight i * (M.discount ^ 2 * ∑ j, P i j * x j ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      rw [mul_pow, sq_abs]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hj i) (sq_nonneg _)) (E.pos i).le
    _ = ∑ j, (M.discount ^ 2 * ∑ i, E.weight i * P i j) * x j ^ 2 := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _; ring
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => (mul_le_mul_of_nonneg_right (hc P hp j) (sq_nonneg _)).trans_eq
        (mul_assoc ..)

variable [Nonempty S] {b : StateValues S}

/-- The geometric-mean coefficient cannot exceed the original coefficient. -/
theorem discount_le_dominating (hd : E.Dominates C π α) : M.discount ≤ α := by
  obtain ⟨i⟩ := (inferInstance : Nonempty S)
  obtain ⟨x,hx⟩ := (C.trueOffsets (i, π i)).nonempty
  have h := Finset.sum_le_sum (s := Finset.univ) fun j _ => hd i x hx j
  rwa [← Finset.mul_sum, ← Finset.mul_sum, (C.true_prob _ _ hx).2, (E.prob i).2,
    mul_one, mul_one] at h

lemma columns_of_domination (ha : 0 ≤ α) (hd : E.Dominates C π α) : E.ColumnBound C π α := by
  intro P hp j
  apply (E.dominates_columns ha hd P hp j).trans
  rw [Real.sq_sqrt (mul_nonneg M.discount_nonneg ha), sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (E.discount_le_dominating hd) ha)
    (E.pos j).le

private lemma row_difference (hb : E.RowBounds C π b) (v w : StateValues S) (i : S) :
    ∃ p ∈ ((C.trueOffsets (i, π i)).translate (M.nominal (i, π i))).carrier,
      M.bellmanPolicy C.proxyOffsets π v i - M.bellmanPolicy C.proxyOffsets π w i ≤
        M.discount * |rowDot p (v-w)| + (M.discount * E.wNorm (v-w)) * b i := by
  let a := (i, π i)
  let U := C.trueOffsets a
  let V := C.proxyOffsets a
  let p := M.nominal a
  obtain ⟨_, ⟨y,hy,rfl⟩, hmax⟩ := (V.translate p).exists_support v
  obtain ⟨x,hx,hxy⟩ := (E.discrepancy_le_iff U V (b i)).mp (hb i) y hy
  refine ⟨p+x, ⟨x,hx,rfl⟩, ?_⟩
  have herr := (le_abs_self _).trans ((E.weighted_pairing (y - x) (v - w)).trans
    (mul_le_mul_of_nonneg_right hxy (E.wNorm_nonneg _)))
  change M.cost a + M.discount * (V.translate p).support v -
    (M.cost a + M.discount * (V.translate p).support w) ≤ _
  rw [hmax]
  calc
    _ ≤ M.discount * rowDot (p + y) (v - w) := by
      rw [rowDot_sub_right]
      linarith only [mul_le_mul_of_nonneg_left ((V.translate p).dot_le_support w
        (p := p + y) ⟨y,hy,rfl⟩) M.discount_nonneg]
    _ = M.discount * rowDot (p + x) (v - w) + M.discount * rowDot (y - x) (v - w) := by
      rw [rowDot_add_left, rowDot_add_left, rowDot_sub_left]; ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (le_abs_self _) M.discount_nonneg)
      ((mul_le_mul_of_nonneg_left herr M.discount_nonneg).trans_eq (by ring))

/-- Choose one nearby true row in each state, on the side with the larger
support. A single column bound then suffices for the weighted comparison. -/
theorem column_lipschitz (hr : 0 ≤ r) (hc : E.ColumnBound C π r)
    (hb : E.RowBounds C π b) (v w : StateValues S) :
    E.wNorm (M.bellmanPolicy C.proxyOffsets π v - M.bellmanPolicy C.proxyOffsets π w) ≤
      (r + M.discount * E.wNorm b) * E.wNorm (v - w) := by
  let T := M.bellmanPolicy C.proxyOffsets π
  have hrow (i) : ∃ p ∈ ((C.trueOffsets (i, π i)).translate (M.nominal (i, π i))).carrier,
      |(T v - T w) i| ≤ M.discount * |rowDot p (v-w)| + (M.discount * E.wNorm (v-w)) * b i := by
    rcases le_total (T w i) (T v i) with h | h
    · rw [Pi.sub_apply, abs_of_nonneg (sub_nonneg.mpr h)]
      exact E.row_difference hb v w i
    · obtain ⟨p,hp,he⟩ := E.row_difference hb w v i
      refine ⟨p,hp,?_⟩
      rw [Pi.sub_apply, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
      rw [rowDot_sub_right, abs_sub_comm, ← rowDot_sub_right,
        show E.wNorm (w - v) = E.wNorm (v - w) by rw [← neg_sub v w, RL.Weights.wNorm, map_neg, norm_neg, RL.Weights.wNorm]] at he
      exact he
  choose P hp he using hrow
  apply le_trans (E.wNorm_mono (y := (fun i => M.discount * |rowDot (P i) (v-w)|) +
    (M.discount * E.wNorm (v-w)) • b) he)
  apply (E.wNorm_add_le _ _).trans
  rw [E.wNorm_smul (mul_nonneg M.discount_nonneg (E.wNorm_nonneg _))]
  linarith only [E.column_jensen hr hc P hp (v-w)]

/-- The selected-action part of Assumption 4.1 allows replacing α by
√(discount * α), with the same weighted mismatch term. -/
theorem geometric_lipschitz (ha : 0 ≤ α) (hd : E.Dominates C π α) (hb : E.RowBounds C π b)
    (v w : StateValues S) :
    E.wNorm (M.bellmanPolicy C.proxyOffsets π v - M.bellmanPolicy C.proxyOffsets π w) ≤
      (Real.sqrt (M.discount * α) + M.discount * E.wNorm b) * E.wNorm (v - w) ∧
      Real.sqrt (M.discount * α) ≤ α := by
  refine ⟨E.column_lipschitz (Real.sqrt_nonneg _) (E.dominates_columns ha hd) hb v w, ?_⟩
  rw [Real.sqrt_le_iff]
  exact ⟨ha, by rw [sq]; exact mul_le_mul_of_nonneg_right (E.discount_le_dominating hd) ha⟩

end
end Lemmata.RLModelMismatch.Exploration

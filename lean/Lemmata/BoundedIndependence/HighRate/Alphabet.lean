module

public import Lemmata.BoundedIndependence.HighRate.Lower
public import Lemmata.ExtendedFormulations.Main
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! **Proposition D.4 (changing alphabet).** The slack of the matroid formulation is an average of
inner distances of symbols. Serialize every field symbol by `σ⁻¹` into `h` bits, and compare the
normalized binary Hamming distance of the serialized words with the slack: symbol by symbol, the
binary distance minus the inner distance is a nonnegative function of the row symbol times the
indicator of the column symbol, so it has a nonnegative factorization with `K 2^h` terms. Hence the
shifted binary distance matrix has both ranks at most the size of the formulation plus
`1 + K 2^h`, and the shifted distance bound of `FixedHost`, for the `k`-wise uniform serialized
words, gives the proposition. This is the route of the paper; the main theorems use instead the
direct alternative of Remark D.5 (`HighRate.max_finite`). -/
noncomputable section
open Finset
open FixedHost FixedHost.Rank FixedHost.Rank.SplitMatroid FixedHost.Rank.Local
open Lemmata.ExtendedFormulations
open scoped Classical
open Real (exp)
set_option linter.unusedSectionVars false
namespace HighRate
variable {F E P R : Type} [_root_.Field F] [Fintype F] [DecidableEq E] [Fintype E]
  [AddCommGroup P] [Module ℝ P] {K L Q h : ℕ}

section Ranks
variable {X Y : Type} {M : X → Y → ℝ}

/-- A nonnegative factorization of the core library as factors of `FixedHost`. -/
lemma nnFactors_of_rank' {r : ℕ} (h : nonnegRank (M : Matrix X Y ℝ) ≤ r) :
    Nonempty (NNFactors M (Fin r)) := by
  obtain ⟨T, U, hT, hU, hTU⟩ := nonnegRank_le_iff.mp h
  exact ⟨⟨fun i x => T x i, fun i y => U i y, fun i x => hT x i, fun i y => hU i y,
    fun x y => hTU x y⟩⟩

/-- A positive semidefinite factorization of the core library as factors of `FixedHost`. -/
lemma psdFactors_of_rank' {r : ℕ} (h : psdRank (M : Matrix X Y ℝ) ≤ r) :
    Nonempty (PSD.Factors M (Fin r)) := by
  obtain ⟨A, B, hA, hB, hAB⟩ := psdRank_le_iff.mp h
  exact ⟨⟨A, B, hA, hB, fun x y => (hAB x y).trans (PSD.pair_trace _ (hB y).isHermitian).symm⟩⟩

/-- A nonnegative factorization of `FixedHost` bounds the nonnegative rank of the core. -/
lemma nonnegRank_of_factors {R' : Type} [Fintype R'] (G : NNFactors M R') :
    nonnegRank (M : Matrix X Y ℝ) ≤ Fintype.card R' := by
  let e := Fintype.equivFin R'
  refine nonnegRank_le_iff.mpr ⟨fun x j => G.left (e.symm j) x, fun j y => G.right (e.symm j) y,
    fun x j => G.left_nn _ x, fun j y => G.right_nn _ y, fun x y => ?_⟩
  rw [G.value x y]
  exact (Equiv.sum_comp e.symm (fun i => G.left i x * G.right i y)).symm

/-- A positive semidefinite factorization of `FixedHost` bounds the positive semidefinite rank. -/
lemma psdRank_of_factors {R' : Type} [Fintype R'] (G : PSD.Factors M R') :
    psdRank (M : Matrix X Y ℝ) ≤ Fintype.card R' := by
  let e := Fintype.equivFin R'
  refine psdRank_le_iff.mpr ⟨fun x => (G.left x).submatrix e.symm e.symm,
    fun y => (G.right y).submatrix e.symm e.symm,
    ⟨fun x => (G.left_pos x).submatrix e.symm, fun y => (G.right_pos y).submatrix e.symm,
      fun x y => ?_⟩⟩
  rw [G.value x y, PSD.pair_trace _ (G.right_pos y).isHermitian,
    ← Matrix.submatrix_mul _ _ _ _ _ e.symm.bijective]
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact (Equiv.sum_comp e.symm (fun i => (G.left x * G.right y) i i)).symm

lemma nonnegRank_smul (c : ℝ) (hc : 0 ≤ c) (N : Matrix X Y ℝ) :
    nonnegRank (fun x y => c * N x y : Matrix X Y ℝ) ≤ nonnegRank N := by
  refine enat_le_of_forall_nat fun r hr => ?_
  obtain ⟨T, U, hT, hU, hTU⟩ := nonnegRank_le_iff.mp hr
  exact nonnegRank_le_iff.mpr ⟨fun x j => c * T x j, U, fun x j => mul_nonneg hc (hT x j), hU,
    fun x y => by simp only; rw [hTU x y, mul_sum]; exact sum_congr rfl fun j _ => by ring⟩

lemma psdRank_smul (c : ℝ) (hc : 0 ≤ c) (N : Matrix X Y ℝ) :
    psdRank (fun x y => c * N x y : Matrix X Y ℝ) ≤ psdRank N := by
  refine enat_le_of_forall_nat fun r hr => ?_
  obtain ⟨A, B, hA, hB, hAB⟩ := psdRank_le_iff.mp hr
  exact psdRank_le_iff.mpr ⟨fun x => c • A x, B, fun x => (hA x).smul hc, hB,
    fun x y => by simp only; rw [hAB x y, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]⟩

end Ranks

section Alphabet
variable (v : Fin K ≃ F) {k d : ℕ} {e : Fin K × Fin L × Fin Q ↪ E}
  {U : F → (Fin L → Fin Q)} {σ : Cube (Fin h) ≃ F} {α β : ℝ}

/-- Binary distance of the serializations of two symbols. -/
def hamS (σ : Cube (Fin h) ≃ F) (a b : F) : ℝ := ∑ j, bitCost (σ.symm a j) (σ.symm b j)

/-- Normalized inner distance of two symbols. -/
def innerS (U : F → (Fin L → Fin Q)) (a b : F) : ℝ := ((L : ℝ) - agree (U a) (U b)) / L

lemma agree_self {L Q : ℕ} (u : Fin L → Fin Q) : agree u u = L := by
  unfold agree; simp

lemma corr_nn (hL : 0 < L) (a b : F) : 0 ≤ hamS σ a b - innerS U a b := by
  by_cases hab : a = b
  · subst hab
    simp [hamS, innerS, agree_self, bitCost]
  · have hne : σ.symm a ≠ σ.symm b := fun h => hab (σ.symm.injective h)
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    have h1 : (1 : ℝ) ≤ hamS σ a b := by
      unfold hamS
      calc (1 : ℝ) = bitCost (σ.symm a j) (σ.symm b j) := by simp [bitCost, hj]
        _ ≤ _ := single_le_sum (f := fun j => bitCost (σ.symm a j) (σ.symm b j))
            (fun i _ => by unfold bitCost; split <;> norm_num) (mem_univ j)
    have h2 : innerS U a b ≤ 1 := by
      unfold innerS
      have hLr : (0 : ℝ) < L := by exact_mod_cast hL
      rw [div_le_one hLr]; linarith [(Nat.cast_nonneg (agree (U a) (U b)) : (0:ℝ) ≤ _)]
    linarith

/-- The correction matrix of the proof. -/
def alphCorr (x y : rs v k) : ℝ :=
  ∑ i, (hamS σ (x.val i) (y.val i + shift v k i) - innerS U (x.val i) (y.val i + shift v k i))

/-- Its nonnegative factorization with `K |F|` terms. -/
def corrFactors (hL : 0 < L) : NNFactors (alphCorr (σ := σ) (U := U) v (k := k)) (Fin K × F) where
  left j x := hamS σ (x.val j.1) j.2 - innerS U (x.val j.1) j.2
  right j y := if y.val j.1 + shift v k j.1 = j.2 then 1 else 0
  left_nn j x := corr_nn hL _ _
  right_nn j y := by split <;> norm_num
  value x y := by
    unfold alphCorr
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single (y.val i + shift v k i)]
    · simp
    · intro a _ ha; simp [Ne.symm ha]
    · intro h; exact absurd (mem_univ _) h

/-- The binary shifted distance is an average of the normalized slack and of the correction. -/
lemma gap_split (hK : 0 < K) (hh : 0 < h) (hL : 0 < L) (x y : rs v k) :
    FixedHost.Rank.gap (β / h) (rowWord (σ := σ) v x) (colWord (σ := σ) v y) =
      (1 / h) * HighRate.slack v (k := k) (U := U) (σ := σ) β x y + (1 / (K * h)) * alphCorr (σ := σ) (U := U) v x y := by
  have hKr : (0:ℝ) < K := by exact_mod_cast hK
  have hhr : (0:ℝ) < h := by exact_mod_cast hh
  have hLr : (0:ℝ) < L := by exact_mod_cast hL
  simp only [FixedHost.Rank.gap, HighRate.slack, igap, apart, alphCorr, hamS, innerS, rowWord_eq,
    colWord_eq, symbol_asWord, asWord, Pi.add_apply]
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, Fintype.sum_prod_type]
  simp only [sum_sub_distrib, ← sum_div, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-- **Proposition D.4, from a linear test of the slack.** -/
theorem alphabet_lp (hK : 0 < K) (hh : 0 < h) (hL : 0 < L) (hk : 2 ≤ k) (hβ : 0 < β)
    (hβh : β ≤ h) [Fintype R] (A : AffineLP (HighRate.slack v (k := k) (U := U) (σ := σ) β) P R) :
    β / h * exp (FixedHost.Rank.rate * (β / h)^(3/2:ℝ) * (k / 2 : ℕ)) ≤
      36 * (Fintype.card R + 1 + K * Fintype.card F : ℝ) := by
  have hhr : (0:ℝ) < h := by exact_mod_cast hh
  have hη : 0 < β / h := div_pos hβ hhr
  have hη1 : β / h ≤ 1 := (div_le_one hhr).mpr hβh
  set G : Matrix (rs v k) (rs v k) ℝ := fun x y => FixedHost.Rank.gap (β / h) (rowWord (σ := σ) v x) (colWord (σ := σ) v y)
  have hsplit : G = (fun x y => (1 / h) * HighRate.slack v (k := k) (U := U) (σ := σ) β x y) +
      (fun x y => (1 / (K * h)) * alphCorr (σ := σ) (U := U) v x y) := by
    funext x y; simp only [G]; exact gap_split v hK hh hL x y
  have hrank : nonnegRank G ≤ ((Fintype.card R + 1 + K * Fintype.card F : ℕ) : ℕ∞) := by
    rw [hsplit]
    refine (Proof.nonnegRank_add_le _ _).trans ?_
    have h1 := (nonnegRank_smul (1 / h) (by positivity) _).trans (nonnegRank_of_factors A.factor)
    have h2 := (nonnegRank_smul (1 / (K * h)) (by positivity) _).trans
      (nonnegRank_of_factors (corrFactors (σ := σ) (U := U) v (k := k) hL))
    rw [Fintype.card_option] at h1
    rw [Fintype.card_prod, Fintype.card_fin] at h2
    push_cast at h1 h2 ⊢
    exact add_le_add h1 h2
  have : Nonempty (Bits K h) := ⟨(⟨0, hK⟩, ⟨0, hh⟩)⟩
  obtain ⟨Fa⟩ := nnFactors_of_rank' hrank
  have hd : 2 * (k / 2) ≤ k := Nat.mul_div_le k 2
  have hd1 : 1 ≤ k / 2 := by omega
  have hsep := separated (row_uniform (σ := σ) v (le_refl k)) (col_uniform (σ := σ) v (le_refl k))
    hd hd1 hη hη1 Fa
  rw [Fintype.card_fin] at hsep
  push_cast at hsep
  refine le_trans ?_ hsep
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hη.le
  unfold growth
  exact mul_le_mul_of_nonneg_right (power_gain hη hη1) (by positivity)

/-- **Proposition D.4, from a semidefinite test of the slack.** -/
theorem alphabet_sdp (hK : 0 < K) (hh : 0 < h) (hL : 0 < L) (hk : 2 ≤ k) (hβ : 0 < β)
    (hβh : β ≤ h) [Fintype R] (A : PSD.AffineSDP (HighRate.slack v (k := k) (U := U) (σ := σ) β) P R) :
    β / h * exp (FixedHost.Rank.rate * (β / h)^(3/2:ℝ) * (k / 2 : ℕ)) ≤
      108 * (Fintype.card R + 1 + K * Fintype.card F : ℝ)^2 := by
  have hhr : (0:ℝ) < h := by exact_mod_cast hh
  have hη : 0 < β / h := div_pos hβ hhr
  have hη1 : β / h ≤ 1 := (div_le_one hhr).mpr hβh
  set G : Matrix (rs v k) (rs v k) ℝ := fun x y => FixedHost.Rank.gap (β / h) (rowWord (σ := σ) v x) (colWord (σ := σ) v y)
  have hsplit : G = (fun x y => (1 / h) * HighRate.slack v (k := k) (U := U) (σ := σ) β x y) +
      (fun x y => (1 / (K * h)) * alphCorr (σ := σ) (U := U) v x y) := by
    funext x y; simp only [G]; exact gap_split v hK hh hL x y
  have hrank : psdRank G ≤ ((Fintype.card R + 1 + K * Fintype.card F : ℕ) : ℕ∞) := by
    rw [hsplit]
    refine (Proof.psdRank_add_le _ _).trans ?_
    have h1 := (psdRank_smul (1 / h) (by positivity) _).trans (psdRank_of_factors A.factor)
    have h2 := ((psdRank_smul (1 / (K * h)) (by positivity) _).trans (Proof.psdRank_le_nonnegRank _)).trans
      (nonnegRank_of_factors (corrFactors (σ := σ) (U := U) v (k := k) hL))
    rw [Fintype.card_option] at h1
    rw [Fintype.card_prod, Fintype.card_fin] at h2
    push_cast at h1 h2 ⊢
    exact add_le_add h1 h2
  have : Nonempty (Bits K h) := ⟨(⟨0, hK⟩, ⟨0, hh⟩)⟩
  obtain ⟨Fa⟩ := psdFactors_of_rank' hrank
  have hd : 2 * (k / 2) ≤ k := Nat.mul_div_le k 2
  have hd1 : 1 ≤ k / 2 := by omega
  have hsep := PSD.shift_power (row_uniform (σ := σ) v (le_refl k))
    (col_uniform (σ := σ) v (le_refl k)) hd hd1 hη hη1 Fa
  rw [Fintype.card_fin] at hsep
  push_cast at hsep
  exact hsep

end Alphabet

section Formulations
variable (v : Fin K ≃ F) {k d : ℕ} {e : Fin K × Fin L × Fin Q ↪ E}
  {U : F → (Fin L → Fin Q)} {σ : Cube (Fin h) ≃ F} (hA : Admissible K h k d U) {α β : ℝ}
  [Fintype R]

/-- **Proposition D.4 for maximum-weight bases** at a factor `α`, with margin `β`. -/
theorem alphabet_max (hm : 0 < K * L) (hh : 0 < h) (hk : 2 ≤ k) (hα : 0 ≤ α)
    (hc : α * ((K * L - d : ℕ) : ℝ) ≤ (1 - β) * (K * L : ℕ)) (hβ : 0 < β) (hβh : β ≤ h) :
    (BaseLP (matroid v (e := e) (σ := σ) hA) P R α →
      β / h * exp (FixedHost.Rank.rate * (β / h)^(3/2:ℝ) * (k / 2 : ℕ)) ≤
        36 * (Fintype.card R + 1 + K * Fintype.card F : ℝ)) ∧
    (BaseSDP (matroid v (e := e) (σ := σ) hA) P R α →
      β / h * exp (FixedHost.Rank.rate * (β / h)^(3/2:ℝ) * (k / 2 : ℕ)) ≤
        108 * (Fintype.card R + 1 + K * Fintype.card F : ℝ)^2) :=
  ⟨fun D => alphabet_lp v (Nat.pos_of_mul_pos_right hm) hh (Nat.pos_of_mul_pos_left hm) hk hβ hβh
      (maxLinear hA hm hα hc D),
    fun D => alphabet_sdp v (Nat.pos_of_mul_pos_right hm) hh (Nat.pos_of_mul_pos_left hm) hk hβ hβh
      (maxPSD hA hm hα hc D)⟩

/-- **Proposition D.4 for minimum-cost bases** with zero-one costs at a factor `α`. -/
theorem alphabet_min (hm : 0 < K * L) (hh : 0 < h) (hk : 2 ≤ k) (hα : 0 < α)
    (hc : α * (β * (K * L : ℕ)) ≤ d) (hβ : 0 < β) (hβh : β ≤ h) :
    (MinLP (matroid v (e := e) (σ := σ) hA) P R α →
      β / h * exp (FixedHost.Rank.rate * (β / h)^(3/2:ℝ) * (k / 2 : ℕ)) ≤
        36 * (Fintype.card R + 1 + K * Fintype.card F : ℝ)) ∧
    (MinSDP (matroid v (e := e) (σ := σ) hA) P R α →
      β / h * exp (FixedHost.Rank.rate * (β / h)^(3/2:ℝ) * (k / 2 : ℕ)) ≤
        108 * (Fintype.card R + 1 + K * Fintype.card F : ℝ)^2) :=
  ⟨fun D => alphabet_lp v (Nat.pos_of_mul_pos_right hm) hh (Nat.pos_of_mul_pos_left hm) hk hβ hβh
      (minLinear hA hm hα hc D),
    fun D => alphabet_sdp v (Nat.pos_of_mul_pos_right hm) hh (Nat.pos_of_mul_pos_left hm) hk hβ hβh
      (minPSD hA hm hα hc D)⟩

end Formulations

end HighRate

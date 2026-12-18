module

public import Lemmata.BoundedIndependence.Paper.Precision
public import Mathlib

/-!
# An exact factorization from affine maps of a finite field (Theorem 7.5 of the companion paper)

Identify the coordinates with a finite field `F` of size `n` and move a fixed `s`-set `T` by all
affine maps `u ↦ a u + b`, `a ≠ 0`. The number `J` of common ones on the image has the first two
moments of a uniform `s`-sample, because the affine group is sharply 2-transitive. Hence
`C + (1-t)² = E[C + 1 - (n/s) J + n(n-1)/(s(s-1)) J(J-1)]`, a nonnegative integrand that depends
on each column only through its restriction to the image, which gives
`rank₊ ≤ n (n-1) 2^s`.
-/

@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence
open Finset Real

namespace Paper.Affine

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The invertible affine maps. -/
abbrev Maps (F : Type) [Field F] := {a : F // a ≠ 0} × F

lemma card_units_sub : Fintype.card {a : F // a ≠ 0} = Fintype.card F - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]

/-- Every point is moved uniformly. -/
lemma sum_single (f : F → ℝ) (u : F) :
    ∑ m : Maps F, f (m.1.1 * u + m.2) = (Fintype.card F - 1 : ℕ) * ∑ v, f v := by
  rw [Fintype.sum_prod_type]
  have h (a : {a : F // a ≠ 0}) : ∑ b, f (a.1 * u + b) = ∑ v, f v :=
    Equiv.sum_comp (Equiv.addLeft (a.1 * u)) f
  simp only [h, sum_const, card_univ, card_units_sub, nsmul_eq_mul]

/-- Distinct points are moved to a uniform pair of distinct points. -/
lemma sum_pair (f g : F → ℝ) {u u' : F} (hu : u ≠ u') :
    ∑ m : Maps F, f (m.1.1 * u + m.2) * g (m.1.1 * u' + m.2) =
      (∑ v, f v) * (∑ v, g v) - ∑ v, f v * g v := by
  have hd : u - u' ≠ 0 := sub_ne_zero.mpr hu
  -- the pairs of distinct points
  let Φ : Maps F ≃ {q : F × F // q.1 ≠ q.2} :=
    { toFun := fun m => ⟨(m.1.1 * u + m.2, m.1.1 * u' + m.2), by
        intro h; apply m.1.2
        have : m.1.1 * (u - u') = 0 := by rw [mul_sub]; linear_combination h
        rcases mul_eq_zero.mp this with h0 | h0
        · exact h0
        · exact absurd h0 hd⟩
      invFun := fun q => (⟨(q.1.1 - q.1.2) / (u - u'), div_ne_zero (sub_ne_zero.mpr q.2) hd⟩,
        q.1.1 - (q.1.1 - q.1.2) / (u - u') * u)
      left_inv := fun m => by
        rcases m with ⟨⟨a, ha⟩, b⟩
        simp only [Prod.mk.injEq, Subtype.mk.injEq]
        constructor
        · field_simp; ring
        · field_simp; ring
      right_inv := fun q => by
        rcases q with ⟨⟨v, v'⟩, hv⟩
        simp only [Subtype.mk.injEq, Prod.mk.injEq]
        constructor
        · field_simp; ring
        · field_simp; ring }
  calc ∑ m : Maps F, f (m.1.1 * u + m.2) * g (m.1.1 * u' + m.2)
      = ∑ q : {q : F × F // q.1 ≠ q.2}, f q.1.1 * g q.1.2 :=
        Fintype.sum_equiv Φ _ _ (fun m => rfl)
    _ = ∑ q ∈ univ.filter (fun q : F × F => q.1 ≠ q.2), f q.1 * g q.2 :=
        (Finset.sum_subtype (univ.filter fun q : F × F => q.1 ≠ q.2)
          (p := fun q : F × F => q.1 ≠ q.2) (fun q => by simp)
          (fun q : F × F => f q.1 * g q.2)).symm
    _ = ∑ q : F × F, (if q.1 ≠ q.2 then f q.1 * g q.2 else 0) := by rw [sum_filter]
    _ = (∑ v, f v) * (∑ v, g v) - ∑ v, f v * g v := by
        rw [Fintype.sum_prod_type, sum_mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun v _ => ?_
        have he : ∀ v', (if v ≠ v' then f v * g v' else 0) =
            f v * g v' - (if v = v' then f v * g v' else 0) := by
          intro v'; by_cases h : v = v' <;> simp [h]
        simp only [he, sum_sub_distrib, Finset.sum_ite_eq, mem_univ, ite_true]

/-- The integrand. -/
def integrand (n s C : ℕ) (J : ℝ) : ℝ :=
  (C + 1) - (n / s) * J + (n * (n - 1) / (s * (s - 1))) * (J * (J - 1))

lemma integrand_nn {n s C : ℕ} (hs2 : 2 ≤ s) (hsn : s ≤ n) (hC : (n:ℝ) ≤ C * s) (J : ℕ) :
    0 ≤ integrand n s C J := by
  have hs : (2:ℝ) ≤ s := by exact_mod_cast hs2
  have hsn' : (s:ℝ) ≤ n := by exact_mod_cast hsn
  have hs0 : (0:ℝ) < s := by linarith
  have hs1 : (0:ℝ) < s - 1 := by linarith
  unfold integrand
  rcases Nat.lt_or_ge J 2 with hJ | hJ
  · interval_cases J
    · simp; positivity
    · simp only [Nat.cast_one, sub_self, mul_zero, add_zero, mul_one]
      have : (n:ℝ)/s ≤ C := by rw [div_le_iff₀ hs0]; linarith
      linarith
  · have hJ' : (2:ℝ) ≤ J := by exact_mod_cast hJ
    have hkey : (n/s : ℝ) * J ≤ (n * (n - 1) / (s * (s - 1))) * (J * (J - 1)) := by
      have hn1 : (s:ℝ) - 1 ≤ (n - 1) * (J - 1) := by nlinarith
      have hn0 : (0:ℝ) ≤ n / s * J := by positivity
      rw [show (n * (n - 1) / (s * (s - 1)) : ℝ) * (J * (J - 1)) =
        (n / s * J) * ((n - 1) * (J - 1) / (s - 1)) by field_simp]
      have : (1:ℝ) ≤ (n - 1) * (J - 1) / (s - 1) := by rw [le_div_iff₀ hs1]; linarith
      nlinarith
    have : (0:ℝ) ≤ C + 1 := by positivity
    linarith

/-- **The affine factorization.** If the coordinates are the points of a finite field `F` of size
`n`, `2 ≤ s ≤ n` and `n ≤ C s`, then `rank₊ (C + (1-t)²) ≤ n (n-1) 2^s`. -/
theorem rank_affine {n s C : ℕ} (e : Fin n ≃ F) (hs2 : 2 ≤ s) (hsn : s ≤ n)
    (hC : (n:ℝ) ≤ C * s) :
    Lemmata.ExtendedFormulations.nonnegRank
      (Precision.smat n C : Matrix (Fin n → Bool) (Fin n → Bool) ℝ) ≤ n * (n - 1) * 2^s := by
  classical
  have hcard : Fintype.card F = n := by rw [← Fintype.card_fin n]; exact (Fintype.card_congr e).symm
  obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq (s := (univ : Finset F)) (n := s)
    (by rw [card_univ, hcard]; exact hsn)
  have hn2 : 2 ≤ n := hs2.trans hsn
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn2
  have hsR : (2:ℝ) ≤ s := by exact_mod_cast hs2
  -- the indicator of the common ones, on the field
  let ι : (Fin n → Bool) → (Fin n → Bool) → F → ℝ := fun x y v =>
    if x (e.symm v) = true ∧ y (e.symm v) = true then 1 else 0
  have hι (x y : Fin n → Bool) : ∑ v, ι x y v = Precision.common x y := by
    rw [Precision.common_eq]
    exact Fintype.sum_equiv e.symm _ _ (fun v => rfl)
  have hι2 (x y : Fin n → Bool) (v : F) : ι x y v * ι x y v = ι x y v := by
    simp only [ι]; split_ifs <;> norm_num
  let J : Maps F → (Fin n → Bool) → (Fin n → Bool) → ℝ := fun m x y =>
    ∑ u : T, ι x y (m.1.1 * u + m.2)
  -- the moments
  have hJ1 (x y : Fin n → Bool) : ∑ m, J m x y = s * (n - 1) * Precision.common x y := by
    simp only [J]; rw [sum_comm]
    simp only [sum_single, hι, sum_const, card_univ, Fintype.card_coe, hT, nsmul_eq_mul, hcard]
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; ring
  have hJ2 (x y : Fin n → Bool) : ∑ m, J m x y * (J m x y - 1) =
      s * (s - 1) * ((Precision.common x y)^2 - Precision.common x y) := by
    have hsq (m : Maps F) : J m x y * (J m x y - 1) =
        ∑ u : T, ∑ u' : T, (if u = u' then 0 else
          ι x y (m.1.1 * u + m.2) * ι x y (m.1.1 * u' + m.2)) := by
      simp only [J, mul_sub, mul_one, sum_mul_sum]
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun u _ => ?_
      have hsplit : ∑ u' : T, ι x y (m.1.1 * u + m.2) * ι x y (m.1.1 * u' + m.2) =
          ι x y (m.1.1 * u + m.2) + ∑ u' : T, (if u = u' then 0 else
            ι x y (m.1.1 * u + m.2) * ι x y (m.1.1 * u' + m.2)) := by
        have h (u' : T) : ι x y (m.1.1 * u + m.2) * ι x y (m.1.1 * u' + m.2) =
            (if u = u' then ι x y (m.1.1 * u + m.2) else 0) +
            (if u = u' then 0 else ι x y (m.1.1 * u + m.2) * ι x y (m.1.1 * u' + m.2)) := by
          by_cases h : u = u'
          · subst h; rw [if_pos rfl, if_pos rfl, hι2]; ring
          · rw [if_neg h, if_neg h]; ring
        rw [sum_congr rfl fun u' _ => h u', sum_add_distrib, Finset.sum_ite_eq]
        simp
      rw [hsplit]; ring
    simp only [hsq]
    rw [sum_comm]
    have hin (u u' : T) : ∑ m : Maps F, (if u = u' then 0 else
        ι x y (m.1.1 * u + m.2) * ι x y (m.1.1 * u' + m.2)) =
        if u = u' then 0 else (Precision.common x y : ℝ)^2 - (Precision.common x y : ℝ) := by
      split_ifs with h
      · simp
      · have hne : (u:F) ≠ u' := fun h' => h (Subtype.ext h')
        rw [sum_pair _ _ hne, hι]
        have : ∑ v, ι x y v * ι x y v = Precision.common x y := by simp only [hι2, hι]
        rw [this]; ring
    rw [sum_congr rfl fun u _ => (sum_comm.trans (sum_congr rfl fun u' _ => hin u u'))]
    have hcount : ∑ u : T, ∑ u' : T, (if u = u' then (0:ℝ) else 1) = s * (s - 1) := by
      have h1 (u : T) : ∑ u' : T, (if u = u' then (0:ℝ) else 1) = s - 1 := by
        rw [← Finset.sum_erase_add _ _ (mem_univ u), if_pos rfl, add_zero]
        rw [sum_congr rfl fun u' hu' => if_neg (Finset.ne_of_mem_erase hu').symm, sum_const,
          card_erase_of_mem (mem_univ u), card_univ, Fintype.card_coe, hT, nsmul_eq_mul, mul_one]
        rw [Nat.cast_sub (by omega : 1 ≤ s)]; simp
      simp only [h1, sum_const, card_univ, Fintype.card_coe, hT, nsmul_eq_mul]
    rw [show (∑ u : T, ∑ u' : T, if u = u' then (0:ℝ) else
        (Precision.common x y : ℝ)^2 - (Precision.common x y : ℝ)) =
        (∑ u : T, ∑ u' : T, if u = u' then (0:ℝ) else 1) *
          ((Precision.common x y)^2 - Precision.common x y) by
      rw [sum_mul]; refine sum_congr rfl fun u _ => ?_
      rw [sum_mul]; refine sum_congr rfl fun u' _ => ?_
      split_ifs <;> simp, hcount]
  have hsum (x y : Fin n → Bool) :
      ∑ m, integrand n s C (J m x y) = n * (n - 1) * Precision.smat n C x y := by
    simp only [integrand, sum_add_distrib, sum_sub_distrib, ← mul_sum, hJ1, hJ2]
    simp only [sum_const, card_univ, nsmul_eq_mul]
    rw [Fintype.card_prod, card_units_sub, hcard, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)]
    unfold Precision.smat
    have hs0 : (s:ℝ) ≠ 0 := by positivity
    have hs1 : (s:ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  -- the factorization
  have hrank : LPPCP.RankLE (Precision.smat n C) (n * (n - 1) * 2^s) := by
    refine ⟨Maps F × (T → Bool), inferInstance, ?_, ⟨⟨
      fun q x => integrand n s C (∑ u : T, if x (e.symm (q.1.1.1 * u + q.1.2)) = true ∧
        q.2 u = true then 1 else 0) / (n * (n - 1)),
      fun q y => if q.2 = (fun u : T => y (e.symm (q.1.1.1 * u + q.1.2))) then 1 else 0,
      fun q x => ?_, fun q y => by split_ifs <;> norm_num, fun x y => ?_⟩⟩⟩
    · rw [Fintype.card_prod, Fintype.card_prod, card_units_sub, hcard, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_coe, hT]
      apply le_of_eq; ring
    · apply div_nonneg _ (by
        have : (1:ℝ) ≤ n - 1 := by linarith
        positivity)
      have hJn : ∀ q : Maps F × (T → Bool), ∃ k : ℕ,
          (∑ u : T, if x (e.symm (q.1.1.1 * u + q.1.2)) = true ∧ q.2 u = true then (1:ℝ) else 0) = k :=
        fun q => ⟨(univ.filter fun u : T => x (e.symm (q.1.1.1 * u + q.1.2)) = true ∧
          q.2 u = true).card, by rw [Finset.natCast_card_filter]⟩
      obtain ⟨k, hk⟩ := hJn q
      rw [hk]; exact integrand_nn hs2 hsn hC k
    · rw [Fintype.sum_prod_type]
      have hcol (m : Maps F) : ∑ σ : T → Bool, integrand n s C (∑ u : T,
          if x (e.symm (m.1.1 * u + m.2)) = true ∧ σ u = true then 1 else 0) / (n * (n - 1)) *
          (if σ = (fun u : T => y (e.symm (m.1.1 * u + m.2))) then 1 else 0) =
          integrand n s C (J m x y) / (n * (n - 1)) := by
        rw [Finset.sum_eq_single (fun u : T => y (e.symm (m.1.1 * u + m.2)))]
        · simp only [if_true, mul_one]; rfl
        · intro σ _ hσ; simp [hσ]
        · intro h; exact absurd (mem_univ _) h
      simp only [hcol, ← sum_div, hsum]
      have hn0 : (n:ℝ) ≠ 0 := by positivity
      have hn1 : (n:ℝ) - 1 ≠ 0 := by linarith
      field_simp
  exact LemmataBridge.rankLE_iff.mp hrank

end Paper.Affine

end Lemmata.BoundedIndependence

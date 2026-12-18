module

public import Lemmata.BoundedIndependence.Paper.Obstruction
public import Lemmata.BoundedIndependence.LPPCP.Frontier.Equivalence
public import Mathlib

/-!
# Approximate nonnegative rank is insufficient (§7 of the companion paper)

On the full cube, `S = C + (1 - ⟨x, y⟩)²`. The information obstruction bounds from below its
approximate nonnegative rank at relative error `1/(4C)`, its exact nonnegative rank, and every
strong local gap reduction; simple factorizations give the upper bounds.
-/

@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence
open Finset Real

namespace Paper.Precision

variable {n : ℕ}

/-- The number of common ones. -/
def common (x y : Fin n → Bool) : ℕ := (univ.filter fun i => x i = true ∧ y i = true).card

/-- The separating matrix `S = C + (1 - t)²` on the full cube. -/
def smat (n C : ℕ) (x y : Fin n → Bool) : ℝ := C + (1 - (common x y : ℝ))^2

lemma smat_pos {C : ℕ} (hC : 0 < C) (x y : Fin n → Bool) : 0 < smat n C x y := by
  unfold smat; have : (0:ℝ) < C := by exact_mod_cast hC
  positivity

/-- The common ones of disjoint inputs with bits inserted at one position. -/
lemma common_update {x y : Fin n → Bool} (h : ∀ k, ¬(x k = true ∧ y k = true)) (i : Fin n)
    (a b : Bool) :
    common (Function.update x i a) (Function.update y i b) = if a = true ∧ b = true then 1 else 0 := by
  unfold common
  split_ifs with hab
  · rw [card_eq_one]; refine ⟨i, ?_⟩
    ext k; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro hk; by_contra hne
      rw [Function.update_of_ne hne, Function.update_of_ne hne] at hk; exact h k hk
    · rintro rfl; simp [hab.1, hab.2]
  · rw [card_eq_zero]; ext k
    simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
    by_cases hk : k = i
    · subst hk; simpa using hab
    · rw [Function.update_of_ne hk, Function.update_of_ne hk]; exact h k

lemma smat_update {C : ℕ} {x y : Fin n → Bool} (h : ∀ k, ¬(x k = true ∧ y k = true)) (i : Fin n)
    (a b : Bool) :
    smat n C (Function.update x i a) (Function.update y i b) =
      if a = true ∧ b = true then (C:ℝ) else C + 1 := by
  unfold smat; rw [common_update h]; split_ifs <;> norm_num

lemma smat_disjoint {C : ℕ} {x y : Fin n → Bool} (h : ∀ k, ¬(x k = true ∧ y k = true)) :
    smat n C x y = C + 1 := by
  have he : common x y = 0 := by
    unfold common; rw [card_eq_zero]; ext k; simpa using h k
  unfold smat; rw [he]; norm_num

/-! ### Lower bounds from the information obstruction -/

/-- A nonnegative factorization with one constant positive sign is a signed experiment. -/
lemma obstruction_plain {r : ℕ} (A B : Fin r → (Fin n → Bool) → ℝ) (hA : ∀ l x, 0 ≤ A l x)
    (hB : ∀ l y, 0 ≤ B l y) {K Δ : ℝ} (hK : 0 < K)
    (hdisj : ∀ x y, (∀ k, ¬(x k = true ∧ y k = true)) → ∑ l, A l x * B l y ≤ K)
    (hfour : ∀ (i : Fin n) (x y : Fin n → Bool), (∀ k, ¬(x k = true ∧ y k = true)) →
      Δ ≤ (∑ l, A l (Function.update x i true) * B l (Function.update y i false)) +
        (∑ l, A l (Function.update x i false) * B l (Function.update y i true)) -
        (∑ l, A l (Function.update x i false) * B l (Function.update y i false)) -
        (∑ l, A l (Function.update x i true) * B l (Function.update y i true))) :
    n * Δ / (160 * K) ≤ log (1 + 2 * r) := by
  have h := Obstruction.info_obstruction (p := 1) (A := A) (B := B) (w := fun _ _ _ => 1)
    (z := fun _ _ _ => false) hA hB (fun _ _ _ => zero_le_one) (fun _ _ => by simp)
    (fun _ _ _ => by simp [LPPCP.bit]) hK hdisj (fun i x y hxy => by
      have := hfour i x y hxy
      simpa [Obstruction.U, Obstruction.term, LPPCP.bit] using this)
  simpa using h

/-- **Approximate nonnegative rank at relative error `1/(4C)`.** If `S ≤ U ≤ (1 + 1/(4C)) S`
for a nonnegative factorization `U` with `r` terms, then `n / (1280 (C+1)) ≤ log(1 + 2r)`. -/
theorem approx_lower {C r : ℕ} (hC : 0 < C) (A B : Fin r → (Fin n → Bool) → ℝ)
    (hA : ∀ l x, 0 ≤ A l x) (hB : ∀ l y, 0 ≤ B l y)
    (hlo : ∀ x y, smat n C x y ≤ ∑ l, A l x * B l y)
    (hhi : ∀ x y, ∑ l, A l x * B l y ≤ (1 + 1/(4*C)) * smat n C x y) :
    n / (1280 * (C+1)) ≤ log (1 + 2 * r) := by
  have hC' : (1:ℝ) ≤ C := by exact_mod_cast hC
  have h := obstruction_plain (n := n) A B hA hB (K := 2*(C+1)) (Δ := 1/4) (by positivity)
    (fun x y hxy => by
      have := hhi x y; rw [smat_disjoint hxy] at this
      have h2 : (1 + 1/(4*C:ℝ)) * (C+1) ≤ 2*(C+1) := by
        have : 1/(4*C:ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        nlinarith
      linarith)
    (fun i x y hxy => by
      have e10 := hlo (Function.update x i true) (Function.update y i false)
      have e01 := hlo (Function.update x i false) (Function.update y i true)
      have e00 := hhi (Function.update x i false) (Function.update y i false)
      have e11 := hhi (Function.update x i true) (Function.update y i true)
      have v10 : smat n C (Function.update x i true) (Function.update y i false) = C + 1 := by
        rw [smat_update hxy]; simp
      have v01 : smat n C (Function.update x i false) (Function.update y i true) = C + 1 := by
        rw [smat_update hxy]; simp
      have v00 : smat n C (Function.update x i false) (Function.update y i false) = C + 1 := by
        rw [smat_update hxy]; simp
      have v11 : smat n C (Function.update x i true) (Function.update y i true) = C := by
        rw [smat_update hxy]; simp
      rw [v10] at e10; rw [v01] at e01; rw [v00] at e00; rw [v11] at e11
      have hq : (1/4:ℝ) ≤ (C+1) + (C+1) - (1 + 1/(4*C)) * (C+1) - (1 + 1/(4*C)) * C := by
        have : (1/(4*C:ℝ)) * C = 1/4 := by field_simp
        nlinarith
      linarith)
  have he : (n:ℝ) * (1/4) / (160 * (2 * (C+1))) = n / (1280 * (C+1)) := by field_simp; ring
  rw [he] at h; exact h

/-- **The exact nonnegative rank.** A nonnegative factorization of `S` with `r` terms has
`n / (160 (C+1)) ≤ log(1 + 2r)`. -/
theorem exact_lower {C r : ℕ} (A B : Fin r → (Fin n → Bool) → ℝ) (hA : ∀ l x, 0 ≤ A l x)
    (hB : ∀ l y, 0 ≤ B l y) (he : ∀ x y, smat n C x y = ∑ l, A l x * B l y) :
    n / (160 * (C+1)) ≤ log (1 + 2 * r) := by
  have h := obstruction_plain (n := n) A B hA hB (K := C+1) (Δ := 1) (by positivity)
    (fun x y hxy => by rw [← he, smat_disjoint hxy])
    (fun i x y hxy => by
      simp only [← he, smat_update hxy]; simp)
  simpa using h

end Paper.Precision

end Lemmata.BoundedIndependence

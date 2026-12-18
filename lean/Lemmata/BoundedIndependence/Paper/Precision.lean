module

public import Lemmata.BoundedIndependence.Paper.Obstruction
public import Lemmata.BoundedIndependence.LPPCP.Frontier.Equivalence
public import Lemmata.BoundedIndependence.LemmataBridge.Core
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
lemma obstruction_plain {ι : Type} [Fintype ι] (A B : ι → (Fin n → Bool) → ℝ) (hA : ∀ l x, 0 ≤ A l x)
    (hB : ∀ l y, 0 ≤ B l y) {K Δ : ℝ} (hK : 0 < K)
    (hdisj : ∀ x y, (∀ k, ¬(x k = true ∧ y k = true)) → ∑ l, A l x * B l y ≤ K)
    (hfour : ∀ (i : Fin n) (x y : Fin n → Bool), (∀ k, ¬(x k = true ∧ y k = true)) →
      Δ ≤ (∑ l, A l (Function.update x i true) * B l (Function.update y i false)) +
        (∑ l, A l (Function.update x i false) * B l (Function.update y i true)) -
        (∑ l, A l (Function.update x i false) * B l (Function.update y i false)) -
        (∑ l, A l (Function.update x i true) * B l (Function.update y i true))) :
    n * Δ / (160 * K) ≤ log (1 + 2 * Fintype.card ι) := by
  have h := Obstruction.info_obstruction (δ := Fin 1) (A := A) (B := B) (w := fun _ _ _ => 1)
    (z := fun _ _ _ => false) hA hB (fun _ _ _ => zero_le_one) (fun _ _ => by simp)
    (fun _ _ _ => by simp [LPPCP.bit]) hK hdisj (fun i x y hxy => by
      have := hfour i x y hxy
      simpa [Obstruction.U, Obstruction.term, LPPCP.bit] using this)
  simpa using h

/-- **Approximate nonnegative rank at relative error `1/(4C)`.** If `S ≤ U ≤ (1 + 1/(4C)) S`
for a nonnegative factorization `U` with `r` terms, then `n / (1280 (C+1)) ≤ log(1 + 2r)`. -/
theorem approx_lower {C : ℕ} {ι : Type} [Fintype ι] (hC : 0 < C) (A B : ι → (Fin n → Bool) → ℝ)
    (hA : ∀ l x, 0 ≤ A l x) (hB : ∀ l y, 0 ≤ B l y)
    (hlo : ∀ x y, smat n C x y ≤ ∑ l, A l x * B l y)
    (hhi : ∀ x y, ∑ l, A l x * B l y ≤ (1 + 1/(4*C)) * smat n C x y) :
    n / (1280 * (C+1)) ≤ log (1 + 2 * Fintype.card ι) := by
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
theorem exact_lower {C : ℕ} {ι : Type} [Fintype ι] (A B : ι → (Fin n → Bool) → ℝ)
    (hA : ∀ l x, 0 ≤ A l x)
    (hB : ∀ l y, 0 ≤ B l y) (he : ∀ x y, smat n C x y = ∑ l, A l x * B l y) :
    n / (160 * (C+1)) ≤ log (1 + 2 * Fintype.card ι) := by
  have h := obstruction_plain (n := n) A B hA hB (K := C+1) (Δ := 1) (by positivity)
    (fun x y hxy => by rw [← he, smat_disjoint hxy])
    (fun i x y hxy => by
      simp only [← he, smat_update hxy]; simp)
  simpa using h

/-! ### Strong local gap reductions -/

/-- **No small strong local gap reduction.** A strong local gap reduction of `S` with arity `q`,
gap `g`, ranks and dictionary size at most `b` has `n g / (160 (C+1)) ≤ log(1 + 4b(2b+2))`.
Each multiplier of `P` realizes `F_x - c_x` as the mean of a sign: a test of the mixture with its
answer, or one of the constants `±1`; each multiplier of `R` uses the constant `+1`. -/
theorem strong_lower {C : ℕ} {fixed scalar : Bool} {q b : ℕ} {g : ℝ} (hg : 0 < g)
    (h : LPPCP.Frontier.LocalCosts (smat n C) fixed scalar q b g) :
    n * g / (160 * (C+1)) ≤ log (1 + 2 * (2*b) * (2*b+2)) := by
  obtain ⟨m, p, D, E, hm, hp, -, hgap, P, R, hP, hR, -, hid⟩ := h
  obtain ⟨I, _, hI, ⟨PF⟩⟩ := hP
  obtain ⟨J, _, hJ, ⟨RF⟩⟩ := hR
  classical
  let A : I ⊕ J → (Fin n → Bool) → ℝ := Sum.elim PF.left RF.left
  let B : I ⊕ J → (Fin n → Bool) → ℝ := Sum.elim PF.right RF.right
  let w : I ⊕ J → (Fin n → Bool) → (Fin p × Bool) ⊕ Bool → ℝ := fun l x k =>
    match l, k with
    | .inl _, .inl (j, a) => D.weight x j a / 2
    | .inl _, .inr true => (1 - D.cut x) / 2
    | .inl _, .inr false => D.cut x / 2
    | .inr _, .inr true => 1
    | .inr _, _ => 0
  let z : I ⊕ J → (Fin p × Bool) ⊕ Bool → (Fin n → Bool) → Bool := fun _ k y =>
    match k with
    | .inl (j, a) => !(a ^^ D.result (E y) j)
    | .inr s => !s
  have hbit (b' : Bool) : LPPCP.bit (!b') = 2 * LPPCP.val b' - 1 := by
    cases b' <;> simp [LPPCP.bit, LPPCP.val] <;> norm_num
  have hunit (x : Fin n → Bool) : ∑ j, ∑ a, D.weight x j a = 1 := by
    rw [← D.unit x]; exact sum_congr rfl fun j _ => by rw [Fintype.sum_bool]
  -- the inner means
  have hmeanP (i : I) (x y : Fin n → Bool) :
      ∑ k, w (.inl i) x k * LPPCP.bit (z (.inl i) k y) = D.failure x (E y) - D.cut x := by
    have e1 : ∑ k : Fin p × Bool, w (.inl i) x (.inl k) * LPPCP.bit (z (.inl i) (.inl k) y) =
        ∑ k : Fin p × Bool, (D.weight x k.1 k.2 * LPPCP.val (k.2 ^^ D.result (E y) k.1) -
          D.weight x k.1 k.2 / 2) := by
      refine sum_congr rfl fun k _ => ?_
      simp only [w, z]; rw [hbit]; ring
    have e2 : ∑ k : Fin p × Bool, D.weight x k.1 k.2 * LPPCP.val (k.2 ^^ D.result (E y) k.1) =
        D.failure x (E y) := by
      rw [Fintype.sum_prod_type]; rfl
    have e3 : ∑ k : Fin p × Bool, D.weight x k.1 k.2 = 1 := by
      rw [Fintype.sum_prod_type]; exact hunit x
    have e4 : ∑ s : Bool, w (.inl i) x (.inr s) * LPPCP.bit (z (.inl i) (.inr s) y) =
        1/2 - D.cut x := by
      rw [Fintype.sum_bool]; simp only [w, z]; simp [LPPCP.bit]; ring
    rw [Fintype.sum_sum_type, e1, sum_sub_distrib, e2, ← sum_div, e3, e4]; ring
  have hmeanR (j : J) (x y : Fin n → Bool) :
      ∑ k, w (.inr j) x k * LPPCP.bit (z (.inr j) k y) = 1 := by
    rw [Fintype.sum_sum_type, Fintype.sum_bool]; simp [w, z, LPPCP.bit]
  have hfail (x : Fin n → Bool) (v : LPPCP.Cube m) : D.failure x v ≤ 1 := by
    rw [← hunit x]; unfold LPPCP.Frontier.Mixture.failure
    exact sum_le_sum fun j _ => sum_le_sum fun a _ =>
      mul_le_of_le_one_right (D.nonneg x j a) (LPPCP.val_le _)
  have hg1 : g ≤ 1 := by
    have := hgap (fun _ => false) (fun _ => false)
    linarith [hfail (fun _ => false) (fun _ => false), (D.valid (fun _ => false)).1]
  -- the experiment reproduces the matrix
  have hU (x y : Fin n → Bool) : ∑ l, A l x * B l y * ∑ k, w l x k * LPPCP.bit (z l k y) =
      smat n C x y := by
    rw [Fintype.sum_sum_type]
    simp only [A, B, Sum.elim_inl, Sum.elim_inr, hmeanP, hmeanR, mul_one]
    rw [hid x y, PF.expand, RF.expand, sum_mul]
  have hPR (x y : Fin n → Bool) : ∑ l, A l x * B l y = P x y + R x y := by
    rw [Fintype.sum_sum_type]; simp only [A, B, Sum.elim_inl, Sum.elim_inr, PF.expand, RF.expand]
  have hPnn (x y : Fin n → Bool) : 0 ≤ P x y := by
    rw [PF.expand]; exact sum_nonneg fun i _ => mul_nonneg (PF.left_nn i x) (PF.right_nn i y)
  have hRnn (x y : Fin n → Bool) : 0 ≤ R x y := by
    rw [RF.expand]; exact sum_nonneg fun i _ => mul_nonneg (RF.left_nn i x) (RF.right_nn i y)
  have hobs := Obstruction.info_obstruction (A := A) (B := B) (w := w) (z := z)
    (fun l x => by cases l <;> simp [A, PF.left_nn, RF.left_nn])
    (fun l y => by cases l <;> simp [B, PF.right_nn, RF.right_nn])
    (fun l x k => by
      rcases l with i | i <;> rcases k with ⟨j, a⟩ | s
      · exact div_nonneg (D.nonneg x j a) (by norm_num)
      · cases s
        · exact div_nonneg (D.valid x).1 (by norm_num)
        · exact div_nonneg (by linarith [(D.valid x).2]) (by norm_num)
      · exact le_rfl
      · cases s <;> simp [w])
    (fun l x => by
      rcases l with i | i
      · rw [Fintype.sum_sum_type, Fintype.sum_bool]
        simp only [w, Fintype.sum_prod_type, ← sum_div]
        rw [hunit x]; ring
      · rw [Fintype.sum_sum_type, Fintype.sum_bool]; simp [w])
    (fun l x y => by
      rcases l with i | i
      · rw [hmeanP]; linarith [hgap x (E y)]
      · rw [hmeanR]; norm_num)
    (K := (C+1)/g) (by positivity)
    (fun x y hxy => by
      rw [hPR, le_div_iff₀ hg]
      have hs := hid x y; rw [smat_disjoint hxy] at hs
      have hgap' := hgap x (E y)
      nlinarith [hPnn x y, hRnn x y, mul_le_mul_of_nonneg_left hgap' (hPnn x y),
        mul_le_mul_of_nonneg_left hg1 (hRnn x y)])
    (Δ := 1)
    (fun i x y hxy => by
      simp only [Obstruction.U, Obstruction.term, hU, smat_update hxy]; simp)
  have hcard : (Fintype.card (I ⊕ J) : ℝ) ≤ 2*b := by
    rw [Fintype.card_sum]; push_cast
    have h1 : (Fintype.card I : ℝ) ≤ b := by exact_mod_cast hI
    have h2 : (Fintype.card J : ℝ) ≤ b := by exact_mod_cast hJ
    linarith
  have hcard' : (Fintype.card ((Fin p × Bool) ⊕ Bool) : ℝ) ≤ 2*b+2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    push_cast
    have : (p:ℝ) ≤ b := by exact_mod_cast hp
    linarith
  have hmono : log (1 + 2 * Fintype.card (I ⊕ J) * Fintype.card ((Fin p × Bool) ⊕ Bool)) ≤
      log (1 + 2 * (2*b) * (2*b+2)) := by
    apply log_le_log (by positivity)
    have h0 : (0:ℝ) ≤ Fintype.card (I ⊕ J) := by positivity
    have h0' : (0:ℝ) ≤ Fintype.card ((Fin p × Bool) ⊕ Bool) := by positivity
    nlinarith [mul_le_mul hcard hcard' h0' (by positivity : (0:ℝ) ≤ 2*b)]
  have he : (n:ℝ) * 1 / (160 * ((C+1)/g)) = n * g / (160 * (C+1)) := by
    field_simp
  rw [he] at hobs
  exact hobs.trans hmono

/-! ### The coarse approximation -/

lemma common_eq (x y : Fin n → Bool) :
    (common x y : ℝ) = ∑ i, (if x i = true ∧ y i = true then (1:ℝ) else 0) := by
  unfold common; rw [Finset.natCast_card_filter]

/-- `Z = C + 1 + t²` has nonnegative rank at most `1 + n²`. -/
lemma rank_coarse (C : ℕ) :
    Lemmata.ExtendedFormulations.nonnegRank
      (fun x y : Fin n → Bool => (C:ℝ) + 1 + (common x y : ℝ)^2 : Matrix _ _ ℝ) ≤ 1 + n^2 := by
  have h : LPPCP.RankLE (fun x y : Fin n → Bool => (C:ℝ) + 1 + (common x y : ℝ)^2) (1 + n^2) := by
    refine ⟨Option (Fin n × Fin n), inferInstance, by simp [Fintype.card_option]; ring_nf; omega,
      ⟨⟨fun o x => match o with
          | none => (C:ℝ) + 1
          | some (i, j) => if x i = true ∧ x j = true then 1 else 0,
        fun o y => match o with
          | none => 1
          | some (i, j) => if y i = true ∧ y j = true then 1 else 0,
        fun o x => by rcases o with _ | ⟨i, j⟩ <;> simp only <;> (try split_ifs) <;> positivity,
        fun o y => by rcases o with _ | ⟨i, j⟩ <;> simp only <;> (try split_ifs) <;> positivity,
        fun x y => ?_⟩⟩⟩
    rw [Fintype.sum_option, common_eq, sq, sum_mul_sum, Fintype.sum_prod_type]
    simp only [mul_one]
    congr 1
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases hi : x i = true <;> by_cases hj : x j = true <;> by_cases hi' : y i = true <;>
      by_cases hj' : y j = true <;> simp [hi, hj, hi', hj']
  exact LemmataBridge.rankLE_iff.mp h

/-- `2t` has nonnegative rank at most `n`. -/
lemma rank_twice :
    Lemmata.ExtendedFormulations.nonnegRank
      (fun x y : Fin n → Bool => 2 * (common x y : ℝ) : Matrix _ _ ℝ) ≤ n := by
  have h : LPPCP.RankLE (fun x y : Fin n → Bool => 2 * (common x y : ℝ)) n := by
    refine ⟨Fin n, inferInstance, by simp,
      ⟨⟨fun i x => if x i = true then 2 else 0, fun i y => if y i = true then 1 else 0,
        fun i x => by split_ifs <;> norm_num, fun i y => by split_ifs <;> norm_num,
        fun x y => ?_⟩⟩⟩
    rw [common_eq, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases hx : x i = true <;> by_cases hy : y i = true <;> simp [hx, hy]
  exact LemmataBridge.rankLE_iff.mp h

/-- The coarse approximation `Z = S + 2t` has relative error at most `C^(-1/2) + 2/C`. -/
lemma coarse_error {C : ℕ} (hC : 0 < C) (x y : Fin n → Bool) :
    2 * (common x y : ℝ) ≤ (1/sqrt C + 2/C) * smat n C x y := by
  have hC' : (0:ℝ) < C := by exact_mod_cast hC
  have hs := Real.sqrt_pos.mpr hC'
  set t := (common x y : ℝ)
  have hS : smat n C x y = C + (1 - t)^2 := rfl
  have hSC : (C:ℝ) ≤ smat n C x y := by rw [hS]; nlinarith [sq_nonneg (1-t)]
  have h1 : 2 * (t - 1) * sqrt C ≤ (t-1)^2 + C := by
    nlinarith [sq_nonneg (t - 1 - sqrt C), Real.sq_sqrt hC'.le]
  have h2 : 2 * (t - 1) ≤ smat n C x y / sqrt C := by
    rw [le_div_iff₀ hs, hS]; nlinarith
  have h3 : (2:ℝ) ≤ 2 / C * smat n C x y := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hC']; linarith
  have : (1/sqrt C) * smat n C x y = smat n C x y / sqrt C := by ring
  nlinarith

lemma smat_coarse (C : ℕ) (x y : Fin n → Bool) :
    smat n C x y + 2 * (common x y : ℝ) = C + 1 + (common x y : ℝ)^2 := by
  unfold smat; ring

end Paper.Precision

end Lemmata.BoundedIndependence

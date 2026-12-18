module

public import Lemmata.BoundedIndependence.LPPCP.Extension

/-! Fourier inversion, the product kernel for real noise and mixed differences. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset
namespace LPPCP
variable {m : ℕ} {r : ℝ} {f : Cube m → ℝ}

@[simp] lemma all_levels (m : ℕ) : levels m m = univ := by
  ext S; simp only [mem_levels, mem_univ, iff_true]; simpa using card_le_univ S

def densityKernel (r : ℝ) (x y : Cube m) := ∏ i, (1 + r * bit (x i) * bit (y i))

lemma kernel_eq (r : ℝ) (x y : Cube m) :
    densityKernel r x y = ∑ S : Mask m, r^S.card * chi S x * chi S y := by
  simp [densityKernel, prod_one_add, prod_mul_distrib, chi]

lemma noise_avg (r : ℝ) (f : Cube m → ℝ) (x : Cube m) :
    noise r f x = (U m).avg (fun y => densityKernel r x y * f y) := by
  simp only [noise, series, all_levels, kernel_eq, sum_mul, Law.sum, hat, coeff, id_eq]
  apply sum_congr rfl; intro S _
  rw [← Law.smul, ← Law.mul]; exact Law.congr _ fun _ => by ring

lemma kernel_mass (r : ℝ) (x : Cube m) : (U m).avg (densityKernel r x) = 1 := by
  change (U m).avg (fun y => densityKernel r x y) = _
  simp only [kernel_eq, Law.sum, Law.smul]
  rw [sum_eq_single_of_mem ∅ (mem_univ _)]
  · simp [show chi (∅ : Mask m) = fun _ => 1 from funext chi_empty]
  · intro S _ h; rw [U_chi _ h, mul_zero]

lemma kernel_pos (hr : 0 ≤ r) (hr' : r ≤ 1) (x y : Cube m) : 0 ≤ densityKernel r x y := by
  apply prod_nonneg; intro i _; cases x i <;> cases y i <;> norm_num [bit] <;> linarith

lemma noise_bounds (hr : 0 ≤ r) (hr' : r ≤ 1) {a b : ℝ} (hf : ∀ x, a ≤ f x ∧ f x ≤ b)
    (x : Cube m) : a ≤ noise r f x ∧ noise r f x ≤ b := by
  rw [noise_avg]
  have hl := (U m).mono fun y => mul_le_mul_of_nonneg_left (hf y).1 (kernel_pos hr hr' x y)
  have hu := (U m).mono fun y => mul_le_mul_of_nonneg_left (hf y).2 (kernel_pos hr hr' x y)
  rw [Law.mul, kernel_mass, one_mul] at hl hu
  exact ⟨hl,hu⟩

lemma inversion (f : Cube m → ℝ) : series m (hat f) = f := by
  funext x
  have he : noise 1 f x = series m (hat f) x := by simp [noise]
  rw [← he, noise_avg, Law.avg, sum_eq_single_of_mem x (mem_univ _)]
  · have hb (b : Bool) : 1 + bit b * bit b = 2 := by cases b <;> norm_num [bit]
    simp [U, Law.uniform, densityKernel, hb]
  · intro y _ h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    have hz : densityKernel 1 x y = 0 := by
      apply prod_eq_zero (mem_univ i)
      cases h₁ : x i <;> cases h₂ : y i <;> simp_all [bit]
    rw [hz, zero_mul, mul_zero]

lemma parseval (f : Cube m → ℝ) :
    (U m).avg (fun x => f x ^ 2) = ∑ S, hat f S ^ 2 := by
  simpa only [inversion, all_levels] using U_series_sq (k := m) (hat f)

/-- Mixed Fourier projection, including the identity at the empty mask. -/
def diff (S : Mask m) (f : Cube m → ℝ) :=
  series m (fun J => if S ⊆ J then hat f J else 0)

@[simp] lemma diff_empty (f : Cube m → ℝ) : diff ∅ f = f := by simp [diff, inversion]

lemma diff_insert (i : Fin m) (S : Mask m) (f : Cube m → ℝ) (x : Cube m) :
    diff (insert i S) f x = (diff S f x - diff S f (flip i x))/2 := by
  simp only [diff, series, ← sum_sub_distrib, sum_div]
  apply sum_congr rfl; intro J _
  by_cases h : i ∈ J <;> by_cases hs : S ⊆ J <;> simp [chi_flip, h, hs, insert_subset_iff]

/-- The binomial moment identity used after Lemma 6. -/
lemma diff_parseval (k : ℕ) (f : Cube m → ℝ) :
    (U m).avg (fun x => ∑ S ∈ powersetCard k (univ : Mask m), diff S f x ^ 2) =
      ∑ J, (J.card.choose k : ℝ) * hat f J ^ 2 := by
  simp only [Law.sum, diff, U_series_sq, all_levels, ite_pow, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow]
  rw [sum_comm]; apply sum_congr rfl; intro J _
  have he : {S ∈ powersetCard k (univ : Mask m) | S ⊆ J} = powersetCard k J := by
    ext S; simp [mem_powersetCard, and_comm]
  rw [← sum_filter, he, sum_const, card_powersetCard, nsmul_eq_mul]

/-- Repeated high pass `(I - T_r)^l`. -/
def highPass (r : ℝ) (q : Cube m → ℝ) : ℕ → Cube m → ℝ
  | 0 => q
  | l+1 => fun x => highPass r q l x - noise r (highPass r q l) x

lemma hat_sub (f g : Cube m → ℝ) (S : Mask m) :
    hat (fun x => f x - g x) S = hat f S - hat g S := by simp only [hat, coeff, sub_mul, Law.sub]

lemma highPass_hat (r : ℝ) (q : Cube m → ℝ) (l : ℕ) (S : Mask m) :
    hat (highPass r q l) S = (1-r^S.card)^l * hat q S := by
  induction l with
  | zero => simp [highPass]
  | succ l ih => rw [highPass, hat_sub, hat_noise, ih, pow_succ]; ring

lemma highPass_bound (hr : 0 ≤ r) (hr' : r ≤ 1) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (l : ℕ)
    (x : Cube m) : |highPass r f l x| ≤ 2^l := by
  induction l generalizing x with
  | zero => simp [highPass, abs_of_nonneg (hf x).1, (hf x).2]
  | succ l ih =>
    have he := noise_bounds hr hr' (fun y => abs_le.mp (ih y)) x
    rw [highPass, pow_succ]
    exact (abs_sub _ _).trans (by linarith [ih x, abs_le.mpr he])
end LPPCP

module

public import Lemmata.BoundedIndependence.LPPCP.Basic

/-! Fourier degree, moment matching, and orthogonal projection. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset
open scoped symmDiff
namespace LPPCP
variable {m k l t : ℕ} {A : Mask m} {f g : Cube m → ℝ}

/-- The linear span of characters supported in `A` of degree at most `k`. -/
inductive Poly (A : Mask m) (k : ℕ) : (Cube m → ℝ) → Prop
  | char (S : Mask m) (hs : S ⊆ A) (hk : S.card ≤ k) : Poly A k (chi S)
  | add {f g : Cube m → ℝ} : Poly A k f → Poly A k g → Poly A k (fun x => f x + g x)
  | scale (a : ℝ) {f : Cube m → ℝ} : Poly A k f → Poly A k (fun x => a * f x)

abbrev Low (k : ℕ) (f : Cube m → ℝ) := Poly univ k f

namespace Poly
lemma const (c : ℝ) : Poly A k (fun _ => c) := by
  simpa using (Poly.char (A := A) (k := k) ∅ (empty_subset _) (by simp)).scale c

lemma sub (hf : Poly A k f) (hg : Poly A k g) : Poly A k (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add (hg.scale (-1))

lemma sum {ι : Type} (s : Finset ι) (v : ι → Cube m → ℝ)
    (h : ∀ i ∈ s, Poly A k (v i)) : Poly A k (fun x => ∑ i ∈ s, v i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (A := A) (k := k) 0)
  | @insert i s hi ih =>
    simp_rw [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma mul (hf : Poly A k f) (hg : Poly A l g) : Poly A (k+l) (fun x => f x * g x) := by
  induction hf with
  | add _ _ h₁ h₂ => simp_rw [add_mul]; exact h₁.add h₂
  | scale a _ h => simp_rw [mul_assoc]; exact h.scale a
  | char S hs hk =>
    induction hg with
    | add _ _ h₁ h₂ => simp_rw [mul_add]; exact h₁.add h₂
    | scale a _ h => simp_rw [mul_left_comm (chi S _) a]; exact h.scale a
    | char T ht hl =>
      simp_rw [chi_mul]
      apply Poly.char _ _ ((sd_card _ _).trans (Nat.add_le_add hk hl))
      intro i hi
      exact (mem_symmDiff.mp hi).elim (fun h => hs h.1) (fun h => ht h.1)

lemma sq (hf : Poly A k f) : Poly A (2*k) (fun x => f x ^ 2) := by
  simpa [two_mul, pow_two] using hf.mul hf

lemma match_avg {X : Type} [Fintype X] {μ : Law X} {w : X → Cube m}
    (hf : Poly A k f) (hw : UniformTo μ w t) (hkt : k ≤ t) :
    μ.avg (fun x => f (w x)) = (U m).avg f := by
  induction hf with
  | char S _ hk =>
    by_cases h : S = ∅
    · subst S; change μ.avg (fun x => chi ∅ (w x)) = (U m).avg (fun x => chi ∅ x); simp
    · exact (hw S (hk.trans hkt) h).trans (U_chi S h).symm
  | add _ _ h₁ h₂ => rw [Law.add, Law.add, h₁, h₂]
  | scale _ _ h => rw [Law.smul, Law.smul, h]
end Poly

def levels (m k : ℕ) : Finset (Mask m) := univ.filter (fun S => S.card ≤ k)
@[simp] lemma mem_levels {S : Mask m} : S ∈ levels m k ↔ S.card ≤ k := by simp [levels]

def series (k : ℕ) (a : Mask m → ℝ) (x : Cube m) := ∑ S ∈ levels m k, a S * chi S x

lemma series_low (k : ℕ) (a : Mask m → ℝ) : Low k (series k a) :=
  Poly.sum _ (fun S x => a S * chi S x) fun S h =>
    (Poly.char S (subset_univ _) (mem_levels.mp h)).scale _

variable {X : Type} [Fintype X] {μ : Law X} {w : X → Cube m}

def coeff (μ : Law X) (w : X → Cube m) (f : X → ℝ) (S : Mask m) :=
  μ.avg fun x => f x * chi S (w x)

def hat (f : Cube m → ℝ) := coeff (U m) id f

lemma avg_series (μ : Law X) (w : X → Cube m) (f : X → ℝ) (k : ℕ) (a : Mask m → ℝ) :
    μ.avg (fun x => f x * series k a (w x)) = ∑ S ∈ levels m k, a S * coeff μ w f S := by
  simp only [series, mul_sum, Law.sum, coeff]
  apply sum_congr rfl
  intro i _
  rw [← Law.smul]
  exact μ.congr fun x => by ring

lemma coeff_series (hw : UniformTo μ w t) (ht : 2*k ≤ t) (a : Mask m → ℝ)
    (S : Mask m) (hs : S ∈ levels m k) :
    coeff μ w (fun x => series k a (w x)) S = a S := by
  have he := avg_series μ w (fun x => chi S (w x)) k a
  simp only [coeff] at *
  simp_rw [mul_comm (series k a _) (chi S _)]
  rw [he, sum_eq_single_of_mem S hs]
  · rw [hw.orth S S (by have := mem_levels.mp hs; omega)]; simp
  · intro T hT hn
    have h₁ := mem_levels.mp hT
    have h₂ := mem_levels.mp hs
    rw [hw.orth S T (by omega), ite_eq_right (Ne.symm hn), mul_zero]

lemma avg_product_series (hw : UniformTo μ w t) (ht : 2*k ≤ t) (a b : Mask m → ℝ) :
    μ.avg (fun x => series k a (w x) * series k b (w x)) = ∑ S ∈ levels m k, b S * a S := by
  rw [avg_series μ w (fun x => series k a (w x))]
  exact sum_congr rfl fun S hS => by rw [coeff_series hw ht a S hS]

lemma U_series_sq (a : Mask m → ℝ) :
    (U m).avg (fun x => series k a x ^ 2) = ∑ S ∈ levels m k, a S ^ 2 := by
  simp only [pow_two]
  exact avg_product_series (uniform_full m (2*k)) le_rfl a a

lemma bessel (hw : UniformTo μ w t) (ht : 2*k ≤ t) (f : X → ℝ) :
    ∑ S ∈ levels m k, coeff μ w f S ^ 2 ≤ μ.avg (fun x => f x ^ 2) := by
  let a := coeff μ w f
  have h : 0 ≤ μ.avg (fun x => f x ^ 2 - 2 * (f x * series k a (w x)) +
      series k a (w x) * series k a (w x)) := μ.pos fun x => by
    nlinarith [sq_nonneg (f x - series k a (w x))]
  rw [Law.add, Law.sub, Law.smul, avg_series, avg_product_series hw ht] at h
  simp only [a, ← pow_two] at h
  linarith

lemma Poly.proj_pair (hg : Low k g) (f : Cube m → ℝ) :
    (U m).avg (fun x => (f x - series k (hat f) x) * g x) = 0 := by
  induction hg with
  | char S _ hk =>
    simp_rw [sub_mul, Law.sub]
    exact sub_eq_zero.mpr (coeff_series (uniform_full m (2*k)) le_rfl (hat f) S
      (mem_levels.mpr hk)).symm
  | add _ _ h₁ h₂ => simp_rw [mul_add, Law.add, h₁, h₂, add_zero]
  | scale a _ h => simp_rw [mul_left_comm (f _ - _) a, Law.smul, h, mul_zero]

lemma proj_error (hg : Low k g) (f : Cube m → ℝ) :
    (U m).avg (fun x => (series k (hat f) x - g x)^2) ≤ (U m).avg (fun x => (f x - g x)^2) := by
  have h := ((series_low k (hat f)).sub hg).proj_pair f
  rw [← add_zero ((U m).avg _), ← mul_zero (2:ℝ), ← h, ← Law.smul, ← Law.add]
  apply Law.mono
  intro x
  nlinarith [sq_nonneg (f x - series k (hat f) x)]

/-- Full noise operator (coefficients on all subsets, not just a cutoff). -/
def noise (θ : ℝ) (h : Cube m → ℝ) := series m (fun S => θ^S.card * hat h S)

lemma hat_noise (θ : ℝ) (h : Cube m → ℝ) (S : Mask m) :
    hat (noise θ h) S = θ^S.card * hat h S := by
  have hs : S ∈ levels m m := mem_levels.mpr (by simpa using card_le_univ S)
  exact coeff_series (uniform_full m (2*m)) le_rfl (fun T => θ^T.card * hat h T) S hs

/-- The only approximation input for the signed test: a finite form of Lemma 4. -/
def SquareApprox (m D : ℕ) (θ ε : ℝ) : Prop :=
  ∀ h : Cube m → ℝ, (∀ x, 0 ≤ h x ∧ h x ≤ 1) →
    ∃ Q : Cube m → ℝ, Low D Q ∧ (U m).avg (fun x => (noise θ h x - Q x ^ 2)^2) ≤ ε^2

end LPPCP

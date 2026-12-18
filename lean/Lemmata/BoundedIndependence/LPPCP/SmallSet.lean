module

public import Lemmata.BoundedIndependence.LPPCP.Square

/-! A small-set inequality, used to control all the normalized derivative blocks at
once. It is proved directly on a Walsh expansion with values in `[0,1]`. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset Real
namespace LPPCP
variable {m : ℕ} {a : ℝ}

private lemma root_tangent {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2) :
    √x ≤ (1+x)/2 - (x-1)^2/16 := by
  have he := Real.sq_sqrt hx
  have h : (√x + 1)^2 ≤ 8 := by nlinarith [sq_nonneg (√x - 1)]
  have he' : (x-1)^2 = (√x-1)^2 * (√x+1)^2 := by rw [← mul_pow]; congr 1; nlinarith
  rw [he']; nlinarith only [he, mul_le_mul_of_nonneg_left h (sq_nonneg (√x-1))]

private lemma small_tangent (ha : 0 ≤ a) (ha' : a ≤ 1/2) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2) :
    x^(1-a) ≤ (1-2*a)*x + (2*a)*((1+x)/2 - (x-1)^2/16) := by
  apply le_trans _ (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (root_tangent hx hx')
    (show 0 ≤ 2*a by linarith)))
  rcases hx.eq_or_lt with he|hp
  · rw [← he, zero_rpow (by linarith), sqrt_zero]; ring_nf; exact le_rfl
  have h := (convexOn_rpow_left hp).2 (Set.mem_univ (1:ℝ)) (Set.mem_univ (1/2:ℝ))
    (show 0 ≤ 1-2*a by linarith) (show 0 ≤ 2*a by linarith) (by linarith)
  simp only [smul_eq_mul, rpow_one, ← sqrt_eq_rpow] at h
  rwa [show (1-2*a)*1+2*a*(1/2) = 1-a by ring] at h

private lemma small_symmetric (ha : 0 ≤ a) (ha' : a ≤ 1/2) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    let x := (1+t)^(1-a)
    let y := (1-t)^(1-a)
    (x+y)^2 + (a/16)*(x-y)^2 ≤ 4 := by
  intro x y
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := rpow_nonneg (by linarith) _
  have h₁ : x+y ≤ 2-a*t^2/4 := by
    unfold x y
    linarith only [small_tangent ha ha' (show 0 ≤ 1+t by linarith) (by linarith),
      small_tangent ha ha' (show 0 ≤ 1-t by linarith) (by linarith)]
  have h₂ : x-y ≤ 2*t := by
    unfold x y
    linarith [rpow_le_self_of_one_le (show 1 ≤ 1+t by linarith) (show 1-a ≤ 1 by linarith),
      self_le_rpow_of_le_one (show 0 ≤ 1-t by linarith) (by linarith) (show 1-a ≤ 1 by linarith)]
  have h₃ : y ≤ x := rpow_le_rpow (by linarith) (by linarith) (by linarith)
  have h₄ : (x+y)^2 ≤ 2*(x+y) := by nlinarith [mul_nonneg ha (sq_nonneg t)]
  nlinarith only [h₁,h₄,mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sub_nonneg.mpr h₃) h₂ 2) ha, mul_nonneg ha (sq_nonneg t)]

private lemma small_pair (ha : 0 ≤ a) (ha' : a ≤ 1/2) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x^(1-a)+y^(1-a))^2 + (a/16)*(x^(1-a)-y^(1-a))^2 ≤ 4*(((x+y)/2)^(1-a))^2 := by
  wlog h : y ≤ x generalizing x y
  · have hh := this hy hx (le_of_not_ge h); rw [add_comm y x] at hh; linarith
  let c := (x+y)/2
  by_cases hc : c = 0
  · unfold c at hc
    have hx' : x = 0 := by linarith
    have hy' : y = 0 := by linarith
    simp [hx', hy', zero_rpow (show 1-a ≠ 0 by linarith)]
  have hp : 0 < c := (show 0 ≤ c by unfold c; positivity).lt_of_ne (Ne.symm hc)
  let t := (x-y)/(2*c)
  have ht : 0 ≤ t := div_nonneg (by linarith) (by positivity)
  have ht' : t ≤ 1 := (div_le_one (by positivity)).mpr (by unfold c; linarith)
  have he : x^(1-a) = c^(1-a)*(1+t)^(1-a) := by
    rw [← Real.mul_rpow hp.le (by linarith), show c*(1+t) = x by unfold t; field_simp; unfold c; ring]
  have he' : y^(1-a) = c^(1-a)*(1-t)^(1-a) := by
    rw [← Real.mul_rpow hp.le (by linarith), show c*(1-t) = y by unfold t; field_simp; unfold c; ring]
  rw [he,he', ← mul_add, ← mul_sub, mul_pow, mul_pow (c^(1-a)),
    mul_left_comm (a/16), ← mul_add]
  exact (mul_le_mul_of_nonneg_left (small_symmetric ha ha' ht ht') (sq_nonneg _)).trans_eq (mul_comm _ _)

def walsh (A : Mask m) (c : Mask m → ℝ) (x : Cube m) := ∑ S ∈ A.powerset, c S * chi S x

def energy (A : Mask m) (q : ℝ) (c : Mask m → ℝ) := ∑ S ∈ A.powerset, q^S.card * (c S)^2

private lemma split_walsh {i : Fin m} {A : Mask m} (hi : i ∉ A) (c : Mask m → ℝ)
    (x : Cube m) (b : Bool) :
    walsh A (fun S => c S + bit b * c (insert i S)) x =
      walsh (insert i A) c (Function.update x i b) := by
  unfold walsh; rw [sum_powerset_insert hi, ← sum_add_distrib]
  apply sum_congr rfl; intro S hs
  have hn : i ∉ S := fun h => hi (mem_powerset.mp hs h)
  have he : chi S (Function.update x i b) = chi S x := by
    apply prod_congr rfl; intro j hj
    rw [Function.update_of_ne (by rintro rfl; contradiction : j ≠ i)]
  rw [show chi (insert i S) (Function.update x i b) =
    bit (Function.update x i b i) * chi S (Function.update x i b) from prod_insert hn,
    Function.update_self, he]; ring

lemma weighted_cs {ι : Type} (s : Finset ι) (w f g : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * (f i * g i))^2 ≤ (∑ i ∈ s, w i * f i ^ 2) * ∑ i ∈ s, w i * g i ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun i => √(w i)*f i) (fun i => √(w i)*g i)
  have he (i) (hi : i ∈ s) : √(w i)*f i*(√(w i)*g i) = w i*(f i*g i) := by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (hw i hi)]
  rw [sum_congr rfl he] at h
  simp only [mul_pow] at h
  exact h.trans_eq (congrArg₂ (· * ·) (sum_congr rfl fun i hi => by rw [sq_sqrt (hw i hi)])
    (sum_congr rfl fun i hi => by rw [sq_sqrt (hw i hi)]))

private lemma energy_split {i : Fin m} {A : Mask m} (hi : i ∉ A) (c : Mask m → ℝ) (q : ℝ) :
    let p := fun S => c S + c (insert i S)
    let n := fun S => c S - c (insert i S)
    4*energy (insert i A) q c = (1+q)*(energy A q p + energy A q n) +
      2*(1-q)*(∑ S ∈ A.powerset, q^S.card * (p S * n S)) := by
  intro p n; unfold energy
  rw [sum_powerset_insert hi]
  simp only [← sum_add_distrib, mul_sum]
  apply sum_congr rfl; intro S hs
  have hn : i ∉ S := fun h => hi (mem_powerset.mp hs h)
  rw [card_insert_of_notMem hn, pow_succ]; unfold p n; ring

/-- Small-set expansion by peeling off one sign. Returns the mean bound as part of
the induction; the input polynomial need not be homogeneous. -/
theorem small_set (ha : 0 ≤ a) (ha' : a ≤ 1/2) (A : Mask m) (c : Mask m → ℝ)
    (h : ∀ x, 0 ≤ walsh A c x ∧ walsh A c x ≤ 1) :
    (0 ≤ c ∅ ∧ c ∅ ≤ 1) ∧ energy A (a/16) c ≤ (c ∅ ^ (1-a))^2 := by
  induction A using Finset.induction_on generalizing c with
  | empty =>
    have he : 0 ≤ c ∅ ∧ c ∅ ≤ 1 := by simpa [walsh] using h (fun _ => false)
    refine ⟨he,?_⟩
    simpa [energy] using pow_le_pow_left₀ he.1 (self_le_rpow_of_le_one he.1 he.2
      (show 1-a ≤ 1 by linarith)) 2
  | @insert i A hi ih =>
    let p := fun S => c S + c (insert i S)
    let n := fun S => c S - c (insert i S)
    have hs (b : Bool) (x : Cube m) := h (Function.update x i b)
    simp_rw [← split_walsh hi] at hs
    obtain ⟨hp,ep⟩ := ih p (by simpa [p,bit] using hs false)
    obtain ⟨hn,en⟩ := ih n (by simpa [n,bit,sub_eq_add_neg] using hs true)
    have he : (p ∅+n ∅)/2 = c ∅ := by unfold p n; ring
    refine ⟨by constructor <;> linarith [hp.1, hp.2, hn.1, hn.2],?_⟩
    have hc := weighted_cs A.powerset (fun S => (a/16)^S.card) p n (fun _ _ => by positivity)
    have hs' := hc.trans (mul_le_mul ep en (sum_nonneg fun _ _ => by positivity) (sq_nonneg _))
    rw [← mul_pow] at hs'
    have hp' := rpow_nonneg hp.1 (1-a)
    have hn' := rpow_nonneg hn.1 (1-a)
    have hu := le_of_sq_le_sq hs' (mul_nonneg hp' hn')
    have hh := small_pair ha ha' hp.1 hn.1
    rw [he] at hh
    have ht := energy_split hi c (a/16)
    linarith only [ht,hh, mul_le_mul_of_nonneg_left (add_le_add ep en) (by positivity : 0 ≤ 1+a/16),
      mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ 2*(1-a/16))]
end LPPCP

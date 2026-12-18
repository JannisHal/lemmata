module

public import Lemmata.BoundedIndependence.LPPCP.Noise
public import Mathlib.Data.Nat.Choose.Bounds

/-! Lemma 4 from two separate finite estimates. The constants are deliberately slack.
Instead of binomial expansion of `I-(I-T)^l`, approximate one correction at a time.
Consequently only the one real radius `r` is needed from the complex-analytic lemma. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset Real
namespace LPPCP
variable {m k l D : ℕ} {r θ C e ε : ℝ} {q : Cube m → ℝ}

/-- Lemma 6 at just one order, with `C = 4 Bθ k` in the draft. -/
def MixedBound (m k : ℕ) (θ C : ℝ) : Prop :=
  ∀ h : Cube m → ℝ, (∀ x, 0 ≤ h x ∧ h x ≤ 1) → ∀ x,
    ∑ S ∈ powersetCard k (univ : Mask m), diff S (fun z => √(noise θ h z)) x ^ 2 ≤ C^(2*k)

/-- Lemma 7, with fourth powers rather than fourth roots. -/
def NoiseApprox (m D : ℕ) (r e : ℝ) : Prop :=
  ∀ f : Cube m → ℝ, ∃ H, Low D H ∧
    (U m).avg (fun x => (noise r f x - H x)^4) ≤ e^4 * (U m).avg (fun x => f x ^ 4)

private lemma power_choose (j k : ℕ) :
    (j:ℝ)^k ≤ (2*k:ℝ)^k * (1 + (j.choose k:ℝ)) := by
  by_cases hj : j ≤ 2*k
  · apply le_trans (b := (2*k:ℝ)^k)
    · exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hj) _
    · exact le_mul_of_one_le_right (by positivity) (by simp)
  have he : ((j+1-k:ℕ):ℝ)^k ≤ (j.choose k:ℝ) * k.factorial :=
    (div_le_iff₀ (by exact_mod_cast k.factorial_pos : (0:ℝ) < k.factorial)).mp (Nat.pow_le_choose k j)
  have hf : (k.factorial:ℝ) ≤ (k:ℝ)^k := by exact_mod_cast Nat.factorial_le_pow k
  calc
    _ ≤ (2 * ((j+1-k:ℕ):ℝ))^k := pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast (show j ≤ 2 * (j+1-k) by omega)) _
    _ ≤ 2^k * ((j.choose k:ℝ) * (k:ℝ)^k) := by
      rw [mul_pow]; gcongr; exact he.trans (by gcongr)
    _ ≤ _ := by rw [mul_pow]; nlinarith only [show (0:ℝ) ≤ 2^k*(k:ℝ)^k by positivity]

private lemma multiplier (hr : 0 ≤ r) (hr' : r ≤ 1) (j k : ℕ) :
    (1-r^j)^k ≤ ((1-r)*(2*k:ℝ))^k * (1 + (j.choose k:ℝ)) := by
  have he := one_add_mul_le_pow (show -2 ≤ r-1 by linarith) j
  rw [show 1+(r-1) = r by ring] at he
  calc
    _ ≤ ((1-r)*j)^k := pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ hr hr')) (by linarith) _
    _ = (1-r)^k * (j:ℝ)^k := mul_pow ..
    _ ≤ _ := by
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left (power_choose j k) (pow_nonneg (by linarith) _)

/-- Binomial Sobolev bound directly in the high-pass multiplier. -/
lemma highPass_second (hr : 0 ≤ r) (hr' : r ≤ 1) (hC : 1 ≤ C)
    (hsmall : (1-r)*(2*(↑(2*l):ℝ))*C^2 ≤ 1/32)
    (hq : ∀ x, 0 ≤ q x ∧ q x ≤ 1)
    (hd : ∀ x, ∑ S ∈ powersetCard (2*l) (univ : Mask m), diff S q x ^ 2 ≤ C^(2*(2*l))) :
    (U m).avg (fun x => highPass r q l x ^ 2) ≤ 2*(1/32:ℝ)^(2*l) := by
  have h₁ := unit_second (U m) hq
  rw [parseval] at h₁
  have h₂ := (U m).bound hd
  rw [diff_parseval, pow_mul] at h₂
  let P := (1-r)*(2*(↑(2*l):ℝ))
  have hp : 0 ≤ P := mul_nonneg (by linarith) (by positivity)
  have h₃ : (∑ J, (1+(J.card.choose (2*l):ℝ)) * hat q J ^ 2) ≤ 2*(C^2)^(2*l) := by
    simp only [add_mul, one_mul, sum_add_distrib]
    linarith only [h₁,h₂,one_le_pow₀ (one_le_pow₀ hC (n := 2)) (n := 2*l)]
  rw [parseval]
  calc
    _ ≤ ∑ J, P^(2*l) * ((1+(J.card.choose (2*l):ℝ)) * hat q J ^ 2) := by
      apply sum_le_sum; intro J _
      rw [highPass_hat, mul_pow, ← pow_mul, Nat.mul_comm l, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (multiplier hr hr' _ _) (sq_nonneg _)
    _ ≤ P^(2*l) * (2*(C^2)^(2*l)) := by rw [← mul_sum]; gcongr
    _ = 2*(P*C^2)^(2*l) := by rw [mul_pow P (C^2)]; ring
    _ ≤ _ := by gcongr

lemma highPass_fourth (hr : 0 ≤ r) (hr' : r ≤ 1) (hC : 1 ≤ C)
    (hsmall : (1-r)*(2*(↑(2*l):ℝ))*C^2 ≤ 1/32)
    (hq : ∀ x, 0 ≤ q x ∧ q x ≤ 1)
    (hd : ∀ x, ∑ S ∈ powersetCard (2*l) (univ : Mask m), diff S q x ^ 2 ≤ C^(2*(2*l))) :
    (U m).avg (fun x => highPass r q l x ^ 4) ≤ 2*(1/256:ℝ)^l := by
  have h₂ := highPass_second hr hr' hC hsmall hq hd
  calc
    _ ≤ (U m).avg (fun x => ((2:ℝ)^l)^2 * highPass r q l x ^ 2) := by
      apply Law.mono; intro x
      have he := pow_le_pow_left₀ (abs_nonneg _) (highPass_bound hr hr' hq l x) 2
      rw [sq_abs] at he
      exact (show highPass r q l x ^ 4 = _ from by ring).trans_le
        (mul_le_mul_of_nonneg_right he (sq_nonneg (highPass r q l x)))
    _ ≤ ((2:ℝ)^l)^2 * (2*(1/32:ℝ)^(2*l)) := by rw [Law.smul]; gcongr
    _ = _ := by rw [← pow_mul, Nat.mul_comm l, pow_mul, pow_mul (1/32:ℝ), mul_left_comm, ← mul_pow]; norm_num

private lemma fourth_add (u v : ℝ) : (u+v)^4 ≤ 8*(u^4+v^4) := by
  have h : (u+v)^2 ≤ 2*(u^2+v^2) := by nlinarith [sq_nonneg (u-v)]
  nlinarith only [pow_le_pow_left₀ (sq_nonneg _) h 2, sq_nonneg (u^2-v^2)]

private lemma fourth_avg (f g : Cube m → ℝ) :
    (U m).avg (fun x => (f x + g x)^4) ≤
      8*((U m).avg (fun x => f x ^ 4) + (U m).avg (fun x => g x ^ 4)) := by
  rw [← Law.add, ← Law.smul]; exact Law.mono _ fun _ => fourth_add ..

lemma approximate_corrections (hr : 0 ≤ r) (hr' : r ≤ 1) (hN : NoiseApprox m D r e)
    (hq : ∀ x, 0 ≤ q x ∧ q x ≤ 1) (l : ℕ) :
    ∃ Q, Low D Q ∧ (U m).avg (fun x => (q x - highPass r q l x - Q x)^4) ≤ 32^l * e^4 := by
  induction l with
  | zero => exact ⟨_, Poly.const 0, by simp [highPass]; positivity⟩
  | succ l ih =>
    obtain ⟨Q,hQ,h₁⟩ := ih
    obtain ⟨H,hH,h₂⟩ := hN (highPass r q l)
    refine ⟨_,hQ.add hH,?_⟩
    have hp : (U m).avg (fun x => highPass r q l x ^ 4) ≤ (32:ℝ)^l := by
      apply Law.bound; intro x
      calc
        _ = |highPass r q l x|^4 := by rw [show 4 = 2*2 by rfl, pow_mul, pow_mul, sq_abs]
        _ ≤ ((2:ℝ)^l)^4 := pow_le_pow_left₀ (abs_nonneg _) (highPass_bound hr hr' hq l x) _
        _ ≤ _ := by rw [← pow_mul, Nat.mul_comm, pow_mul]; gcongr; norm_num
    have he (x) : q x - highPass r q (l+1) x - (Q x + H x) =
        (q x - highPass r q l x - Q x) + (noise r (highPass r q l) x - H x) := by rw [highPass]; ring
    simp_rw [he]
    apply le_trans (fourth_avg (fun x => q x - highPass r q l x - Q x)
      (fun x => noise r (highPass r q l) x - H x))
    rw [pow_succ]
    nlinarith only [h₁, h₂.trans (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ e^4)),
      show 0 ≤ (32:ℝ)^l * e^4 by positivity]

lemma square_error (hq : ∀ x, 0 ≤ q x ∧ q x ≤ 1) (Q : Cube m → ℝ)
    (h : (U m).avg (fun x => (q x-Q x)^4) ≤ 24*(1/256:ℝ)^l) :
    (U m).avg (fun x => (q x ^ 2 - Q x ^ 2)^2) ≤ (10*(1/4:ℝ)^l)^2 := by
  have h₂ : (U m).avg (fun x => (q x-Q x)^2) ≤ 5*(1/16:ℝ)^l := by
    have hc := (U m).cs (fun x => (q x-Q x)^2) (fun _ => 1)
    simp only [mul_one, one_pow, Law.const, ← pow_mul, show 2*2 = 4 by rfl] at hc
    have he : ((1/16:ℝ)^l)^2 = (1/256:ℝ)^l := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
    nlinarith only [hc,h,he,show (0:ℝ) ≤ (1/16:ℝ)^l by positivity, show (0:ℝ) ≤ (1/256:ℝ)^l by positivity]
  have hp (x : Cube m) : (q x ^ 2 - Q x ^ 2)^2 ≤ 8*(q x-Q x)^2 + 2*(q x-Q x)^4 := by
    have hq' : q x ^ 2 ≤ 1 := by nlinarith [(hq x).1, (hq x).2]
    nlinarith only [mul_le_mul_of_nonneg_right hq' (sq_nonneg (q x-Q x)),
      sq_nonneg ((q x-Q x)*(2*q x + (q x-Q x)))]
  have ha := (U m).mono hp
  rw [Law.add, Law.smul, Law.smul] at ha
  rw [mul_pow, ← pow_mul, Nat.mul_comm l, pow_mul (1/4:ℝ)]
  norm_num
  linarith only [ha,h,h₂, pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/256)
    (by norm_num : (1/256:ℝ) ≤ 1/16) l, show 0 ≤ (1/16:ℝ)^l by positivity]

/-- The full reduction of square approximation to the two estimates of Section 3. -/
theorem square_of_estimates (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hC : 1 ≤ C) (hsmall : (1-r)*(2*(↑(2*l):ℝ))*C^2 ≤ 1/32)
    (hd : MixedBound m (2*l) θ C) (hn : NoiseApprox m D r e)
    (he : 0 ≤ e) (he' : e ≤ (1/16:ℝ)^l) (hε : 10*(1/4:ℝ)^l ≤ ε) :
    SquareApprox m D θ ε := by
  intro h hh
  let q := fun x => √(noise θ h x)
  have hu := noise_bounds hθ hθ' hh
  have hq (x) : 0 ≤ q x ∧ q x ≤ 1 := ⟨sqrt_nonneg _, sqrt_le_one.mpr (hu x).2⟩
  have h₁ := highPass_fourth hr hr' hC hsmall hq (hd h hh)
  obtain ⟨Q,hQ,h₂⟩ := approximate_corrections hr hr' hn hq l
  have h₃ : (32:ℝ)^l * e^4 ≤ (1/256:ℝ)^l := by
    apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he he' 4) (by positivity : (0:ℝ) ≤ 32^l))
    rw [← pow_mul, Nat.mul_comm l, pow_mul, ← mul_pow]
    gcongr; norm_num
  have h₄ := fourth_avg (highPass r q l) (fun x => q x - highPass r q l x - Q x)
  have heq (x) : highPass r q l x + (q x - highPass r q l x - Q x) = q x - Q x := by ring
  simp_rw [heq] at h₄
  have h₅ := square_error (l := l) hq Q (by linarith only [h₄, h₁, h₂.trans h₃])
  have heq' (x) : q x ^ 2 = noise θ h x := Real.sq_sqrt (hu x).1
  simp_rw [heq'] at h₅
  exact ⟨Q,hQ,h₅.trans (pow_le_pow_left₀ (by positivity) hε 2)⟩
end LPPCP

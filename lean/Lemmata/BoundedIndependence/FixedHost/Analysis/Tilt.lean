module

public import Lemmata.BoundedIndependence.FixedHost.Analysis.Clock
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank
open Finset
open scoped BigOperators symmDiff

variable {I : Type} [DecidableEq I] [Fintype I]

open Real (exp)

lemma tilt_left {h : ℝ} (_hh : 0 ≤ h) (hh' : h ≤ 1/2) :
    1 ≤ exp (h + 2*h^2) * (1-h) := by
  have hp := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (h+2*h^2))
    (show 0 ≤ 1-h by linarith)
  nlinarith [mul_nonneg (sq_nonneg h) (show 0 ≤ 1-2*h by linarith)]

lemma tilt_right {h : ℝ} (hh : 0 ≤ h) : exp (h-h^2) ≤ 1+h := by
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-(h-h^2)))
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  have hp := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(h-h^2)))
    (show 0 ≤ 1+h by linarith)
  nlinarith [mul_nonneg hh (sq_nonneg h)]

lemma tilt_coeff {a h L : ℝ} (ha : a^2 ≤ 1) (hh : 0 ≤ h) (hh' : h ≤ 1/2) (k : ℕ) :
    (if (k:ℝ) ≤ L then √((1-a^2)^k) else 0)^2 ≤
      exp (L*(h+2*h^2)) * ((1-h)*(1-a^2))^k := by
  have hv := sub_nonneg.mpr ha
  have hu : 0 ≤ 1-h := by linarith
  split
  next hk =>
    rw [Real.sq_sqrt (pow_nonneg hv _),mul_pow,← mul_assoc]
    refine le_mul_of_one_le_left (pow_nonneg hv _) ?_
    have he := one_le_pow₀ (tilt_left hh hh') (n := k)
    rw [mul_pow,← Real.exp_nat_mul] at he
    exact he.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk (by positivity))) (by positivity))
  · rw [zero_pow (by decide : 2 ≠ 0)]
    positivity

lemma tilt_markov {a b h r L : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b) (_hh : 0 ≤ h)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : b*r ≤ a*h) (k : ℕ) (hk : L < k) :
    exp (L*(r-r^2)) * (1-rho b^2)^k ≤ (1-rho b^2+2*a*h)^k := by
  have hv := sub_nonneg.mpr (rho_sq hb)
  have he : exp (L*(r-r^2)) ≤ (1+r)^k := by
    refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le (tilt_right hr) k)
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right hk.le (by nlinarith)
  refine (mul_le_mul_of_nonneg_right he (pow_nonneg hv _)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity)
    (by nlinarith [mul_le_mul_of_nonneg_right (rho_upper b) hr]) _

/-- An exponential moment bound tested after every future noise step. -/
def Smooth (F : Frame I) (a L : ℝ) (U : Field I) : Prop :=
  ∀ b : ℝ, 0 ≤ b → ∀ h : ℝ, 0 ≤ h → h ≤ 1/2 → ∀ x : Cube I,
    F.bump (rho b) (1-rho b^2+2*a*h) x ≤ exp (L*(h+2*h^2)) * heat b U x

lemma smooth_cut {a L : ℝ} (ha : 0 ≤ a) (F : Frame I) {U : Field I}
    (hu : ∀ x, F.mass x ≤ U x) :
    Smooth (F.cut (rho a) L) a L (heat a U) := by
  intro b hb h hh hh' x
  have hv : 0 ≤ 1-rho b^2 + 2*a*h :=
    add_nonneg (sub_nonneg.mpr (rho_sq hb)) (by positivity)
  have he := F.bump_expand_le (rho a) x (c := fun S =>
    if (S.card:ℝ) ≤ L then √((1-rho a^2)^S.card) else 0)
    (fun S => tilt_coeff (rho_sq ha) hh hh' _) (rho b) hv
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  rw [heat_comp,← rho_add]
  have h1 : (1-h)*(1-rho a^2)+rho a^2*(1-rho b^2+2*a*h) ≤ 1-rho (a+b)^2 := by
    rw [rho_add]
    nlinarith [mul_le_mul_of_nonneg_right (rho_lower a) hh]
  have h0 := add_nonneg (mul_nonneg (show 0 ≤ 1-h by linarith)
    (sub_nonneg.mpr (rho_sq ha))) (mul_nonneg (sq_nonneg (rho a)) hv)
  refine (F.bump_mono _ x h0 h1).trans ?_
  rw [Frame.bump_noise]
  exact heat_mono (add_nonneg ha hb) hu x

namespace Smooth

variable {F G : Frame I} {U V : Field I} {a L : ℝ}

lemma plus (hf : Smooth F a L U) (hg : Smooth G a L V) :
    Smooth (F.join G) a L (fun x => U x + V x) := by
  intro b hb h hh hh' x
  simp only [Frame.bump_join,heat_add]
  rw [mul_add (exp _)]
  exact add_le_add (hf b hb h hh hh' x) (hg b hb h hh hh' x)

lemma widen (hf : Smooth F a L U) (hu : ∀ x, 0 ≤ U x)
    {t K : ℝ} (ht : 0 ≤ t) (ha : t ≤ a) (hk : L ≤ K) (hv : ∀ x, U x ≤ V x) :
    Smooth F t K V := by
  intro b hb h hh hh' x
  refine le_trans (F.bump_mono _ x
    (add_nonneg (sub_nonneg.mpr (rho_sq hb)) (show 0 ≤ 2*t*h by positivity)) ?_)
    ((hf b hb h hh hh' x).trans ?_)
  · nlinarith
  · exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk (by positivity)))
      (heat_mono hb hv x) (heat_nn hb hu x) (Real.exp_pos _).le

lemma later (hf : Smooth F a L U) (ha : 0 ≤ a)
    {t : ℝ} (ht : 0 ≤ t) : Smooth (F.dampen (rho t)) a L (heat t U) := by
  intro b hb h hh hh' x
  rw [Frame.bump_dampen _ _ _ (rho_sq ht),← rho_add,heat_comp]
  have h0 := add_nonneg (sub_nonneg.mpr (rho_sq ht))
    (mul_nonneg (sq_nonneg (rho t))
      (add_nonneg (sub_nonneg.mpr (rho_sq hb)) (show 0 ≤ 2*a*h by positivity)))
  refine (F.bump_mono _ x h0 ?_).trans (hf (t+b) (by linarith) h hh hh' x)
  rw [rho_add]
  nlinarith [mul_nonneg (sub_nonneg.mpr (rho_sq ht)) (mul_nonneg ha hh)]

lemma tail_bound (hf : Smooth F a L U) (ha : 0 ≤ a) (hu : ∀ y, 0 ≤ U y)
    {b K h r E : ℝ} (hb : 0 ≤ b) (hh : 0 ≤ h) (hh' : h ≤ 1/2)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : b*r ≤ a*h)
    (he : L*(h+2*h^2) - K*(r-r^2) ≤ E) (x : Cube I) :
    F.tail (rho b) K x ≤ exp E * heat b U x := by
  have hm := F.tail_markov (rho b) x (rho_sq hb) K (K*(r-r^2)) (1-rho b^2+2*a*h)
    (add_nonneg (sub_nonneg.mpr (rho_sq hb)) (by positivity)) (tilt_markov ha hb hh hr hr' hs)
  apply le_of_mul_le_mul_left _ (Real.exp_pos (K*(r-r^2)))
  rw [← mul_assoc,← Real.exp_add]
  exact (hm.trans (hf b hb h hh hh' x)).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by linarith)) (heat_nn hb hu x))

end Smooth

end FixedHost.Rank

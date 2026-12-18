module

public import Lemmata.BoundedIndependence.FixedHost.Rank.Ordinary
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank
open Finset
open Real (exp log)

/-! An estimate simultaneous in the target and the shift. -/

def scale (κ : ℝ) := min (rate*κ) 1

lemma scale_pos {κ : ℝ} (h : 0 < κ) : 0 < scale κ :=
  lt_min (mul_pos rate_pos h) zero_lt_one

def price (κ m η : ℝ) := exp ((log m + scale κ * m * η^(3/2:ℝ)) / 4)

lemma absorb_small {z m r η : ℝ} (hm : 72 ≤ m) (hr : m ≤ r)
    (hs : η*m ≤ 1 → z ≤ 1)
    (hb : 1 < η*m → η * exp z ≤ 36*(r+1)) :
    exp ((log m + z) / 4) ≤ r := by
  have hm' : 0 < m := by linarith
  have hr' : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have he : exp z ≤ r^3 := by
    rcases le_or_gt (η*m) 1 with h|h
    · have h' := (Real.exp_le_exp.mpr (hs h)).trans Real.exp_one_lt_three.le
      exact h'.trans ((show (3:ℝ) ≤ r by linarith).trans (le_self_pow₀ hr' (by decide)))
    · have hl : exp z ≤ m*(36*(r+1)) := by
        linarith [mul_le_mul_of_nonneg_right h.le (Real.exp_pos z).le,
          mul_le_mul_of_nonneg_left (hb h) hm'.le]
      have h' : 36*(r+1) ≤ r^2 := by nlinarith
      exact hl.trans ((mul_le_mul hr h' (by positivity) hr0.le).trans (by ring_nf; exact le_rfl))
  rw [← Real.log_le_log_iff (by positivity) hr0,Real.log_exp,div_le_iff₀ (by norm_num),
    ← Real.exp_le_exp,Real.exp_add,Real.exp_log hm']
  rw [show (4:ℝ) = ↑(4:ℕ) by norm_num,mul_comm (log r),Real.exp_nat_mul,Real.exp_log hr0]
  exact (mul_le_mul hr he (Real.exp_pos z).le hr0.le).trans (by ring_nf; exact le_rfl)

/-- Valid for every target, with no restriction on how fast the shift vanishes. -/
theorem universal_lp {I V : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype V] [DecidableEq V] {S : I → Finset V} {d : ℕ} {κ η : ℝ}
    (hm : 72 ≤ Fintype.card I) (hκ : 0 < κ) (hd : κ*Fintype.card I ≤ (d:ℝ))
    (hi : IndependentTo S (2*d)) (hη : 0 ≤ η) (hη' : η ≤ 1) (b : Cube I) :
    Hard S b η (price κ (Fintype.card I) η) := by
  intro E R _ _ _ P
  have hm' : 72 ≤ (Fintype.card I:ℝ) := by exact_mod_cast hm
  have hd' : 1 ≤ d := by
    have hp : (0:ℝ) < d := lt_of_lt_of_le (by have := Fintype.card_pos (α := I); positivity) hd
    exact_mod_cast hp
  have hr := coset_ordinary hi (by omega) P
  apply absorb_small hm' (by exact_mod_cast hr : (Fintype.card I:ℝ) ≤ Fintype.card R)
  · intro h
    have hx := Real.rpow_le_self_of_le_one hη hη' (by norm_num : (1:ℝ) ≤ 3/2)
    calc
      _ ≤ 1 * Fintype.card I * η :=
        mul_le_mul (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)) hx
          (by positivity) (by positivity)
      _ ≤ 1 := by linarith
  · intro h
    have hp : 0 < η := hη.lt_of_ne (by rintro rfl; norm_num at h)
    refine le_trans ?_ (single_lp b hd' hi hp hη' P)
    apply mul_le_mul_of_nonneg_left _ hη
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ rate*κ*Fintype.card I*η^(3/2:ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _)
          (by positivity)) (by positivity)
      _ = rate*η^(3/2:ℝ)*(κ*Fintype.card I) := by ring
      _ ≤ _ := mul_le_mul (power_gain hp hη') hd (by positivity) (growth_pos hp hη').le

end FixedHost.Rank

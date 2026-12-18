module

public import Lemmata.BoundedIndependence.FixedHost.Analysis.Fourth
public import Lemmata.BoundedIndependence.FixedHost.Analysis.Factor
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank
open Finset Metric
namespace Fourth

variable {I : Type} [DecidableEq I] [Fintype I]

def columns (H : Frame I) (S : Finset I) : EuclideanSpace ℂ H.J :=
  WithLp.toLp 2 fun j => (coeff id (H.val j) S : ℂ)

lemma column_value (H : Frame I) (s : ℝ) (x : Cube I) (j : H.J) :
    output (columns H) (s:ℂ) x j = (noise s (H.val j) x : ℂ) := by
  rw [output_apply]
  simp only [columns,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul,
    noise,poly,all_low,damp]
  push_cast
  exact sum_congr rfl fun _ _ => by ring

lemma column_power (H : Frame I) (s : ℝ) :
    power (output (columns H) (s:ℂ)) = fun x => ∑ j, noise s (H.val j) x ^ 2 := by
  funext x
  rw [power,PiLp.norm_sq_eq_of_L2]
  simp only [column_value,Complex.norm_real,Real.norm_eq_abs,sq_abs]

lemma original_power (H : Frame I) : power (output (columns H) 1) = H.mass := by
  have h := column_power H 1
  simp only [Complex.ofReal_one,noise_one] at h
  exact h

lemma fourth_frame (H : Frame I) (d D : ℕ) (hd : 2*d ≤ D) {t : ℝ} (ht : 0 < t) :
    ∃ a : Finset I → ℝ, (∀ x, 0 ≤ poly D a x) ∧
      len (fun x => (H.smoothed t).mass x - poly D a x) ≤
        8*(1-gain (rho t))^(d+1) * len H.mass := by
  have hs : rho t < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have he := approximate_power (columns H) d D hd (rho_pos t) hs
  rw [column_power,original_power] at he
  exact he

end Fourth
end FixedHost.Rank

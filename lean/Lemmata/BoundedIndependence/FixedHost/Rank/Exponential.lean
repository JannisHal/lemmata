module

public import Lemmata.BoundedIndependence.FixedHost.Rank.TSP
public import Lemmata.BoundedIndependence.FixedHost.Analysis.Approx
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-!
The scalar estimate closes the LP argument. All thresholds in this file
are independent of the dimension of the feasible space, the encoding of
the circuits, and the number of inequalities.
-/
noncomputable section
namespace FixedHost.Rank
open Real (exp log)

def duration (η : ℝ) := -log (1-η/2)
def growth (η : ℝ) := speed (duration η)

lemma duration_pos {η : ℝ} (h : 0 < η) (h' : η ≤ 1) : 0 < duration η :=
  neg_pos.mpr (Real.log_neg (by linarith) (by linarith))

lemma rho_duration {η : ℝ} (h' : η ≤ 1) : rho (duration η) = 1-η/2 := by
  rw [duration,rho,neg_neg,Real.exp_log (by linarith)]

lemma growth_pos {η : ℝ} (h : 0 < η) (h' : η ≤ 1) : 0 < growth η :=
  speed_pos (duration_pos h h')

lemma positive_at (I : Type) [DecidableEq I] [Fintype I] (d : ℕ)
    {η : ℝ} (h : 0 < η) (h' : η ≤ 1) :
    PositiveApprox I d (1-η/2) (9 * exp (-(growth η * d))) := by
  have hh := positive_approx (I := I) (duration_pos h h') d
  rw [rho_duration h'] at hh
  exact hh

variable {I X Y R : Type} [DecidableEq I] [Fintype I] [Nonempty I]
  [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] [Fintype R]

theorem separated {φ : X → Cube I} {ψ : Y → Cube I} {t d : ℕ} {η : ℝ}
    (hφ : UniformTo φ t) (hψ : UniformTo ψ t) (hd : 2*d ≤ t) (hd' : 1 ≤ d)
    (hη : 0 < η) (hη' : η ≤ 1)
    (F : NNFactors (fun x y => gap η (φ x) (ψ y)) R) :
    η * exp (growth η * d) ≤ 36 * Fintype.card R := by
  have hh := nonnegative_rank hφ hψ hd hd' hη.le hη' (by positivity)
    (positive_at I d hη hη') F
  have h : η ≤ 4 * (9 * exp (-(growth η*d))) * Fintype.card R :=
    (le_add_of_nonneg_right (by positivity)).trans hh
  have hu := mul_le_mul_of_nonneg_right h (Real.exp_pos (growth η * d)).le
  have he : exp (-(growth η*d))*exp (growth η*d) = 1 := by
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  linarith [congrArg (fun z : ℝ => z * Fintype.card R) he]

variable {E : Type} [AddCommGroup E] [Module ℝ E] {α : ℝ} {N : ℕ}

theorem finite_common_lp (P : TourLP N E R α) (ha : 1 ≤ α) (ha' : α ≤ 10034/10000)
    (n d : ℕ) (hn : n = (N-2)/81003) (hd : 1 ≤ d) (hdn : 10000000000*d ≤ n) :
    exp (growth (1/10000) * d) ≤ 360000 * (Fintype.card R + 1 : ℝ) := by
  have hh := common_lp P ha ha' n d hn hd hdn (by positivity)
    (positive_at _ d (by norm_num : (0:ℝ) < 1/10000) (by norm_num))
  let t := growth (1/10000) * d
  have he : exp (-t) * exp t = 1 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  have hl := mul_le_mul_of_nonneg_right hh (Real.exp_pos t).le
  change exp t ≤ _
  change 1 * exp t ≤ 40000 * (9 * exp (-t)) * (Fintype.card R + 1 : ℝ) * exp t at hl
  linarith [congrArg (fun z : ℝ => z * (Fintype.card R + 1 : ℝ)) he]

lemma remove_constants {x r : ℝ}
    (hx : 720000 ≤ x) (h : exp (2*x) ≤ 360000*(r+1)) : exp x ≤ r := by
  rw [two_mul,Real.exp_add] at h
  have he : 720000 ≤ exp x := by linarith [Real.add_one_le_exp x]
  linarith [mul_le_mul_of_nonneg_right he (Real.exp_pos x).le]

theorem exponential_common_lp :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ (E R : Type) [AddCommGroup E] [Module ℝ E] [Fintype R] (α : ℝ),
        1 ≤ α → α ≤ 10034/10000 → TourLP N E R α → exp (c*N) ≤ Fintype.card R := by
  let g := growth (1/10000)
  have hg : 0 < g := growth_pos (by norm_num) (by norm_num)
  let c := g/4000000000000000
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨M,hM⟩ := exists_nat_gt (720000/c)
  refine ⟨c,hc,max M 10000000000000000,?_⟩
  intro N hN E R _ _ _ α ha ha' P
  let n := (N-2)/81003
  let d := n / 10000000000
  have hN' : M ≤ N := by omega
  have hd : 1 ≤ d := by unfold d n; omega
  have hdn : 10000000000*d ≤ n := by unfold d; omega
  have hb : (N:ℝ) ≤ 2000000000000000*d := by
    exact_mod_cast (show N ≤ 2000000000000000*d by unfold d n; omega)
  apply remove_constants
  · have hm : 720000/c < N := hM.trans_le (by exact_mod_cast hN')
    rw [div_lt_iff₀ hc] at hm
    linarith
  · refine (Real.exp_le_exp.mpr ?_).trans (finite_common_lp P ha ha' n d rfl hd hdn)
    change 2*(g/4000000000000000*N) ≤ g*d
    linarith [mul_le_mul_of_nonneg_left hb hg.le]

end FixedHost.Rank

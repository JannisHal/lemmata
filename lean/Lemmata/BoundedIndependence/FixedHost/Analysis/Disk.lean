module

public import Lemmata.BoundedIndependence.FixedHost.Analysis.Tensor
public import Lemmata.BoundedIndependence.FixedHost.Analysis.Sector
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank
open Finset Metric
namespace Fourth

/-!
After killing the low coefficients in a quotient space, the remaining
function is divisible by w^(d+1). The maximum principle bounds the
quotient by its boundary values. All sums are finite.
-/
variable {J E : Type} [Fintype J] [NormedAddCommGroup E] [NormedSpace ℂ E]

def evalP (v : J → E) (m : J → ℕ) (z : ℂ) := ∑ i, z^(m i) • v i

def divided (v : J → E) (m : J → ℕ) (d : ℕ) (w : ℂ) :=
  ∑ i, (w^(m i - (d+1)) * diskScale w ^ m i) • v i

lemma factor_w (v : J → E) (m : J → ℕ) (d : ℕ) (hv : ∀ i, m i ≤ d → v i = 0)
    (w : ℂ) (hw : ‖w‖ ≤ 1) : evalP v m (diskMap w) = w^(d+1) • divided v m d w := by
  rw [evalP,divided,Finset.smul_sum,disk_factor hw]
  refine sum_congr rfl ?_
  intro i _
  by_cases h : m i ≤ d
  · simp [hv i h]
  rw [smul_smul,mul_pow,← mul_assoc,← pow_add,Nat.add_sub_of_le (by omega : d+1 ≤ m i)]

lemma analytic_divided (v : J → E) (m : J → ℕ) (d : ℕ) :
    DiffContOnCl ℂ (divided v m d) (ball (0:ℂ) 1) := by
  constructor
  · intro w hw
    rw [mem_ball,dist_zero_right] at hw
    apply DifferentiableAt.differentiableWithinAt
    unfold divided
    exact DifferentiableAt.fun_sum fun i _ =>
      ((differentiableAt_fun_id.pow _).mul ((diskScale_diff hw).pow _)).smul
        (differentiableAt_const (v i))
  · rw [closure_ball _ (by norm_num : (1:ℝ) ≠ 0)]
    unfold divided
    refine continuousOn_finsetSum _ fun i _ w hw => ?_
    rw [mem_closedBall,dist_zero_right] at hw
    exact (((continuousAt_id' w).pow _).mul ((diskScale_cont hw).pow _)).smul
      (continuousAt_const (y := v i)) |>.continuousWithinAt

lemma disk_estimate (v : J → E) (m : J → ℕ) (d : ℕ) (hv : ∀ i, m i ≤ d → v i = 0)
    {C : ℝ} (hb : ∀ z, Lens z → ‖evalP v m z‖ ≤ C)
    (w : ℂ) (hw : ‖w‖ ≤ 1) :
    ‖evalP v m (diskMap w)‖ ≤ ‖w‖^(d+1) * C := by
  have hh (z : ℂ) (hz : z ∈ frontier (ball (0:ℂ) 1)) : ‖divided v m d z‖ ≤ C := by
    rw [frontier_ball _ (by norm_num : (1:ℝ) ≠ 0),mem_sphere,dist_zero_right] at hz
    have hu := hb (diskMap z) (disk_lens hz.le)
    rwa [factor_w v m d hv z hz.le,norm_smul,norm_pow,hz,one_pow,one_mul] at hu
  rw [factor_w v m d hv w hw,norm_smul,norm_pow]
  exact mul_le_mul_of_nonneg_left
    (Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball (analytic_divided v m d)
      hh (by rwa [closure_ball _ (by norm_num : (1:ℝ) ≠ 0),mem_closedBall,dist_zero_right]))
    (by positivity)

lemma real_estimate (v : J → E) (m : J → ℕ) (d : ℕ) (hv : ∀ i, m i ≤ d → v i = 0)
    {C : ℝ} (hb : ∀ z, Lens z → ‖evalP v m z‖ ≤ C)
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    ‖evalP v m (s:ℂ)‖ ≤ (1-gain s)^(d+1) * C := by
  have hw : ‖((1-gain s:ℝ):ℂ)‖ = 1-gain s := by
    rw [Complex.norm_real,Real.norm_of_nonneg (sub_pos.mpr (gain_lt hs hs')).le]
  have he := disk_estimate v m d hv hb ((1-gain s:ℝ):ℂ)
    (by rw [hw]; linarith [gain_pos hs hs'])
  rwa [hw,disk_real hs hs'] at he

lemma approximate [FiniteDimensional ℂ E] (v : J → E) (m : J → ℕ) (d : ℕ)
    (S : Submodule ℂ E) (hv : ∀ i, m i ≤ d → v i ∈ S)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ z, Lens z → ‖evalP v m z‖ ≤ C)
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    ∃ P ∈ S, ‖evalP v m (s:ℂ) - P‖ ≤ 2*(1-gain s)^(d+1)*C := by
  rcases hc.eq_or_lt with h0|h0
  · refine ⟨0,S.zero_mem,?_⟩
    have hz : Lens (s:ℂ) := by
      simp only [Lens,Complex.norm_real,Real.norm_of_nonneg hs.le,Complex.ofReal_im]
      constructor <;> nlinarith [sq_nonneg (1-s^2)]
    rw [sub_zero,← h0,mul_zero]
    exact (hb _ hz).trans (le_of_eq h0.symm)
  let _ : IsClosed (S : Set E) := S.closed_of_finiteDimensional
  let u := fun i => S.mkQ (v i)
  have he (z) : evalP u m z = S.mkQ (evalP v m z) := by simp [evalP,u,map_sum]
  have hv' (i) (hi : m i ≤ d) : u i = 0 :=
    (Submodule.Quotient.mk_eq_zero S).mpr (hv i hi)
  have hh (z) (hz : Lens z) : ‖evalP u m z‖ ≤ C := by
    rw [he]
    exact (Submodule.Quotient.norm_mk_le S _).trans (hb z hz)
  have hs0 := real_estimate u m d hv' hh hs hs'
  rw [he] at hs0
  have hpos : 0 < 1-gain s := sub_pos.mpr (gain_lt hs hs')
  obtain ⟨e,he',hh'⟩ := Submodule.Quotient.norm_mk_lt (S.mkQ (evalP v m (s:ℂ)))
    (by positivity : 0 < (1-gain s)^(d+1)*C)
  refine ⟨evalP v m (s:ℂ) - e,(Submodule.Quotient.eq S).mp he'.symm,?_⟩
  rw [sub_sub_cancel]
  linarith

end Fourth
end FixedHost.Rank

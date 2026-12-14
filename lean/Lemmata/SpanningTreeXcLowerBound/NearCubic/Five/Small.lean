module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Five.Inclusion

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! A small mean at the high cutoff need not be smaller than
the reciprocal cost of conditioning. The low cutoff still controls
all but a bounded number of Fourier coefficients. -/
namespace FiveLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

open BranchingLists BranchingMoment
variable {τ σ w u v t : ℝ} {f : Finset V → ℝ} {D I X Y Z J : Finset V}

lemma abs_coeff (G J : Finset V) (h : ∀ X, 0 ≤ f X) :
    |fourier G f J| ≤ mean G f := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro W _
  simp only [abs_mul,chi_abs,mul_one,abs_of_nonneg (h _),
    abs_of_nonneg (weight_nonneg (G := G) (p := 1/2) (by norm_num) (by norm_num) W)]
  exact le_rfl

lemma few_coeff (hc : Covers I X (extra G f d τ w u))
    (hdi : D ⊆ I) (hg : I ⊆ G) (hd : D ∈ strong G f d τ)
    (hw : 0 < w) (hu : 1 ≤ u) (hf : ∀ W, 0 ≤ f W)
    (hy : τ < (2:ℝ)^d * mean G (masked D Y f))
    (hj : J ⊆ I \ D) (hne : J ≠ ∅) :
    |fourier G (masked D Y f) J| ≤ mean G (masked D Y f) *
      (w^J.card + if J ∈ X.powerset then 1 else 0) := by
  have hz := masked_nn D Y hf
  have hm := mean_nn G hz
  split
  next =>
    exact (abs_coeff _ _ hz).trans (le_mul_of_one_le_right hm
      (le_add_of_nonneg_left (by positivity)))
  next h =>
    rw [add_zero]
    by_contra! hbig
    have hs := (card_le_card (hc.2 _ (strong_sub hd) hdi)).trans hc.1
    have hJ := (subset_sdiff.mp hj).1
    have hsub := subset_sdiff.mpr ⟨hJ.trans hg,(subset_sdiff.mp hj).2⟩
    have he := add_extra (u := u) hw hd hs hsub hne hy
      (hbig.trans_le (le_mul_of_one_le_left (abs_nonneg _) (by linarith)))
    exact h (mem_powerset.mpr (subset_union_right.trans (hc.2 _ he (union_subset hdi hJ))))

lemma low_mean (hc : Covers I X (extra G f d τ w u))
    (hdi : D ⊆ I) (hg : I ⊆ G) (hi : I.card = d) (hd : D ∈ strong G f d τ)
    (hw : 0 < w) (hw' : w ≤ 1) (hsmall : d*w ≤ 1/2)
    (hu : 1 ≤ u) (hf : ∀ W, 0 ≤ f W) (ht : τ ≤ σ)
    (hm : mean G (masked D Y f) ≤ σ) :
    BranchingLists.cond G I Y f ≤ 80 * σ := by
  let g := masked D Y f
  have hn : 0 ≤ mean G g := mean_nn G (masked_nn D Y hf)
  by_cases hy : τ < (2:ℝ)^d * mean G g
  · have hcard : ((I \ D).card:ℝ) ≤ d := by
      exact_mod_cast (card_le_card (show I \ D ⊆ I from sdiff_subset)).trans hi.le
    have hq := quiet_total hw.le hw' hc.1 ((mul_le_mul_of_nonneg_right hcard hw.le).trans hsmall)
    have hh (J) (hj : J ∈ (I \ D).powerset.erase ∅) :
        fourier G g J * chi J Y ≤ mean G g *
        (w^J.card + if J ∈ X.powerset then 1 else 0) := by
      obtain ⟨hne,hj'⟩ := mem_erase.mp hj
      refine (le_abs_self _).trans ?_
      rw [abs_mul,chi_abs,mul_one]
      exact few_coeff hc hdi hg hd hw hu hf hy (mem_powerset.mp hj') hne
    have he := sum_le_sum hh
    rw [← mul_sum] at he
    have hc' : BranchingLists.cond G (I \ D) Y g ≤ 10*mean G g := by
      rw [cond_series]
      linarith [mul_le_mul_of_nonneg_left hq hn]
    have hs := (card_le_card (hc.2 _ (strong_sub hd) hdi)).trans hc.1
    have h8 : (2:ℝ)^D.card ≤ 8 := by
      exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hs).trans (by norm_num)
    rw [split_cond hdi]
    refine (mul_le_mul_of_nonneg_left hc' (by positivity)).trans ?_
    have hy' : mean G g ≤ σ := hm
    linarith [mul_le_mul_of_nonneg_right h8 hn]
  · have hle : mean G (masked I Y f) ≤ mean G g := by
      apply ber_mono (by norm_num) (by norm_num)
      intro W _
      by_cases h : W ∩ I = Y ∩ I
      · have hh : W ∩ D = Y ∩ D := by
          simpa only [inter_assoc,inter_eq_right.mpr hdi] using congrArg (fun s => s ∩ D) h
        simp [g,masked,h,hh]
      · rw [masked,ite_eq_right h]
        exact masked_nn D Y hf W
    rw [BranchingLists.cond,hi]
    have hs : 0 ≤ σ := hn.trans hm
    exact ((mul_le_mul_of_nonneg_left hle (by positivity)).trans (le_of_not_gt hy)).trans
      (by linarith)

end
end FiveLog

end Lemmata.SpanningTreeXcLowerBound

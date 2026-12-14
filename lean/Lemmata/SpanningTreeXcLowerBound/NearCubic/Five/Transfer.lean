module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Five.Clip

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Unit cost on the cube, followed by conversion to actual product
values. The chosen right coefficient may depend on the entire layout. -/
namespace FiveLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

open BranchingLists
variable {k n : ℕ} {b c : ℝ} {f g : Finset V → ℝ} {w : Draw (Role k) F}
    {J : Finset (Pos k)}

lemma gain_compare (h : ∀ X ⊆ F, X ∩ core w = pattern w J → b*f X ≤ c*g X) :
    b*gain w f J ≤ c*gain w g J := by
  unfold gain BranchingLists.cond mean
  rw [mul_left_comm b,mul_left_comm c]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← ber_scale,← ber_scale]
  apply ber_mono (by norm_num) (by norm_num)
  intro X hx
  simp only [masked,inter_eq_left.mpr (show pattern w J ⊆ core w from sdiff_subset)]
  split
  · exact h _ hx (by assumption)
  · simp

lemma gain_equal (h : ∀ X ⊆ F, X ∩ core w = pattern w J → b*f X = c*g X) :
    b*gain w f J = c*gain w g J :=
  le_antisymm (gain_compare fun X hx hX => (h X hx hX).le)
    (gain_compare fun X hx hX => (h X hx hX).ge)

def present (f : Finset V → ℝ) (X : Finset V) := test (0 < f X)

lemma gain_support (w : Draw (Role k) F) (J : Finset (Pos k))
    (hg : ∀ X, g X ≤ 1) (hoff : ∀ X, ¬ 0 < f X → g X = 0) :
    gain w g J ≤ gain w (present f) J := by
  rw [← one_mul (gain w g J),← one_mul (gain w (present f) J)]
  apply gain_compare
  intro X _ _
  by_cases hh : 0 < f X
  · simp only [present,yes hh,one_mul]
    exact hg _
  · simp only [present,no hh,hoff X hh,one_mul,le_refl]

def atZero (w : Draw (Role k) F) (f : Finset V → ℝ) :=
  ∀ X ⊆ F, X ∩ core w = pattern w ∅ → f X = 0

lemma gain_zero (h : atZero w f) : gain w f ∅ = 0 := by
  have he := gain_equal (w := w) (J := ∅) (b := 1) (f := f) (g := f) (c := 0)
    fun X hx hi => by simp [h X hx hi]
  simpa using he

omit [DecidableEq V] in
lemma clipped_off (n : ℕ) (hf : ∀ X, 0 ≤ f X) (t : ℕ)
    (X : Finset V) (h : ¬ 0 < f X) : clipped n f t X = 0 := by
  have hs := le_antisymm (le_of_not_gt h) (hf X)
  cases t <;> simp [clipped,hs]

lemma clipped_zero (n : ℕ) (hf : ∀ X, 0 ≤ f X) (hz : atZero w f) (t : ℕ) :
    gain w (clipped n f t) ∅ = 0 :=
  gain_zero fun X hx hi => clipped_off _ hf _ _ (by rw [hz X hx hi]; exact lt_irrefl _)

variable [NeZero k]

def Score (w : Draw (Role k) F) (b : ℝ) (f : Finset V → ℝ) (e : ℝ) :=
  (∑ p, coeff p * (b*gain w f {p})) ≤
    mult k * (∑ q ∈ edges k, b*gain w f (ends q)) + e

lemma Score.enlarge {e e' : ℝ} (h : Score w b f e) (hle : e ≤ e') :
    Score w b f e' := le_trans h (by gcongr)

lemma Score.of_gain {e : ℝ} (h : (∑ p, coeff p * gain w g {p}) ≤
    mult k * (∑ q ∈ edges k, gain w g (ends q)) + e) (hc : 0 ≤ c)
    (he : ∀ p, c*gain w g {p} = b*gain w f {p})
    (hle : ∀ q ∈ edges k, c*gain w g (ends q) ≤ b*gain w f (ends q)) :
    Score w b f (c*e) := by
  unfold Score
  simp_rw [← he,mul_left_comm (coeff _) c]
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left h hc).trans ?_
  rw [mul_add,mul_left_comm c (mult k)]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (mult_nn _)) le_rfl
  rw [mul_sum]
  exact sum_le_sum hle

lemma zero_score (w : Draw (Role k) F) (f : Finset V → ℝ) : Score w 0 f 0 := by
  simp [Score]

end
end FiveLog

end Lemmata.SpanningTreeXcLowerBound

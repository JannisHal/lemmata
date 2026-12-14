module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Score

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! The coarser estimate need only pay on incidences that were
actually used. There are at most nine such incidences. -/
namespace ThreeLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer FiveLog
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

variable {k t : ℕ} {w : Draw (Role k t) F}
  {L M : Family V} {p q : Pos k t} {P θ : ℝ}
variable [NeZero k] {D X : Finset V} {g : Finset (Pos k t) → ℝ} {R u τ : ℝ}
variable {v ε : ℝ}

lemma spend_le (h : Comparison L M w D g R u τ) (hg : ∀ J, g J ≤ 1) :
    (∑ p, spend R w D g p) ≤ 9 := by
  let A := univ.filter fun p => label w p ∈ D
  have ha : A.card ≤ 3 := by
    rw [← card_image_of_injective _ (lab_inj h.regular.inj)]
    refine (card_le_card ?_).trans (h.regular.short D h.start h.sub)
    rintro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp hp).2
  have hstep (p : Pos k t) (_ : p ∈ univ) :
      spend R w D g p ≤ if label w p ∈ D then 3 else 0 := by
    rw [spend]
    split
    · have hc := (card_le_card (show crossing w D p ⊆ inc p from filter_subset _ _)).trans
        (inc_small p)
      refine (sum_le_sum (fun q _ => (mul_le_of_le_one_left (h.nn (ends q)) (wt_le h.ratio q)).trans (hg _))).trans ?_
      rw [sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast hc
    · exact le_rfl
  refine (sum_le_sum hstep).trans ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hr : (A.card:ℝ) ≤ 3 := by exact_mod_cast ha
  change (A.card:ℝ)*3 ≤ _
  linarith

theorem Comparison.refine_score (h : Comparison L M w D g R u τ) (ht : 0 ≤ τ)
    (hg : ∀ J, g J ≤ 1) (hv : 1 ≤ v) (he : 0 ≤ ε) (hu : factor u ≤ factor v + ε) :
    oneSum R g ≤ factor v * twoSum R g + ((arity k t:ℝ)*τ + 9*ε) := by
  have hp (p : Pos k t) (_ : p ∈ univ) :
      alpha R p*g {p} ≤ factor u*spend R w D g p + alpha R p*τ := h.point p
  refine (sum_le_sum hp).trans ?_
  rw [sum_add_distrib,← mul_sum,← sum_mul]
  have hn : 0 ≤ (∑ p, spend R w D g p) := sum_nonneg fun _ _ => spend_nn h.ratio _ _ h.nn _
  have hh := mul_le_mul_of_nonneg_left (spend_sum h.ratio w D h.nn) (factor_nn hv)
  rw [twoSum]
  linarith [mul_le_mul_of_nonneg_right (alpha_sum h.ratio k t) ht,
    mul_le_mul_of_nonneg_right hu hn,mul_le_mul_of_nonneg_left (spend_le h hg) he]

end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound

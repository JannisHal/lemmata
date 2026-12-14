module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Five.Price
public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Five.Modes
public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Five.Supply

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! The first coordinate is prescribed when a backup is used.
The second coordinate still ranges over the whole comparison set. -/
namespace FiveLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

open BranchingLists
variable {k : ℕ} {L L' : Family V} {P θ η : ℝ}
    {w : Draw (Role k) F} {i : Fin k}

lemma special_pair (h : special L i w) :
    label w (y i) ∈ partners F L (label w (x i)) := by
  obtain ⟨J,hj,hs,hh⟩ := h
  have he : block (pair i) w = {label w (x i), label w (y i)} := by simp [block,pair,label]
  have hc : (block (pair i) w).card ≤ 2 := card_image_le.trans (card_pair i).le
  have hj' := eq_of_subset_of_card_le hh (hc.trans hs)
  have hl := hs.trans (card_le_card hh)
  rw [he] at hl hj'
  refine mem_filter.mpr ⟨(w (mid (y i))).property,?_,hj' ▸ hj⟩
  intro heq
  simp [heq] at hl

lemma special_mono (h : L ⊆ L') (he : special L i w) : special L' i w := by
  obtain ⟨J,hj,hs,hh⟩ := he
  exact ⟨J,h hj,hs,hh⟩

lemma special_union (w : Draw (Role k) F) (i : Fin k) (L L' : Family V) :
    test (special (L ∪ L') i w) ≤ test (special L i w) + test (special L' i w) := by
  by_cases h : special (L ∪ L') i w
  · obtain ⟨J,hj,hs,hh⟩ := h
    rcases mem_union.mp hj with hm | hm
    · exact (test_le _).trans
        (le_add_of_le_of_nonneg (yes (show special L i w from ⟨_,hm,hs,hh⟩)).ge (test_nn _))
    · exact (test_le _).trans
        (le_add_of_nonneg_of_le (test_nn _) (yes (show special L' i w from ⟨_,hm,hs,hh⟩)).ge)
  · rw [no h]
    exact add_nonneg (test_nn _) (test_nn _)

variable [Nonempty ↥F]

lemma fixed_special (F : Finset V) [Nonempty ↥F] (i : Fin k) (L : Family V) (z : V) :
    avg (fun w : Draw (Role k) F => test (special L i w) * test (label w (x i) = z))
      ≤ (partners F L z).card / (F.card:ℝ)^2 := by
  let f := fun w : Draw (Role k) F => test (label w (x i) = z)
  let g := fun w : Draw (Role k) F => test (label w (y i) ∈ partners F L z)
  have hh (w : Draw (Role k) F) :
      test (special L i w) * test (label w (x i) = z) ≤ f w*g w := by
    by_cases he : label w (x i) = z
    · simp only [f,g,yes he,mul_one,one_mul]
      exact test_mono fun h => he ▸ special_pair h
    · simp [f,no he]
  refine (avg_mono hh).trans ?_
  refine (average_product {mid (y i)} f g ((partners F L z).card / (F.card:ℝ))
    (fun _ => test_nn _) ?_ ?_).trans ?_
  · exact fun _ _ => by simp [f,label,value,splice,mid,x,y]
  · intro w
    have he (v : Draw (Role k) F) : g (splice {mid (y i)} w v) = g v := by
      simp [g,label,value,splice]
    simp only [he]
    exact hit_label _ _ _
  · refine (mul_le_mul_of_nonneg_right (single F (mid (x i)) z) (by positivity)).trans ?_
    apply le_of_eq
    rw [div_mul_div_comm,one_mul,sq]

structure PairRates (F : Finset V) [Nonempty ↥F] (k K : ℕ) (L : Family V) (η : ℝ) : Prop where
  pos : 0 ≤ η
  both : ∀ i : Fin k, avg (fun w : Draw (Role k) F => test (special L i w)) ≤ K*η
  given : ∀ (i : Fin k) z, avg (fun w : Draw (Role k) F =>
      test (special L i w) * test (label w (x i) = z)) ≤ η

lemma rates_of_counts {P' θ' : ℝ}
    (h : bill L θ ≤ P) (h' : bill L' θ' ≤ P')
    (hθ : 0 < θ) (hθ' : 0 < θ') (hs : 3 ≤ F.card*θ) (hs' : 3 ≤ F.card*θ')
    (hpart : ∀ z, (partners F L z).card*θ ≤ 2*P) (hη : 0 ≤ η)
    (hboth : cost P θ F.card 2 2 + cost P' θ' F.card 2 2 ≤ K*η)
    (hgiven : (2*P/θ + P'/θ'^2) / (F.card:ℝ)^2 ≤ η) :
    PairRates F k K (L ∪ L') η := by
  refine ⟨hη,?_,?_⟩
  · intro i
    refine (avg_mono (fun w => special_union w i L L')).trans ?_
    rw [avg_add]
    exact (add_le_add (special_prob F hθ h hs i) (special_prob F hθ' h' hs' i)).trans hboth
  · intro i z
    refine (fixed_special F i (L ∪ L') z).trans (le_trans ?_ hgiven)
    exact div_le_div_of_nonneg_right ((partners_union F z L L').trans (add_le_add
      ((le_div_iff₀ hθ).mpr (hpart z))
      ((le_div_iff₀ (pow_pos hθ' 2)).mpr ((partners_bill F z hθ' L').trans h')))) (sq_nonneg _)

end
end FiveLog

end Lemmata.SpanningTreeXcLowerBound

module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Ratio
public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Branching.Core

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
Global lists are tested against uniformly sampled positions. Removing
sets of size four or more and gathering all remaining labels allows
one more union bound on four positions.
-/
namespace LinearLayer
open Finset Real BranchingDraw BranchingLayer BranchingSpread
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}
open BranchingCore BranchingLists
variable {R : Type} [Fintype R] [DecidableEq R] {F : Finset V}
  {θ P : ℝ} {L : Family V} {b : ℕ}

def Hit (L : Family V) (b : ℕ) (S : Finset R) (x : Draw R F) :=
  ∃ J ∈ L, b ≤ J.card ∧ J ⊆ block S x

def cost (P θ : ℝ) (g h b : ℕ) : ℝ :=
  P * ((h:ℝ)/(g*θ))^b

variable [Nonempty ↥F]

lemma hit_prob (F : Finset V) [Nonempty ↥F] (hθ : 0 < θ) (hl : bill L θ ≤ P)
    (b : ℕ) (S : Finset R) (hc : S.card ≤ m) (hs : (m:ℝ) ≤ F.card*θ) :
    avg (fun x : Draw R F => test (Hit L b S x)) ≤ cost P θ F.card m b := by
  let T := L.filter (fun J => b ≤ J.card)
  have h' : (S.card:ℝ) ≤ m := by exact_mod_cast hc
  have hp : 0 ≤ P := le_trans (sum_nonneg fun _ _ => pow_nonneg hθ.le _) hl
  have he (x : Draw R F) : Hit L b S x ↔ ∃ J ∈ T, J ⊆ block S x := by
    simp [Hit,T,and_assoc]
  simp only [he]
  refine (BranchingCore.cost_bound F S T hθ (h'.trans hs)
    ((bill_mono hθ.le (filter_subset _ _)).trans hl) (fun _ h => (mem_filter.mp h).2)).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right h' (by positivity)) _) hp

def smallLabels (L : Family V) := (L.filter (fun D => D.card ≤ 3)).biUnion id

lemma label_cost (hθ : 0 < θ) (hθ' : θ ≤ 1) (hl : bill L θ ≤ P) :
    bill ((smallLabels L).powersetCard 4) 1 ≤ (3*P/θ^3)^4 := by
  let T := L.filter (fun D => D.card ≤ 3)
  have hh : (smallLabels L).card ≤ T.card*3 := by
    refine card_biUnion_le.trans ?_
    simpa using sum_le_sum (s := T) (f := fun D => D.card) (g := fun _ => 3)
      (fun D h => (mem_filter.mp h).2)
  have hu : (T.card:ℝ)*θ^3 ≤ P := by
    rw [← nsmul_eq_mul,← sum_const]
    refine (sum_le_sum ?_).trans ((bill_mono hθ.le (filter_subset _ _)).trans hl)
    exact fun D h => pow_le_pow_of_le_one hθ.le hθ' (mem_filter.mp h).2
  have hx : ((smallLabels L).card : ℝ) ≤ 3*P/θ^3 := by
    rw [le_div_iff₀ (by positivity)]
    have ht : ((smallLabels L).card:ℝ) ≤ (T.card:ℝ)*3 := by exact_mod_cast hh
    linarith [mul_le_mul_of_nonneg_right ht (pow_nonneg hθ.le 3)]
  simp only [bill,one_pow,sum_const,nsmul_eq_mul,mul_one,card_powersetCard]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hx 4)
  exact_mod_cast Nat.choose_le_pow _ _

def crowd (L : Family V) (B : Finset V) := ¬ ∃ X, Covers B X L

lemma crowd_imp {A : Finset V} (hc : crowd L A) :
    (∃ J ∈ L, 4 ≤ J.card ∧ J ⊆ A) ∨
    (∃ J ∈ (smallLabels L).powersetCard 4, 4 ≤ J.card ∧ J ⊆ A) := by
  by_cases he : (smallLabels L ∩ A).card ≤ 3
  · left
    by_contra! hn
    apply hc
    refine ⟨_,he,fun J hj hja => subset_inter ?_ hja⟩
    have hh : J.card ≤ 3 := by by_contra! hh; exact hn J hj hh hja
    exact fun _ hv => mem_biUnion.mpr ⟨J,mem_filter.mpr ⟨hj,hh⟩,hv⟩
  · right
    obtain ⟨J,hJ⟩ := powersetCard_nonempty.mpr (show 4 ≤ (smallLabels L ∩ A).card by omega)
    obtain ⟨hj,hc⟩ := mem_powersetCard.mp hJ
    exact ⟨J,mem_powersetCard.mpr ⟨hj.trans inter_subset_left,hc⟩,hc.ge,hj.trans inter_subset_right⟩

def fourPrice (P θ : ℝ) (g h : ℕ) :=
  cost P θ g h 4 + cost ((3*P/θ^3)^4) 1 g h 4

lemma crowd_prob (F : Finset V) [Nonempty ↥F] (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hl : bill L θ ≤ P) (S : Finset R) (hs : (S.card:ℝ) ≤ F.card*θ) :
    avg (fun x : Draw R F => test (crowd L (block S x))) ≤ fourPrice P θ F.card S.card := by
  have h : (S.card:ℝ) ≤ F.card*1 :=
    hs.trans (mul_le_mul_of_nonneg_left hθ' (by positivity))
  refine le_trans ?_ (add_le_add (hit_prob F hθ hl 4 S le_rfl hs)
    (hit_prob F zero_lt_one (label_cost hθ hθ' hl) 4 S le_rfl h))
  rw [← avg_add]
  apply avg_mono
  intro x
  by_cases hc : crowd L (block S x)
  · rcases crowd_imp hc with hh | hh
    · exact (test_le _).trans (le_add_of_le_of_nonneg (yes (show Hit L 4 S x from hh)).ge (test_nn _))
    · exact (test_le _).trans (le_add_of_nonneg_of_le (test_nn _)
        (yes (show Hit _ 4 S x from hh)).ge)
  · rw [no hc]
    exact add_nonneg (test_nn _) (test_nn _)

end
end LinearLayer

end Lemmata.SpanningTreeXcLowerBound

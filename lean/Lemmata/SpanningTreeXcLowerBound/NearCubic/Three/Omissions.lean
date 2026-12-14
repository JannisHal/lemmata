module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Storage

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! If many labels are almost always present, then the entire family
is small. This controls the union of inactive omissions without a loss
proportional to the size of the ground. -/
namespace ThreeLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer FiveLog
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

lemma two_falling (h : 2*s ≤ m) (u : ℕ) :
    2^u * s.descFactorial u ≤ m.descFactorial u := by
  induction u generalizing s m with
  | zero => simp
  | succ u ih =>
    cases s with
    | zero => simp
    | succ s =>
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
      rw [pow_succ,Nat.succ_descFactorial_succ,Nat.succ_descFactorial_succ,
        mul_comm (2^u),mul_mul_mul_comm]
      exact Nat.mul_le_mul h (ih (by omega))

lemma two_choose (h : 2*s ≤ m) (u : ℕ) :
    2^u * s.choose u ≤ m.choose u := by
  have he := two_falling h u
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
      mul_left_comm] at he
  exact le_of_mul_le_mul_left he (Nat.factorial_pos _)

lemma full_marks (h : 2*s ≤ G.card) (hU : U ⊆ G) :
    layer G s (fun S => test (U ⊆ S)) ≤ (1/2:ℝ)^U.card := by
  have hc (X) (hx : X ∈ G.powersetCard U.card) :
      layer G s (fun S => test (X ⊆ S)) = layer G s (fun S => test (U ⊆ S)) := by
    obtain ⟨p,hp⟩ := permutes hU (mem_powersetCard.mp hx).1 (mem_powersetCard.mp hx).2.symm
    rw [← push_ground p,← push_layer p G s (fun S => test (X ⊆ S)),push_ground]
    apply layer_congr
    intro S _
    rw [← hp,push,push,image_subset_image_iff p.val.injective]
  have hh := layer_congr (G := G) (s := U.card)
    (f := fun X => layer G s (fun S => test (X ⊆ S)))
    (g := fun _ => layer G s (fun S => test (U ⊆ S))) hc
  rw [layer_const (card_le_card hU),layer_flip G G _ _ (fun X S => test (X ⊆ S))] at hh
  rw [← hh]
  refine le_trans (layer_mono (g := fun _ => (1/2:ℝ)^U.card) ?_) (layer_const (by omega) _).le
  intro S hS
  obtain ⟨hs,hs'⟩ := mem_powersetCard.mp hS
  have he : (G.powersetCard U.card).filter (· ⊆ S) = S.powersetCard U.card := by
    ext T
    rw [mem_filter,mem_powersetCard,mem_powersetCard]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans hs,h.2⟩,h.1⟩⟩
  have hp := Nat.choose_pos (card_le_card hU)
  rw [layer,test_count,he,card_powersetCard,hs',
    one_div,inv_pow,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact_mod_cast two_choose h U.card

def escaped (B : Family V) (Z : Finset V) := B.filter (fun S => ¬ Z ⊆ S)

lemma escaped_covers {x : V} (hx : x ∈ U) : omitLabel B x ⊆ escaped B U := by
  intro S hs
  refine mem_filter.mpr ⟨(mem_filter.mp hs).1, fun h => (mem_filter.mp hs).2 (h hx)⟩

lemma few_omissions {γ : ℝ} (hg : 2*s ≤ G.card) (hU : U ⊆ G) (hp : 0 ≤ γ)
    (h : ∀ x ∈ U, density G s (omitLabel B x) ≤ γ) (d : ℕ) :
    density G s (escaped B U) ≤ d*γ+(1/2:ℝ)^d := by
  obtain ⟨D,hdu,hc⟩ := exists_subset_card_eq (min_le_right d U.card)
  have he (S : Finset V) : test (S ∈ escaped B U) ≤
      (∑ z ∈ D, test (S ∈ omitLabel B z)) + (if d ≤ U.card then test (D ⊆ S) else 0) := by
    have hp' : 0 ≤ (if d ≤ U.card then test (D ⊆ S) else 0) := by split; exact test_nn _; exact le_rfl
    have hn := sum_nonneg (s := D) (fun z _ => test_nn (S ∈ omitLabel B z))
    by_cases hs : S ∈ escaped B U
    · by_cases hs' : D ⊆ S
      · have hd : d ≤ U.card := by
          by_contra! hd
          have hh := eq_of_subset_of_card_le hdu (by rw [hc,min_eq_right hd.le])
          exact (mem_filter.mp hs).2 (hh ▸ hs')
        rw [ite_eq_left hd,yes hs',yes hs]
        exact le_add_of_nonneg_left hn
      obtain ⟨z,hz,hz'⟩ := not_subset.mp hs'
      have hz'' : S ∈ omitLabel B z := mem_filter.mpr ⟨(mem_filter.mp hs).1,hz'⟩
      refine le_trans ?_ (le_add_of_nonneg_right hp')
      refine le_trans ?_ (single_le_sum (fun y _ => test_nn (S ∈ omitLabel B y)) hz)
      exact test_mono (fun _ => hz'')
    · rw [no hs]
      exact add_nonneg hn hp'
  refine (layer_mono (G := G) (s := s) (fun S _ => he S)).trans ?_
  rw [layer_add,layer_sum G s D (fun z S => test (S ∈ omitLabel B z))]
  refine add_le_add ?_ ?_
  · refine (sum_le_sum (fun z hz => h z (hdu hz))).trans ?_
    rw [sum_const,nsmul_eq_mul,hc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left d U.card) hp
  · by_cases hd : d ≤ U.card
    · simp only [hd,ite_true]
      simpa only [hc,min_eq_left hd] using full_marks hg (hdu.trans hU)
    · simp only [hd,ite_false,layer_const (show s ≤ G.card by omega)]
      positivity
end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound

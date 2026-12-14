module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Five.Adj

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! A coarser comparison loses precision only at the at most three
exceptional positions. The resulting additive cost is independent
of the length of the chain of centers. -/
namespace FiveLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

open BranchingLists
variable {k : ℕ} [NeZero k] {w : Draw (Role k) F} {D : Finset V}
    {L M : Family V} {τ σ u ε : ℝ} {f : Finset V → ℝ}

def discount (g : Finset (Pos k) → ℝ) (ε : ℝ) (J : Finset (Pos k)) :=
  if J.card = 1 then max (g J - ε) 0 else g J

omit [NeZero k] in
lemma gain_cap (w : Draw (Role k) F) (hf : ∀ W, f W ≤ 1) (J : Finset (Pos k)) :
    gain w f J ≤ 1 := by
  rw [gain,BranchingMean.condition (show core w ⊆ F from block_sub _ _)
    (show pattern w J ⊆ core w from sdiff_subset) f]
  exact (ber_mono (by norm_num) (by norm_num) (fun W _ => hf _)).trans (ber_const _ _ _).le

lemma discount_sum (hw : Function.Injective (value w)) (hs : D.card ≤ 3)
    (g : Finset (Pos k) → ℝ) (hε : 0 ≤ ε) (ht : 0 ≤ τ)
    (hout : ∀ p, label w p ∉ D → g {p} ≤ τ) :
    (∑ p, coeff p * g {p}) ≤
      (∑ p, coeff p * discount g ε {p}) + (4*k-2)*τ + 9*ε := by
  let A := univ.filter fun p => label w p ∈ D
  have ha : A.card ≤ 3 := by
    rw [← card_image_of_injective _ (lab_inj hw)]
    refine (card_le_card ?_).trans hs
    rintro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp hp).2
  have hstep (p) (_ : p ∈ univ) :
      coeff p*g {p} ≤ coeff p * discount g ε {p} + coeff p * τ +
        (if label w p ∈ D then 3*ε else 0) := by
    have hp := coeff_nn p
    simp only [discount,card_singleton,ite_true]
    split
    next =>
      linarith [mul_le_mul_of_nonneg_left (le_max_left (g {p} - ε) 0) hp,
        mul_le_mul_of_nonneg_right (coeff_le p) hε,mul_nonneg hp ht]
    next hn =>
      linarith [mul_le_mul_of_nonneg_left (hout p hn) hp,
        mul_nonneg hp (le_max_right (g {p} - ε) 0)]
  refine (sum_le_sum hstep).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,coeff_sum,← sum_filter,
    sum_const,nsmul_eq_mul]
  have hr : (A.card:ℝ) ≤ 3 := by exact_mod_cast ha
  exact add_le_add le_rfl (by
    change (A.card:ℝ)*(3*ε) ≤ _
    linarith [mul_le_mul_of_nonneg_right hr hε])

theorem score_high (h : Regular L M w) (hu : 1 ≤ u) (hh : u ≤ fine k)
    (hsub : extra F f (4*k) (threshold (4*k) σ) 1 u ⊆ L)
    (hmore : wide k τ F f ⊆ M) (hf : ∀ W, 0 ≤ f W) (hf' : ∀ W, f W ≤ 1)
    (hts : τ ≤ σ) (hs : 0 ≤ σ) (hz : gain w f ∅ = 0)
    (hex : ∀ i, special L i w → gain w f {x i} ≤ 80*σ)
    (hε : 0 ≤ ε) (hclose : 1+1/(50*u) ≤ mult k + ε) :
    (∑ p, coeff p*gain w f {p}) ≤
      mult k * (∑ q ∈ edges k, gain w f (ends q)) + 640*k*σ + 9*ε := by
  let g := gain w f
  let l := discount g ε
  obtain ⟨D,hd,hdi,hc,ho,he,hco,hpr⟩ := choice_high h hu hh hsub hmore hf hts hs hz hex
  have hn : ∀ J, 0 ≤ g J := gain_nn w hf
  have hn' (J) : 0 ≤ l J := by
    unfold l discount
    split
    · exact le_max_right _ _
    · exact hn _
  have hl (p : Pos k) : l {p} ≤ g {p} := by
    simp only [l,discount,card_singleton,ite_true]
    exact max_le (sub_le_self _ hε) (hn _)
  have ha : Comparison L M w D l (80*σ) := by
    refine ⟨h,hd,hdi,hn',fun p hp => (hl _).trans (ho p hp),
      fun i hi => (hl _).trans (he i hi),?_,?_⟩
    · intro p t ht
      by_cases hne : t = p
      · subst t
        rw [insert_eq_of_mem (mem_singleton_self _)]
        linarith [hn' {p}]
      rw [show l (insert t {p}) = g (insert t {p}) by
        simp [l,discount,Finset.card_pair hne]]
      exact (hl _).trans (hco p t ht)
    · intro p t ht hh'
      by_cases hne : t = p
      · subst t
        rw [insert_eq_of_mem (mem_singleton_self _)]
        exact le_add_of_le_of_nonneg (le_mul_of_one_le_left (hn' _) (mult_one _)) (by positivity)
      rw [show l (insert t {p}) = g (insert t {p}) by
        simp [l,discount,Finset.card_pair hne]]
      change discount g ε _ ≤ _
      simp only [discount,card_singleton,ite_true]
      refine max_le ?_ (add_nonneg (mul_nonneg (mult_nn _) (hn _)) (by positivity))
      have hlt := hpr p t ht hh'
      have hpt : g (insert t {p}) ≤ 1 := gain_cap w hf' _
      change g {p} ≤ _ * g (insert t {p}) + _ at hlt
      linarith [mul_le_mul_of_nonneg_right hclose (hn (insert t {p})),
        mul_le_mul_of_nonneg_left hpt hε]
  have hscore := ha.score
  have hpair : (∑ q ∈ edges k, l (ends q)) = ∑ q ∈ edges k, g (ends q) := by
    exact sum_congr rfl fun q hq => by simp [l,discount,ends_card hq]
  rw [hpair] at hscore
  refine (discount_sum h.inj hc g hε (by positivity : 0 ≤ 80*σ) ho).trans ?_
  change (∑ p, coeff p*l {p}) + _ + _ ≤ mult k * (∑ q ∈ edges k, g (ends q)) + _ + _
  linarith

end
end FiveLog

end Lemmata.SpanningTreeXcLowerBound

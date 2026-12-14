module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Rare

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Use the high cutoff also for the ordinary comparison. A negligible
starting mean is handled by the uniform spectral estimate. -/
namespace ThreeLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer FiveLog
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

open BranchingLists BranchingMoment
variable {τ σ ε w u t b : ℝ} {f : Finset V → ℝ} {D I X Y Z : Finset V}

lemma control_mean (hc : Covers I X (extra G f d (threshold d τ) w u))
    (hdi : D ⊆ I) (hg : I ⊆ G) (hi : I.card = d) (hd : D ∈ strong G f d (threshold d τ))
    (hw : 0 < w) (hw' : w ≤ 1) (hsmall : d*w ≤ 1/2)
    (hu : 1 ≤ u) (hf : ∀ W, 0 ≤ f W) (_ht : 0 ≤ τ)
    (hquiet : quiet G I τ ε f) (he : ε ≤ σ)
    (hm : mean G (masked D Y f) ≤ σ) :
    BranchingLists.cond G I Y f ≤ 80 * σ := by
  let g := masked D Y f
  have hn : 0 ≤ mean G g := mean_nn G (masked_nn D Y hf)
  by_cases hy : threshold d τ < (2:ℝ)^d * mean G g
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
  · have hs := (card_le_card (hc.2 _ (strong_sub hd) hdi)).trans hc.1
    have hy' : mean G (masked D Y f) ≤ τ :=
      le_of_mul_le_mul_left (le_of_not_gt hy) (by positivity : 0 < (2:ℝ)^d)
    exact (hquiet.small hdi hg hs hy').trans (by linarith)

lemma adj_calm {v : V} (h : Chosen G I X D f d (threshold d σ) w u)
    (hw : 0 < w) (hw' : w ≤ 1) (hsmall : d*w ≤ 1/2) (ht : 1 ≤ t) (htu : t ≤ u)
    (hf : ∀ W, 0 ≤ f W) (hs : 0 ≤ σ)
    (hsm : mean G (masked D Y f) ≤ σ → BranchingLists.cond G I Y f ≤ 80*σ)
    (hv : v ∉ D) (he : t = 1 ∨ Clear I D v (extra G f d (threshold d σ) 1 u))
    (hc : ∀ i ∈ I, i ≠ v → (i ∈ Y ↔ i ∈ Z)) :
    BranchingLists.cond G I Y f ≤ (1+1/(50*t))*BranchingLists.cond G I Z f + 80*σ := by
  have hpos : 0 ≤ BranchingLists.cond G I Z f :=
    mul_nonneg (by positivity) (mean_nn G (masked_nn I Z hf))
  have hdi := h.sub
  by_cases hy : σ < mean G (masked D Y f)
  · have heq : masked D Z f = masked D Y f := by
      have hz : Z ∩ D = Y ∩ D := by
        ext i
        by_cases hi : i ∈ D
        · have hne : i ≠ v := fun h => hv (h ▸ hi)
          simp [hi,hc i (hdi hi) hne]
        · simp [hi]
      funext W
      simp [masked,hz]
    have hh := h.compare (Y := Y) (Z := Z) hw hw' hsmall ht htu hf
      (mul_lt_mul_of_pos_left hy (by positivity : 0 < (2:ℝ)^d)) (by
      intro J hj hne
      rcases he with rfl | hx
      · exact Or.inl rfl
      refine Or.inr fun hit => hne (chi_eq _ fun i hi => hc i (sdiff_subset (hj hi)) ?_)
      intro hiv
      exact hx _ hit (union_subset hdi (hj.trans sdiff_subset)) subset_union_left
        (mem_union_right _ (hiv ▸ hi)))
    rw [split_cond hdi Y,split_cond hdi Z,heq]
    linarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ (2:ℝ)^D.card by positivity)]
  · exact (hsm (le_of_not_gt hy)).trans (le_add_of_nonneg_left (by positivity))

structure Calm (G I : Finset V) (d : ℕ) (w u τ ε : ℝ) (f : Finset V → ℝ) : Prop where
  sub : I ⊆ G
  count : I.card = d
  pos : 0 < w
  upper : w ≤ 1
  fits : d*w ≤ 1/2
  low : 0 ≤ τ
  nn : ∀ W, 0 ≤ f W
  tiny : quiet G I τ ε f
  covered : ∃ X, Covers I X (extra G f d (threshold d τ) w u)

structure Stable (G I D : Finset V) (d : ℕ) (u σ : ℝ) (f : Finset V → ℝ) : Prop where
  member : D ∈ strong G f d (threshold d σ)
  inside : D ⊆ I
  size : D.card ≤ 3
  rare : ∀ Y, mean G (masked D Y f) ≤ σ → BranchingLists.cond G I Y f ≤ 80*σ
  adj : ∀ {Y Z v t}, 1 ≤ t → t ≤ u → v ∉ D →
    (t = 1 ∨ Clear I D v (extra G f d (threshold d σ) 1 t)) →
    (∀ i ∈ I, i ≠ v → (i ∈ Y ↔ i ∈ Z)) →
    BranchingLists.cond G I Y f ≤ (1+1/(50*t))*BranchingLists.cond G I Z f + 80*σ

lemma Calm.choose (h : Calm G I d w u τ ε f) (ht : 1 ≤ u) (hσ : τ ≤ σ) (he : ε ≤ σ) :
    ∃ D, Stable G I D d u σ f := by
  obtain ⟨X,hx⟩ := h.covered
  have hp : threshold d τ ≤ threshold d σ := mul_le_mul_of_nonneg_left hσ (by positivity)
  obtain ⟨D,hd,hdi,hm⟩ := strong_choice I f d (threshold d σ) G
  have hc (t : ℝ) (ht : t ≤ u) : Chosen G I X D f d (threshold d σ) w t :=
    ⟨h.sub,h.count,cover_subset hx (extra_subset hp h.pos ht),hd,hdi,hm⟩
  have hr (Y : Finset V) (hy : mean G (masked D Y f) ≤ σ) :
      BranchingLists.cond G I Y f ≤ 80*σ :=
    control_mean hx hdi h.sub h.count (strong_subset hp hd) h.pos h.upper h.fits ht
      h.nn h.low h.tiny he hy
  refine ⟨D,hd,hdi,(hc u le_rfl).size,hr,?_⟩
  exact fun {Y _ _ _} h₁ h₂ => adj_calm (hc _ h₂) h.pos h.upper h.fits h₁ le_rfl
    h.nn (h.low.trans hσ) (hr Y)
end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound

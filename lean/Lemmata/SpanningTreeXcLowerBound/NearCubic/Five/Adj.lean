module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Five.Small

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! A weak enough auxiliary list lets us use a much larger cutoff in
the comparison lists, paying the cutoff itself in additive error. -/
namespace FiveLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

open BranchingLists BranchingMoment
variable {τ σ w u t : ℝ} {f : Finset V → ℝ} {D I X Y Z : Finset V}

lemma adj_high {v : V} (h : Chosen G I X D f d (threshold d σ) w u)
    (aux : Covers I X (extra G f d τ w u))
    (hw : 0 < w) (hw' : w ≤ 1) (hsmall : d*w ≤ 1/2) (ht : 1 ≤ t) (htu : t ≤ u)
    (hf : ∀ W, 0 ≤ f W) (hts : τ ≤ σ) (hs : 0 ≤ σ)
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
  · have hd := strong_subset (threshold_le d hts hs) h.init
    exact (low_mean aux hdi h.ground h.core hd hw hw' hsmall (ht.trans htu) hf hts
      (le_of_not_gt hy)).trans (le_add_of_nonneg_left (by positivity))

variable {k : ℕ} [NeZero k] {a : Draw (Role k) F} {L M : Family V}

lemma choice_high (h : Regular L M a) (hu : 1 ≤ u) (hh : u ≤ fine k)
    (hsub : extra F f (4*k) (threshold (4*k) σ) 1 u ⊆ L)
    (hmore : wide k τ F f ⊆ M) (hf : ∀ W, 0 ≤ f W)
    (hts : τ ≤ σ) (hs : 0 ≤ σ) (hz : gain a f ∅ = 0)
    (hex : ∀ i, special L i a → gain a f {x i} ≤ 80*σ) :
    ∃ D ∈ L, D ⊆ core a ∧ D.card ≤ 3 ∧
      (∀ p, label a p ∉ D → gain a f {p} ≤ 80*σ) ∧
      (∀ i, special L i a → gain a f {x i} ≤ 80*σ) ∧
      (∀ p t, label a t ∉ D → gain a f {p} ≤ (1+1/50)*gain a f (insert t {p}) + 80*σ) ∧
      (∀ p t, label a t ∉ D → Clear (core a) D (label a t) L →
        gain a f {p} ≤ (1+1/(50*u))*gain a f (insert t {p}) + 80*σ) := by
  obtain ⟨X,hx,hc⟩ := h.limited
  obtain ⟨D,hd,hds,hmax⟩ := strong_choice (core a) f (4*k) (threshold (4*k) σ) F
  have he : Covers (core a) X (extra F f (4*k) τ (width k) u) :=
    cover_subset ⟨hx,hc⟩ ((extra_subset le_rfl (width_pos k) hh).trans
      (subset_union_right.trans hmore))
  have hh' : Chosen F (core a) X D f (4*k) (threshold (4*k) σ) (width k) u :=
    ⟨block_sub _ _,core_size h.inj,
      cover_subset he (extra_subset (threshold_le _ hts hs) (width_pos k) le_rfl),hd,hds,hmax⟩
  refine ⟨D,hsub (strong_sub hd),hds,hh'.size,?_,hex,?_,?_⟩
  · intro p hp
    have hb := adj_high hh' he (width_pos k) (width_le k) (width_mul k)
      (t := 1) le_rfl hu hf hts hs hp (Or.inl rfl) (switch a ∅ p)
    unfold gain at hz
    simpa only [gain,insert_empty_eq,hz,mul_zero,zero_add] using hb
  · intro p t ht
    have hb := adj_high hh' he (width_pos k) (width_le k) (width_mul k)
      (t := 1) le_rfl hu hf hts hs ht (Or.inl rfl)
      (fun i hi hne => (switch a {p} t i hi hne).symm)
    simpa only [gain,mul_one] using hb
  · intro p t ht hc
    exact adj_high hh' he (width_pos k) (width_le k) (width_mul k)
      hu le_rfl hf hts hs ht (Or.inr fun E hm => hc E (hsub hm))
      (fun i hi hne => (switch a {p} t i hi hne).symm)

end
end FiveLog

end Lemmata.SpanningTreeXcLowerBound

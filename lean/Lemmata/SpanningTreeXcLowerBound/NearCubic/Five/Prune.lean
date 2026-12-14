module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Five.Load

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Prune only labels above the weighted budget, before drawing a core. -/
namespace FiveLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

variable {r b : ℕ} {D : Fin r → Bank V} {A : Fin r → Family V}
  {δ γ ρ : ℝ} {z : V}

variable {D₀ : Fin r → Bank V}

def pool (N H : Finset V) (K : ℕ) (δ : ℝ) (D₀ : Fin r → Bank V) :=
  H.filter (fun z => ∑ j, load N K (D₀ j) z ≤ δ)

def Sound (D₀ : Fin r → Bank V) (N H : Finset V) (s a K : ℕ) (ρ δ : ℝ) (A : Fin r → Family V) :=
  ∀ j, Valid (D₀ j) N (pool N H K δ D₀) s a K ρ (A j)

lemma pool_size (h : Sound D₀ N H s a K ρ δ A) (hd : 0 < δ) (hb : b ≤ H.card)
    (hc : (r:ℝ)*(2*(K:ℝ)^2) ≤ ((H.card-b:ℕ):ℝ)*δ) :
    b ≤ (pool N H K δ D₀).card := by
  let D := H \ pool N H K δ D₀
  have he : D.card = H.card - (pool N H K δ D₀).card := card_sdiff_of_subset (filter_subset _ _)
  have hl (z) (hz : z ∈ D) : δ ≤ ∑ j, load N K (D₀ j) z := by
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hz
    exact le_of_not_ge fun hh => hn (mem_filter.mpr ⟨hm,hh⟩)
  have ht := sum_le_sum hl
  rw [sum_const,nsmul_eq_mul,sum_comm] at ht
  have hh := ht.trans (sum_le_sum (fun j _ => (h j).load_sum D))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  have hj : D.card ≤ H.card-b := by
    exact_mod_cast (le_of_mul_le_mul_right (hh.trans hc) hd)
  omega

lemma with_rule {j : Fin r} (hn : z ∉ (D₀ j).active) (h : Sound D₀ N H s a K ρ δ A)
    {D : Rule V} (hd : Stored N (pool N H K δ D₀) s a K ρ (omitLabel (A j) z) D) :
    Sound (Function.update D₀ j ((D₀ j).add z D)) N H s a K ρ δ A := by
  let D₀' := Function.update D₀ j ((D₀ j).add z D)
  have hsub : pool N H K δ D₀' ⊆ pool N H K δ D₀ := by
    intro v hv
    obtain ⟨hm,hs⟩ := mem_filter.mp hv
    refine mem_filter.mpr ⟨hm,le_trans (sum_le_sum (fun i _ => ?_)) hs⟩
    by_cases he : i = j
    · subst i
      rw [show D₀' j = _ from Function.update_self j _ D₀]
      exact load_add _ _ _ _ _ _ hn
    · simp [D₀',he]
  intro i
  by_cases he : i = j
  · subst i
    rw [Function.update_self]
    exact ((h j).add hd).shrink hsub
  · rw [Function.update_of_ne he]
    exact (h i).shrink hsub

theorem prune [Fintype V] (hd : 0 < δ) (hb : b ≤ H.card)
    (hc : (r:ℝ)*(2*(K:ℝ)^2) ≤ ((H.card-b:ℕ):ℝ)*δ)
    (supply : ∀ G ⊆ H, b ≤ G.card → ∀ j : Fin r, ∀ z ∈ G,
      γ ≤ density G s (omitLabel (A j) z) →
      ∃ D, Stored N G s a K ρ (omitLabel (A j) z) D) :
    ∃ D₀ : Fin r → Bank V, Sound D₀ N H s a K ρ δ A ∧ b ≤ (pool N H K δ D₀).card ∧
      ∀ j : Fin r, ∀ z ∈ pool N H K δ D₀, γ ≤ density (pool N H K δ D₀) s (omitLabel (A j) z) →
        z ∈ (D₀ j).active := by
  let P := (univ : Finset (Finset (Fin r × V))).filter (fun Y =>
    ∃ D₀ : Fin r → Bank V, Sound D₀ N H s a K ρ δ A ∧ keys D₀ = Y)
  let D₀₀ := fun _ : Fin r => Bank.empty V
  have hne : P.Nonempty :=
    ⟨keys D₀₀,mem_filter.mpr ⟨mem_univ _,D₀₀,fun _ => valid_empty _ _ _ _ _ _ _,rfl⟩⟩
  obtain ⟨Y,hy,hmax⟩ := exists_max_image P card hne
  obtain ⟨D₀,h,rfl⟩ := (mem_filter.mp hy).2
  have hh := pool_size h hd hb hc
  refine ⟨D₀,h,hh,?_⟩
  intro j z hz hm
  by_contra hn
  obtain ⟨D,hD⟩ := supply _ (filter_subset _ _) hh j z hz hm
  have he := with_rule hn h hD
  exact (card_lt_card (more_keys hn D)).not_ge
    (hmax _ (mem_filter.mpr ⟨mem_univ _,_,he,rfl⟩))

end
end FiveLog

end Lemmata.SpanningTreeXcLowerBound

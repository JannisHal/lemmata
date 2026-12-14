module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Repair

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Simultaneous pruning with different activation thresholds and
different error budgets for the same row families. -/
namespace ThreeLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer FiveLog
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {b : ℕ} {A : ι → Family V} {γ ρ : ι → ℝ} {δ : ℝ} {z : V}

variable {D₀ : ι → Bank V}

def registry [Fintype V] (D₀ : ι → Bank V) :=
  univ.filter (fun e : ι × V => e.2 ∈ (D₀ e.1).active)
lemma increase [Fintype V] {j : ι} (hn : z ∉ (D₀ j).active) (D : Rule V) :
    registry D₀ ⊂ registry (Function.update D₀ j ((D₀ j).add z D)) := by
  let D₀' := Function.update D₀ j ((D₀ j).add z D)
  constructor
  · intro e he
    obtain ⟨e₁,e₂⟩ := e
    simp only [registry,mem_filter,mem_univ,true_and] at he ⊢
    by_cases h : e₁ = j
    · subst e₁
      simp [Bank.add,he]
    · simpa [h] using he
  · intro hs
    have hm : (j,z) ∈ registry D₀' := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      change z ∈ (D₀' j).active
      simp [D₀',Bank.add]
    exact hn (mem_filter.mp (hs hm)).2
def surplus (N H : Finset V) (K : ℕ) (δ : ℝ) (D₀ : ι → Bank V) :=
  H.filter (fun z => ∑ j, load N K (D₀ j) z ≤ δ)

def Coherent (D₀ : ι → Bank V) (N H : Finset V) (s a K : ℕ) (ρ : ι → ℝ) (δ : ℝ) (A : ι → Family V) :=
  ∀ j, Valid (D₀ j) N (surplus N H K δ D₀) s a K (ρ j) (A j)

omit [DecidableEq ι] in
lemma surplus_size (h : Coherent D₀ N H s a K ρ δ A) (hd : 0 < δ) (hb : b ≤ H.card)
    (hc : (Fintype.card ι:ℝ)*(2*(K:ℝ)^2) ≤ ((H.card-b:ℕ):ℝ)*δ) :
    b ≤ (surplus N H K δ D₀).card := by
  let D := H \ surplus N H K δ D₀
  have he : D.card = H.card - (surplus N H K δ D₀).card := card_sdiff_of_subset (filter_subset _ _)
  have hl (z) (hz : z ∈ D) : δ ≤ ∑ j, load N K (D₀ j) z := by
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hz
    exact le_of_not_ge fun hh => hn (mem_filter.mpr ⟨hm,hh⟩)
  have ht := sum_le_sum hl
  rw [sum_const,nsmul_eq_mul,sum_comm] at ht
  have hh := ht.trans (sum_le_sum (fun j _ => (h j).load_sum D))
  rw [sum_const,card_univ,nsmul_eq_mul] at hh
  have hj : D.card ≤ H.card-b := by
    exact_mod_cast (le_of_mul_le_mul_right (hh.trans hc) hd)
  omega

lemma activate {j : ι} (hn : z ∉ (D₀ j).active) (h : Coherent D₀ N H s a K ρ δ A)
    {D : Rule V} (hd : Stored N (surplus N H K δ D₀) s a K (ρ j) (omitLabel (A j) z) D) :
    Coherent (Function.update D₀ j ((D₀ j).add z D)) N H s a K ρ δ A := by
  let D₀' := Function.update D₀ j ((D₀ j).add z D)
  have hsub : surplus N H K δ D₀' ⊆ surplus N H K δ D₀ := by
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
    (hc : (Fintype.card ι:ℝ)*(2*(K:ℝ)^2) ≤ ((H.card-b:ℕ):ℝ)*δ)
    (supply : ∀ G ⊆ H, b ≤ G.card → ∀ j : ι, ∀ z ∈ G,
      γ j ≤ density G s (omitLabel (A j) z) →
      ∃ D, Stored N G s a K (ρ j) (omitLabel (A j) z) D) :
    ∃ D₀ : ι → Bank V, Coherent D₀ N H s a K ρ δ A ∧ b ≤ (surplus N H K δ D₀).card ∧
      ∀ j : ι, ∀ z ∈ surplus N H K δ D₀, γ j ≤ density (surplus N H K δ D₀) s (omitLabel (A j) z) →
        z ∈ (D₀ j).active := by
  let P := (univ : Finset (Finset (ι × V))).filter (fun Y =>
    ∃ D₀ : ι → Bank V, Coherent D₀ N H s a K ρ δ A ∧ registry D₀ = Y)
  let D₀₀ := fun _ : ι => Bank.empty V
  have hne : P.Nonempty :=
    ⟨registry D₀₀,mem_filter.mpr ⟨mem_univ _,D₀₀,fun _ => valid_empty _ _ _ _ _ _ _,rfl⟩⟩
  obtain ⟨Y,hy,hmax⟩ := exists_max_image P card hne
  obtain ⟨D₀,h,rfl⟩ := (mem_filter.mp hy).2
  have hh := surplus_size h hd hb hc
  refine ⟨D₀,h,hh,?_⟩
  intro j z hz hm
  by_contra hn
  obtain ⟨D,hD⟩ := supply _ (filter_subset _ _) hh j z hz hm
  have he := activate hn h hD
  exact (card_lt_card (increase hn D)).not_ge
    (hmax _ (mem_filter.mpr ⟨mem_univ _,_,he,rfl⟩))

end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound

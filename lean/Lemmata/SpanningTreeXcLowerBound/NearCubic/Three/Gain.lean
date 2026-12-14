module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Refine

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Conditional means at the chosen omission patterns. -/
namespace ThreeLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer FiveLog
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

open BranchingLists
variable {k t n : ℕ} {b a' R τ σ μ u ε : ℝ} {f g : Finset V → ℝ} {w : Draw (Role k t) F}
    {J : Finset (Pos k t)} {D : Finset V} {L M : Family V}

lemma core_size (hw : Function.Injective (value w)) : (core w).card = arity k t := by
  rw [core,block,card_image_of_injective _ hw,card_univ,card_role,arity]

lemma core_sub (w : Draw (Role k t) F) : core w ⊆ F := block_sub _ _
def pattern (w : Draw (Role k t) F) (J : Finset (Pos k t)) := core w \ lab w J
def gain (w : Draw (Role k t) F) (f : Finset V → ℝ) (J : Finset (Pos k t)) :=
  BranchingLists.cond F (core w) (pattern w J) f

lemma gain_nn (w : Draw (Role k t) F) (hf : ∀ W, 0 ≤ f W) (J : Finset (Pos k t)) :
    0 ≤ gain w f J :=
  mul_nonneg (by positivity) (mean_nn _ (masked_nn _ _ hf))

lemma switch (w : Draw (Role k t) F) (J : Finset (Pos k t)) (p : Pos k t)
    (z : V) (_ : z ∈ core w) (hne : z ≠ label w p) :
    z ∈ pattern w (insert p J) ↔ z ∈ pattern w J := by
  simp [pattern,lab,hne]

lemma pattern_sub (w : Draw (Role k t) F) (J : Finset (Pos k t)) :
    pattern w J ⊆ core w := sdiff_subset

lemma gain_cap (w : Draw (Role k t) F) (hf : ∀ W, f W ≤ 1) (J : Finset (Pos k t)) :
    gain w f J ≤ 1 := by
  rw [gain,BranchingMean.condition (show core w ⊆ F from block_sub _ _)
    (show pattern w J ⊆ core w from sdiff_subset) f]
  exact (ber_mono (by norm_num) (by norm_num) (fun W _ => hf _)).trans (ber_const _ _ _).le

lemma gain_compare (h : ∀ X ⊆ F, X ∩ core w = pattern w J → b*f X ≤ a'*g X) :
    b*gain w f J ≤ a'*gain w g J := by
  unfold gain BranchingLists.cond mean
  rw [mul_left_comm b,mul_left_comm a']
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← ber_scale,← ber_scale]
  apply ber_mono (by norm_num) (by norm_num)
  intro X hx
  simp only [masked,inter_eq_left.mpr (show pattern w J ⊆ core w from sdiff_subset)]
  split
  · exact h _ hx (by assumption)
  · simp

lemma gain_equal (h : ∀ X ⊆ F, X ∩ core w = pattern w J → b*f X = a'*g X) :
    b*gain w f J = a'*gain w g J :=
  le_antisymm (gain_compare fun X hx hX => (h X hx hX).le)
    (gain_compare fun X hx hX => (h X hx hX).ge)

def atZero (w : Draw (Role k t) F) (f : Finset V → ℝ) :=
  ∀ X ⊆ F, X ∩ core w = pattern w ∅ → f X = 0

lemma gain_zero (h : atZero w f) : gain w f ∅ = 0 := by
  have he := gain_equal (w := w) (J := ∅) (b := 1) (f := f) (g := f) (a' := 0)
    fun X hx hi => by simp [h X hx hi]
  simpa using he

lemma clipped_zero (n : ℕ) (hf : ∀ X, 0 ≤ f X) (hz : atZero w f) (t : ℕ) :
    gain w (clipped n f t) ∅ = 0 :=
  gain_zero fun X hx hi => clipped_off _ hf _ _ (by rw [hz X hx hi]; exact lt_irrefl _)

def Light (w : Draw (Role k t) F) (f : Finset V → ℝ) (μ : ℝ) (L : Family V) :=
  ∀ i j, special L i j w →
    mean F (fun X => if label w (x i j.castSucc) ∈ X then 0 else f X) ≤ μ

lemma Light.loses (he : Light w f μ L) (hf : ∀ X, 0 ≤ f X)
    (h : Stable F (core w) D m u μ f) (hz : gain w f ∅ = 0) (hu : 1 ≤ u)
    (i : Fin k) (j : Fin t) (hi : special L i j w) :
    gain w f {x i j.castSucc} ≤ 80*μ := by
  let p := x i j.castSucc
  by_cases hp : label w p ∈ D
  · apply h.rare
    refine le_trans ?_ (he _ _ hi)
    apply ber_mono (by norm_num) (by norm_num)
    intro X _
    by_cases hh : label w p ∈ X
    · have hne : X ∩ D ≠ pattern w {p} ∩ D := by
        intro h'
        have hs := (mem_inter.mp (show label w p ∈ pattern w {p} ∩ D from
          h' ▸ (mem_inter.mpr ⟨hh,hp⟩ : label w p ∈ X ∩ D))).1
        exact (mem_sdiff.mp hs).2 (mem_image_of_mem _ (mem_singleton_self _))
      change masked D (pattern w {p}) f X ≤ if label w p ∈ X then 0 else f X
      rw [masked,ite_eq_right hne,ite_eq_left hh]
    · change masked D (pattern w {p}) f X ≤ if label w p ∈ X then 0 else f X
      rw [masked,ite_eq_right hh]
      split
      · exact le_rfl
      · exact hf _
  · have hh := h.adj le_rfl hu hp (Or.inl rfl) (switch w ∅ p)
    unfold gain at hz
    simpa only [gain,insert_empty_eq,hz,mul_zero,zero_add] using hh

end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound

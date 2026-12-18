module

public import Lemmata.BoundedIndependence.FixedHost.SplitMatroid.Half
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.SplitMatroid
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
A finite layer-cake argument. A comparison on upper level sets of
a nonnegative weight function sums to the corresponding linear
comparison. There is no assumption of distinct weights.
-/
variable {E X : Type}

lemma levels (w f : E → ℝ) (S : Finset E) (a : ℝ)
    (hw : ∀ i ∈ S, a ≤ w i)
    (h : ∀ b : ℝ, a < b → 0 ≤ ∑ i ∈ S.filter (fun i => b ≤ w i), f i) :
    0 ≤ ∑ i ∈ S, (w i-a)*f i := by
  classical
  induction S using Finset.strongInductionOn generalizing a with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hs
    · simp
    obtain ⟨j,hj,hmin⟩ := exists_min_image S w hs
    let T := S.filter fun i => w j < w i
    have hT : T ⊂ S := ⟨filter_subset _ _,fun h => by
      have hh := (mem_filter.mp (h hj)).2
      exact lt_irrefl _ hh⟩
    have h0 : 0 ≤ ∑ i ∈ T, (w i-w j)*f i := by
      apply ih T hT (w j) (fun i hi => (mem_filter.mp hi).2.le)
      intro b hb
      have he : T.filter (fun i => b ≤ w i) = S.filter (fun i => b ≤ w i) := by
        ext i
        simp only [T,mem_filter]
        exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hb.trans_le h.2⟩,h.2⟩⟩
      rw [he]
      exact h b ((hw _ hj).trans_lt hb)
    have h1 : 0 ≤ (w j-a)*(∑ i ∈ S, f i) := by
      rcases (hw j hj).eq_or_lt with he|hl
      · rw [he,sub_self,zero_mul]
      · have hh := h (w j) hl
        rw [filter_eq_self.mpr hmin] at hh
        exact mul_nonneg (by linarith) hh
    have he : (∑ i ∈ T, (w i-w j)*f i) = ∑ i ∈ S, (w i-w j)*f i := by
      apply sum_subset hT.1
      intro i hi hn
      have hh : w i = w j := le_antisymm
        (not_lt.mp fun h => hn (mem_filter.mpr ⟨hi,h⟩)) (hmin _ hi)
      rw [hh,sub_self,zero_mul]
    rw [he] at h0
    refine le_trans (add_nonneg h0 h1) (le_of_eq ?_)
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring

variable [Fintype E] [DecidableEq E]

def point (B : Finset E) (i : E) : ℝ := if i ∈ B then 1 else 0

omit [Fintype E] in
lemma point_sum (B W : Finset E) : ∑ i ∈ W, point B i = ((W ∩ B).card:ℝ) := by
  simp only [point,← sum_filter]
  rw [show W.filter (· ∈ B) = W ∩ B by ext; simp]
  simp

lemma point_weight (w : E → ℝ) (B : Finset E) :
    ∑ i, w i * point B i = ∑ i ∈ B, w i := by
  simp [point]

namespace Rules.Keep
variable {G : Rules E X} {K : G.Keep} {p : E → ℝ}

theorem weighted (h : K.Relax p) (hG : ∃ B, G.Base B) (w : E → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ B, G.Base B ∧ ∑ i, w i * p i ≤ 2*(∑ i ∈ B, w i) := by
  classical
  let L := fun a : ℝ => univ.filter (fun i => a ≤ w i)
  let T := (univ : Finset (Finset E)).filter fun U => ∃ a, U = L a
  have hc : ∀ S ∈ T, ∀ U ∈ T, S ⊆ U ∨ U ⊆ S := by
    intro S hs U hu
    obtain ⟨a,rfl⟩ := (mem_filter.mp hs).2
    obtain ⟨b,rfl⟩ := (mem_filter.mp hu).2
    rcases le_total b a with h|h
    · exact .inl (fun i hi => mem_filter.mpr ⟨mem_univ _,h.trans (mem_filter.mp hi).2⟩)
    · exact .inr (fun i hi => mem_filter.mpr ⟨mem_univ _,h.trans (mem_filter.mp hi).2⟩)
  obtain ⟨B,hB,hbest⟩ := G.chain_base hG T hc
  let f := fun i => 2 * point B i - p i
  have hl (a : ℝ) (_ : 0 < a) : 0 ≤ ∑ i ∈ L a, f i := by
    simp only [f,sum_sub_distrib,← mul_sum,point_sum,sub_nonneg]
    exact twice h (hbest _ (mem_filter.mpr ⟨mem_univ _,a,rfl⟩))
  have hh := levels w f univ 0 (fun i _ => hw i) hl
  simp only [f,sub_zero,mul_sub,mul_left_comm _ (2:ℝ),sum_sub_distrib,
    ← mul_sum,point_weight,sub_nonneg] at hh
  exact ⟨B,hB,hh⟩

end Rules.Keep

end FixedHost.Rank.SplitMatroid

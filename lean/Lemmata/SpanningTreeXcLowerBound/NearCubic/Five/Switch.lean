module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Five.Tier

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! A product is compared at ordinary precision whenever possible.
Failures are billed once per product and per tier. -/
namespace FiveLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

open BranchingLists
variable {k r n q Q : ℕ} [NeZero k] {τ σ u η b : ℝ} {f : Finset V → ℝ}
    {w : Draw (Role k) F} {o : V → Fin k} {D : Bank V}

def debit (W : Finset V) (A : Family V) (D : Bank V) (L : Tier → Family V)
    (w : Draw (Role k) F) (o : V → Fin k) (σ u : ℝ) :=
  ∑ t, weights k σ u t * test (¬Good W A D (L t) w o)

lemma debit_nn (W : Finset V) (A : Family V) (D : Bank V) (L : Tier → Family V)
    (w : Draw (Role k) F) (o : V → Fin k) (hs : 0 ≤ σ) (hu : 0 ≤ u) :
    0 ≤ debit W A D L w o σ u :=
  sum_nonneg fun _ _ => mul_nonneg (weights_nn _ hs hu _) (test_nn _)

lemma debit_le {L : Tier → Family V} (hs : 0 ≤ σ) (hu : 0 ≤ u)
    (t : Tier) (h : ¬ Good W B D (L t) w o) :
    weights k σ u t ≤ debit W B D L w o σ u := by
  have hh := single_le_sum (s := univ)
    (fun i _ => mul_nonneg (weights_nn k hs hu i)
      (test_nn (¬Good W B D (L i) w o))) (mem_univ t)
  rw [yes h,mul_one] at hh
  exact hh

theorem switch_score (p : Parameters k F.card K q Q τ σ u η)
    (hn : 0 < n) (hp : (n:ℝ)^2 ≤ 2^k)
    (c : Control n w b f)
    (hw : Function.Injective (value w)) (hm : ∃ X, Covers (core w) X (wall n k τ F f))
    (he : ∀ t, Good W B D (lists n k τ σ u F f t) w o →
      Protected w f τ (lists n k τ σ u F f t))
    (hd : debit W B D (lists n k τ σ u F f) w o σ u < 1) :
    Score w b f (4*n*k*τ + debit W B D (lists n k τ σ u F f) w o σ u / 4) := by
  have hs := p.high.pos.le
  have hu := zero_le_one.trans p.coarse
  have ht := p.low
  have hn' : 0 ≤ 4*(n:ℝ)*k*τ := by positivity
  let L := lists n k τ σ u F f
  let e := debit W B D L w o σ u
  have hen : 0 ≤ e := debit_nn _ _ _ _ _ _ hs hu
  by_cases h₀ : Good W B D (L none) w o
  · obtain ⟨X,hx⟩ := hm
    have hreg : Regular (thin k τ F f) (wide k τ F f) w :=
      ⟨hw,⟨X,cover_subset hx subset_union_left⟩,subset_union_left,h₀.safe⟩
    exact (c.ordinary hreg ht (he none h₀)).enlarge (le_add_of_nonneg_right (by
      exact div_nonneg hen (by norm_num)))
  have ed₀ : 20480*(k:ℝ)*σ ≤ e := debit_le hs hu none h₀
  by_cases h₁ : Good W B D (L (some true)) w o
  · have hreg : Regular (top n k σ (fine k) F f) (wall n k τ F f) w :=
      ⟨hw,hm,top_wall le_rfl p.tsmall hs,h₁.safe⟩
    have hclose : 1+1/(50*fine k) ≤ mult k + 0 := by simp [fine,mult]
    refine (c.higher hn hp hreg (fine_one k) le_rfl p.tsmall hs
      (he _ h₁) le_rfl hclose).enlarge ?_
    change _ ≤ 4*n*k*τ + e/4
    linarith
  have ed₁ : 288*(1/u) ≤ e := debit_le hs hu (some true) h₁
  have h₂ : Good W B D (L (some false)) w o := by
    by_contra h₂
    exact not_lt.mpr (debit_le hs hu (some false) h₂) hd
  have hreg : Regular (top n k σ u F f) (wall n k τ F f) w :=
    ⟨hw,hm,top_wall p.upper p.tsmall hs,h₂.safe⟩
  have hclose : 1+1/(50*u) ≤ mult k + 1/u := by
    have hu' : 0 < u := by linarith [p.coarse]
    exact add_le_add (mult_one _) (one_div_le_one_div_of_le hu' (by linarith))
  refine (c.higher hn hp hreg p.coarse p.upper p.tsmall hs
    (he _ h₂) (by positivity) hclose).enlarge ?_
  have h₃ : 20480*(k:ℝ)*σ + 288*(1/u) ≤ e := by
    unfold e debit
    rw [tier_sum,yes h₀,yes h₁,no (not_not.mpr h₂)]
    simp [weights,tiers]
  change _ ≤ 4*n*k*τ + e/4
  linarith

end
end FiveLog

end Lemmata.SpanningTreeXcLowerBound

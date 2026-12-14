module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Prices

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Each product may choose which of its comparisons to use. Its
bill is part of the same global budget. -/
namespace ThreeLog
open Finset Real BranchingDraw BranchingLayer LinearLayer FiveLog
open BranchingSpread hiding trial
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

open BranchingLists
variable {k t n : ℕ} {b a' R τ σ μ u ε : ℝ} {f g : Finset V → ℝ} {w : Draw (Role k t) F}
    {J : Finset (Pos k t)} {D : Finset V} {L M : Family V}
variable {q Q : ℕ} {η : ℝ} {ok : Tier → Prop}

def debit (m : ℕ) (σ u : ℝ) (ok : Tier → Prop) :=
  ∑ l, weights m σ u l * test (¬ok l)

lemma debit_nn (m : ℕ) (ok : Tier → Prop) (hs : 0 ≤ σ) (hu : 0 ≤ u) :
    0 ≤ debit m σ u ok :=
  sum_nonneg fun _ _ => mul_nonneg (weights_nn _ hs hu _) (test_nn _)

lemma debit_le (m : ℕ) (hs : 0 ≤ σ) (hu : 0 ≤ u) (l : Tier) (h : ¬ok l) :
    weights m σ u l ≤ debit m σ u ok := by
  have hh := single_le_sum (s := univ)
    (fun i _ => mul_nonneg (weights_nn m hs hu i) (test_nn (¬ok i))) (mem_univ l)
  rw [yes h,mul_one] at hh
  exact hh

def cutoffAt (τ σ : ℝ) := tiers τ σ σ

structure Use [NeZero k] (n : ℕ) (w : Draw (Role k t) F) (τ σ R u : ℝ)
    (f : Finset V → ℝ) (ok : Tier → Prop) : Prop where
  blocked : ∀ l, ok l → ¬ThreeLog.blocked (lists n (arity k t) τ σ R F f l) w
  bent : ∀ l, ok l → ¬ThreeLog.bent (nearLists n (arity k t) τ σ u F f l) w
  light : ∀ l, ok l → Light w (present f) (cutoffAt τ σ l) (lists n (arity k t) τ σ R F f l)

theorem switch_score [NeZero k] (p : Parameters (arity k t) F.card K q Q μ τ σ R u η)
    (hn : 0 < n) (hp : (n:ℝ)^2 ≤ 2^(arity k t))
    (c : Control n w b f) (h : Prepared n w μ τ f) (he : Use n w τ σ R u f ok)
    (hd : debit (arity k t) σ u ok < 1) :
    Score R w b f (80*n*arity k t*τ + debit (arity k t) σ u ok / 4) := by
  have hs := p.high.pos.le
  have hu := zero_le_one.trans p.coarse
  have ht := (p.mp.trans_le p.mt).le
  have hn' : 0 ≤ 80*(n:ℝ)*arity k t*τ := by positivity
  let e := debit (arity k t) σ u ok
  have hen : 0 ≤ e := debit_nn _ _ hs hu
  by_cases h₀ : ok none
  · exact (c.ordinary h p.ratio p.ratio_up p.mt (he.blocked none h₀) (he.bent none h₀)
      (he.light none h₀)).enlarge (le_add_of_nonneg_right (div_nonneg hen (by norm_num)))
  have ed₀ : 20480*(arity k t:ℝ)*σ ≤ e := debit_le _ hs hu none h₀
  by_cases h₁ : ok (some true)
  · refine (c.higher h hn hp p.ratio p.ratio_up p.mt p.ts (fine_one _) le_rfl
      (he.blocked _ h₁) (he.bent _ h₁) (he.light _ h₁) (le_refl 0) (by simp)).enlarge ?_
    change _ ≤ 80*n*arity k t*τ + e/4
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (arity k t)) hs]
  have h₂ : ok (some false) := by
    by_contra h₂
    exact not_lt.mpr (debit_le _ hs hu (some false) h₂) hd
  have hclose : factor u ≤ factor (fine (arity k t)) + 1/u := by
    have hu' : 0 < u := by linarith [p.coarse]
    exact add_le_add (factor_one (fine_one _)) (one_div_le_one_div_of_le hu' (by linarith))
  refine (c.higher h hn hp p.ratio p.ratio_up p.mt p.ts p.coarse p.upper
    (he.blocked _ h₂) (he.bent _ h₂) (he.light _ h₂) (by positivity) hclose).enlarge ?_
  have h₃ : 20480*(arity k t:ℝ)*σ + 288*(1/u) ≤ e := by
    unfold e debit
    rw [tier_sum,yes h₀,yes h₁,no (not_not.mpr h₂)]
    simp [weights,tiers]
  change _ ≤ 80*n*arity k t*τ + e/4
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (arity k t)) hs]

end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound

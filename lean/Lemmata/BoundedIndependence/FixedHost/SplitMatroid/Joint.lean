module

public import Lemmata.BoundedIndependence.FixedHost.SplitMatroid.Growth
public import Mathlib.Combinatorics.Matroid.Constructions
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.SplitMatroid
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Place the two guarantees on one family. The construction depends
only on the maximum-weight target b. It simultaneously gives the
minimum-cost estimate at every finite factor, including growing ones.
-/
open Power
variable {b : ℝ}

theorem joint (hb : b < 2) :
    ∃ c g : ℝ, 0 < c ∧ 0 < g ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ M : Matroid (Fin N), Tower.Bounds b c M ∧ Tradeoff g N M := by
  obtain ⟨t,ht,ht'⟩ := near_two hb
  have hp : 0 < margin t := by unfold margin; positivity
  obtain ⟨c,u,δ,hc,hu,_,hg,N₀,h₀⟩ := Local.parameters (k := width t) hp (rate_pos ht)
  refine ⟨c,coefficient (width t) (rate t),hc,coefficient_pos _ (rate_pos ht),
    max N₀ (stride t),?_⟩
  intro N hN
  obtain ⟨hN,hS⟩ := max_le_iff.mp hN
  obtain ⟨n,hn,hrate,⟨e⟩⟩ := sizes ht hS
  obtain ⟨hm,hr,ha,hl⟩ := dims ht hn
  obtain ⟨A,G⟩ := generator ht hn
  obtain ⟨hd,hsize⟩ := h₀ N hN n hrate
  have hcaps := G.uniform_caps e hr ha hl
  obtain ⟨hr',⟨F⟩⟩ := upper_two hcaps
  rw [Fintype.card_fin] at hr'
  refine ⟨G.matroid e hr ha,⟨G.all_elements _ _ _,hcaps,hr',⟨F⟩,⟨F.toSDP⟩,?_⟩,
    G.tradeoff e ht hn hrate hd⟩
  intro P R _ _ _ α hα hα'
  obtain ⟨hL,hD⟩ := G.finite (P := P) (R := R) e hr ha hm (zero_le_one.trans hα)
    (comparison t n (hα'.trans ht')) hp hu hd hg
  exact ⟨fun F => hsize _ (hL F),fun F => hsize _ (hD F)⟩

theorem simultaneous (hb : b < 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∃ M : (N : ℕ) → Matroid (Fin N),
      (∀ N : ℕ, N₀ ≤ N → Tower.Bounds b c (M N)) ∧
      ∀ K a : ℝ, 0 < K → a < 2/3 →
      ∃ c' : ℝ, 0 < c' ∧ ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
      ∀ (P R : Type) [AddCommGroup P] [Module ℝ P] [Fintype R] (α : ℝ),
        1 ≤ α → α ≤ K*(N:ℝ)^a →
        (MinLP (M N) P R α → exp (c'*(N:ℝ)^nearDegree a) ≤ Fintype.card R) ∧
        (MinSDP (M N) P R α → exp (c'*(N:ℝ)^nearDegree a) ≤ Fintype.card R) := by
  classical
  obtain ⟨c,g,hc,hg,N₀,h⟩ := joint hb
  choose A hA using h
  let M : (N : ℕ) → Matroid (Fin N) := fun N =>
    if hn : N₀ ≤ N then A N hn else Matroid.loopyOn Set.univ
  have hm (N : ℕ) (hn : N₀ ≤ N) : Tower.Bounds b c (M N) ∧ Tradeoff g N (M N) := by
    simpa only [M,hn,↓reduceDIte] using hA N hn
  refine ⟨c,hc,N₀,M,fun N hn => (hm N hn).1,?_⟩
  intro K a hK ha
  obtain ⟨c',hc',N₁,h₁⟩ := Tradeoff.lower hg hK ha
  refine ⟨c',hc',max N₀ N₁,?_⟩
  intro N hn
  obtain ⟨h0,h1⟩ := max_le_iff.mp hn
  exact h₁ N h1 _ (hm N h0).2

end FixedHost.Rank.SplitMatroid

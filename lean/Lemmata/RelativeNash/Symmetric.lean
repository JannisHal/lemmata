module

public import Lemmata.RelativeNash.Hybrid

@[expose] public section

/-!
Symmetric games use the same array of payoffs with each player's own
action listed first. A single equilibrium distribution may be sampled
once and used on both sides.
-/

noncomputable section

namespace Lemmata.RelativeNash

open Lemmata.RelativeNash.FixedPoint
open Finset Set

variable {I : Type} [Fintype I] [Nonempty I]

/-- A fixed point of the single best reply correspondence is a symmetric
Nash equilibrium. -/
theorem symmetric_nash (A : I → I → ℝ) :
    ∃ p, p ∈ replies (vals A p) := by
  classical
  let S := distSet I
  let f : S → Set (I → ℝ) := fun z => replies (vals A z.1)
  have hn : S.Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty I›
    exact ⟨_, point_mem i⟩
  have hg : closedGraph f := by
    apply closed_replies (X := S × (I → ℝ)) (fun z => z.2) (fun z => vals A z.1.1)
    · fun_prop
    · have hproj : Continuous (fun z : S × (I → ℝ) => (z.1.val : I → ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      exact continuous_pi fun i => continuous_finsetSum _ fun j _ =>
        ((continuous_apply j).comp hproj).mul continuous_const
  have hv : ∀ z, f z ⊆ S ∧ Convex ℝ (f z) ∧ (f z).Nonempty :=
    fun z => ⟨fun _ h => h.1, convex_replies _, replies_nonempty _⟩
  obtain ⟨z, hz⟩ := kakutani_fixed_point S (convex_dist I) (compact_dist I) hn f hg hv
  exact ⟨z.1, hz⟩

theorem symmetric_reserve {A : I → I → ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {a : I → ℝ} (ha : a ∈ distSet I) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ x, RelativeANE t A A x x ∧ ∀ i, t * a i ≤ x i := by
  obtain ⟨p, hp⟩ := symmetric_nash (transformed A t a)
  have hpd := hp.1
  have hx := mix_dist ht ht1 hpd ha
  rw [vals_transformed _ _ _ hpd] at hp
  have h := good_of_reply hA ht ht1 ha hx hp
  exact ⟨_, ⟨hx, hx, h, h⟩, mix_lower ht1 hpd a⟩

theorem symmetric_floor_support [DecidableEq I] {A : I → I → ℝ} {f : ℝ}
    (hf : 0 ≤ f) (hA : ∀ i j, f ≤ A i j ∧ A i j ≤ 1)
    {t : ℝ} (ht : 0 < t) (ht2 : 2*t ≤ 1) {k : ℕ} (hk : 0 < k)
    (hki : Real.log (2 * Fintype.card I) ≤ (k : ℝ) * t ^ 2 * max t f / 16) :
    ∃ x, RelativeANE (2*t) A A x x ∧ Short t k x := by
  obtain ⟨F, iA, jA, cA, hcA, hscA, hF, hmaxA⟩ :=
    normalize_nonnegative (A := A) (fun i j => hf.trans (hA i j).1)
  let a := fun i => if jA = i then (1 : ℝ) else 0
  have ha : a ∈ distSet I := point_mem jA
  have ht1 : t ≤ 1 := by linarith
  have hloF := normalized_floor hA hscA hF hmaxA
  obtain ⟨p, hp⟩ := symmetric_nash (transformed F t a)
  have hloA : 1 ≤ avg a (F iA) := by simp [avg, a, ite_mul, hmaxA]
  obtain ⟨w, s, hw, hs, hsub, hclose⟩ := concentrate_at_scale
    (transformed_unit hF ht.le ht1 ha) hp.1 ht ht1 hp.2 hk
    (sample_budget hF hloF ht.le ht1 ha hp.1 hloA hp hki)
  have hp' := frequency_dist hk hw
  have hg := good_scale hcA hscA (good_sample hF ht.le ht2 ha ha hp.1 hp hp' hp'
    (fun i hi => (hsub i (positive_frequency hi)).2) hclose)
  have hx := mix_dist ht.le ht1 hp' ha
  exact ⟨_, ⟨hx, hx, hg, hg⟩, short_mix jA hw hs (fun j hj => (hsub j hj).1)⟩

theorem symmetric_logarithmic_support [DecidableEq I]
    {A : I → I → ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {k : ℕ} (hk : 0 < k)
    (hki : Real.log (2 * Fintype.card I) ≤ (k : ℝ) * ε ^ 3 / 128) :
    ∃ x, RelativeANE ε A A x x ∧ Short (ε/2) k x := by
  obtain ⟨F, _, _, cA, hcA, hscA, hF, _⟩ := normalize_nonnegative hA
  have ht : 0 < ε/2 := by positivity
  have hte : 2*(ε/2) = ε := by ring
  obtain ⟨x, h, hx⟩ := symmetric_floor_support (le_refl (0:ℝ)) hF ht
    (hte.le.trans hε1) hk (by rw [max_eq_left ht.le]; linarith only [hki])
  rw [hte] at h
  have hg := good_scale hcA hscA h.2.2.1
  exact ⟨x, ⟨h.1, h.1, hg, hg⟩, hx⟩

theorem symmetric_hybrid_support [DecidableEq I]
    {A : I → I → ℝ} (hA : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hr : 0 < ε+δ) (hr1 : ε+δ ≤ 1)
    {k : ℕ} (hk : 0 < k)
    (hki : Real.log (2 * Fintype.card I) ≤ (k : ℝ) * hybridScale ε δ / 1024) :
    ∃ x, HybridANE ε δ A A x x ∧ Short ((ε+δ)/4) k x := by
  have ht : 0 < (ε+δ)/4 := by linarith
  have hh : 0 < (ε+δ)/2 := by linarith
  have hδ2 : 0 ≤ δ/2 := by positivity
  let f := (δ/2)/((ε+δ)/2 + δ/2)
  have hf : 0 ≤ f := div_nonneg hδ2 (add_nonneg hh.le hδ2)
  have hf1 : f ≤ 1 := (div_le_one (add_pos_of_pos_of_nonneg hh hδ2)).mpr (by linarith)
  have hs := hybrid_budget hε hδ hr k
  obtain ⟨x, h, hx⟩ := symmetric_floor_support hf (floor_unit hA hf1)
    ht (by linarith) hk (hki.trans hs)
  rw [show 2*((ε+δ)/4) = (ε+δ)/2 by ring] at h
  have hg := (floor_equivalence A A x x hh hδ2).mp h
  have hg' := hybrid_of_half hA hg.1 hε hδ hg.2.2.1
  exact ⟨x, ⟨hg.1, hg.1, hg', hg'⟩, hx⟩

end Lemmata.RelativeNash

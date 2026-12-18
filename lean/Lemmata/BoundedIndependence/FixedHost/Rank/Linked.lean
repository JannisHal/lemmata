module

public import Lemmata.BoundedIndependence.FixedHost.Rank.Family
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank
open Finset
open Real (exp log)

open Filter Topology

lemma small_eventually {δ a : ℝ} (hδ : 0 < δ) (ha : 0 < a) :
    ∀ᶠ m : ℕ in atTop, (radiusAt m a : ℝ) ≤ δ*m := by
  have ht := (tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop (1/δ)),eventually_gt_atTop 0] with m h hm
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  change 1/δ ≤ (m:ℝ)^a at h
  have hp := (div_le_iff₀ hδ).mp h
  refine le_trans (Nat.floor_le (by positivity : 0 ≤ (m:ℝ)^(1-a))) ?_
  rw [Real.rpow_sub hm',Real.rpow_one,div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hp hm'.le]

variable {L n : ℕ} {a ρ δ κ : ℝ}
  {S : Fin (L*n) → Finset (Fin (3*n))} {D : Finset (Fin (L*n))}

lemma hard_far (g : GoodHost L n κ δ S D) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    Hard S (word D) δ (exp (scale κ * δ^(3/2:ℝ) / 4 * ↑(L*n))) := by
  intro E R _ _ _ P
  have hm : 1 ≤ ((L*n:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ L*n by have := g.large; omega)
  refine le_trans ?_ (g.prices _ δ hδ.le hδ' E R P)
  apply Real.exp_le_exp.mpr
  linarith [Real.log_nonneg hm]

/-- The two hard targets belong to the same fixed system. The smaller
error support may be chosen inside the larger one. -/
def Linked (S : Fin (L*n) → Finset (Fin (3*n))) (D : Finset (Fin (L*n)))
    (δ ρ a β c f : ℝ) : Prop :=
  let m := ((L*n:ℕ):ℝ)
  let e := radiusAt m a
  δ*m < D.card ∧ Distance S (word D) D.card ∧
  Hard S (word D) δ (exp (f*m)) ∧
  ∃ T ⊆ D, T.card = e ∧ Distance S (word T) e ∧
    Hard S (word T) (ρ*e/m) (exp (c*m^β))

theorem linked_at {L : ℕ} (hL : 0 < L) (hκ : 0 < κ)
    (hδ : 0 < δ) (hδ' : δ < 1/2) (ha : 0 < a) (ha' : a < 2/3)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    ∃ c f : ℝ, 0 < c ∧ 0 < f ∧ ∀ᶠ n : ℕ in atTop, ∀ S D, GoodHost L n κ δ S D →
      Linked S D δ ρ a (nearDegree a) c f := by
  obtain ⟨c,hc,M,hh⟩ := near_lp ha.le ha' hρ hρ' hκ
  obtain ⟨B,hB⟩ := eventually_atTop.mp (small_eventually hδ ha)
  have := scale_pos hκ
  refine ⟨c,scale κ*δ^(3/2:ℝ)/4,hc,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop B] with n hn hn' S D g
  have hmn := Nat.le_mul_of_pos_left n hL
  have he : radiusAt (L*n:ℕ) a ≤ D.card := by
    exact_mod_cast ((hB (L*n) (hn'.trans hmn)).trans g.far.le)
  obtain ⟨T,hT,ht⟩ := exists_subset_card_eq he
  have hdist := g.nearest T hT
  rw [ht] at hdist
  refine ⟨g.far,g.nearest D (Subset.rfl),hard_far g hδ (by linarith),T,hT,ht,hdist,?_⟩
  have hm := g.large
  let _ : Nonempty (Fin (L*n)) := ⟨⟨0,by omega⟩⟩
  obtain ⟨d,hd,hi⟩ := g.independent
  have hm' : M ≤ Fintype.card (Fin (L*n)) := by rw [Fintype.card_fin]; omega
  rw [← Fintype.card_fin (L*n)] at hd
  simpa only [Fintype.card_fin] using hh _ _ hm' S d hd hi (word T)

/-- The host sequence and the far words are fixed before the
vanishing gap exponent and the fractional shift are selected. -/
theorem linked_families (hδ : 0 < δ) (hδ' : δ < 1/2) :
    ∃ (L : ℕ) (κ : ℝ)
      (S : (n : ℕ) → Fin (L*n) → Finset (Fin (3*n)))
      (D : (n : ℕ) → Finset (Fin (L*n))),
      0 < L ∧ 0 < κ ∧ (∀ᶠ n in atTop, GoodHost L n κ δ (S n) (D n)) ∧
      ∀ a ρ : ℝ, 0 < a → a < 2/3 → 0 < ρ → ρ ≤ 1 →
        ∃ c f : ℝ, 0 < c ∧ 0 < f ∧ ∀ᶠ n in atTop,
          Linked (S n) (D n) δ ρ a (1-3*a/2) c f := by
  obtain ⟨L,hL,κ,hκ,N,hN⟩ := simultaneous δ hδ'
  have hg (n : ℕ) : ∃ S D, N ≤ n → GoodHost L n κ δ S D := by
    by_cases h : N ≤ n
    · obtain ⟨S,D,hg⟩ := hN n h
      exact ⟨S,D,fun _ => hg⟩
    · exact ⟨fun _ => ∅,∅,fun he => (h he).elim⟩
  choose S D hs using hg
  have he : ∀ᶠ n in atTop, GoodHost L n κ δ (S n) (D n) := eventually_atTop.mpr ⟨N,hs⟩
  refine ⟨L,κ,S,D,hL,hκ,he,?_⟩
  intro a ρ ha ha' hρ hρ'
  obtain ⟨c,f,hc,hf,hl⟩ := linked_at hL hκ hδ hδ' ha ha' hρ hρ'
  refine ⟨c,f,hc,hf,?_⟩
  filter_upwards [hl,he] with n hn h
  exact hn _ _ h

theorem near_41_44 (hδ : 0 < δ) (hδ' : δ < 1/2) (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    ∃ (L : ℕ) (κ c f : ℝ), 0 < L ∧ 0 < κ ∧ 0 < c ∧ 0 < f ∧
      ∀ᶠ n in atTop, ∃ S D, GoodHost L n κ δ S D ∧
        Linked S D δ ρ (1/22) (41/44) c f := by
  obtain ⟨L,κ,S,D,hL,hκ,hg,h⟩ := linked_families hδ hδ'
  obtain ⟨c,f,hc,hf,hh⟩ := h (1/22) ρ (by norm_num) (by norm_num) hρ hρ'
  rw [show (1-3*(1/22)/2:ℝ) = 41/44 by norm_num] at hh
  refine ⟨L,κ,c,f,hL,hκ,hc,hf,?_⟩
  filter_upwards [hg,hh] with n hn hn'
  exact ⟨S n,D n,hn,hn'⟩

end FixedHost.Rank

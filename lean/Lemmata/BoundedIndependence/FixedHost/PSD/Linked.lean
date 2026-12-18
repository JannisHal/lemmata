module

public import Lemmata.BoundedIndependence.FixedHost.PSD.Universal
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.PSD
open Finset Matrix
open scoped BigOperators MatrixOrder
open Real (exp)

open Filter Topology

theorem near_sdp {a ρ κ : ℝ} (ha : 0 ≤ a) (ha' : a < 2/3) (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (hκ : 0 < κ) :
    ∃ c : ℝ, 0 < c ∧ ∃ M : ℕ, ∀ (I V : Type) [DecidableEq I] [Fintype I]
      [Nonempty I] [DecidableEq V] [Fintype V], M ≤ Fintype.card I →
      ∀ (S : I → Finset V) (d : ℕ), κ*Fintype.card I ≤ (d:ℝ) →
        IndependentTo S (2*d) → ∀ b,
        Hard S b (ρ * radiusAt (Fintype.card I) a / Fintype.card I)
          (exp (c * (Fintype.card I:ℝ)^nearDegree a)) := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 (near_arithmetic ha' hρ hκ)
  obtain ⟨M,hM⟩ := exists_nat_gt m
  refine ⟨coeffNear κ ρ/8,by have := coeffNear_pos hκ hρ; positivity,max M 72,?_⟩
  intro I V _ _ _ _ _ hsize S d hd hu b E R _ _ _ P
  have h := hM.le.trans (show (M:ℝ) ≤ Fintype.card I by exact_mod_cast (le_trans (le_max_left M 72) hsize))
  have hc : 1 ≤ (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos (α := I)
  have hs := near_shift hc ha (by linarith) hρ hρ'
  have hd' : 1 ≤ d := by
    have hp : (0:ℝ) < d := lt_of_lt_of_le (by positivity) hd
    exact_mod_cast hp
  have hr := coset_ordinary hu (by omega) P
  have he := power_margin (m := Fintype.card I) (r := Fintype.card R)
    (by exact_mod_cast (le_trans (le_max_right M 72) hsize)) (by positivity) (by exact_mod_cast hr)
  have he' := hm _ h _ _ _ le_rfl hs.2 hd ((single_sdp b hd' hu hs.1 hs.2 P).trans he.2)
  apply (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by positivity) (by decide : 4 ≠ 0)).mp
  rw [← Real.exp_nat_mul]
  exact (Real.exp_le_exp.mpr (by push_cast; exact le_of_eq (by ring))).trans he'

variable {L n : ℕ} {a ρ δ κ : ℝ}
  {S : Fin (L*n) → Finset (Fin (3*n))} {D : Finset (Fin (L*n))}

theorem host_prices (g : GoodHost L n κ δ S D) (hκ : 0 < κ)
    (b : Cube (Fin (L*n))) (η : ℝ) (hη : 0 ≤ η) (hη' : η ≤ 1) :
    Hard S b η (sdpPrice κ ↑(L*n) η) := by
  have hm := g.large
  let _ : Nonempty (Fin (L*n)) := ⟨⟨0,by omega⟩⟩
  obtain ⟨d,hd,hi⟩ := g.independent
  have hsize : 72 ≤ Fintype.card (Fin (L*n)) := by simpa using hm
  rw [← Fintype.card_fin (L*n)] at hd
  simpa only [Fintype.card_fin] using universal_sdp hsize hκ hd hi hη hη' b

lemma hard_far (g : GoodHost L n κ δ S D) (hκ : 0 < κ) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    Hard S (word D) δ (exp (scale κ * δ^(3/2:ℝ) / 16 * ↑(L*n))) := by
  intro E R _ _ _ P
  have hm : 1 ≤ ((L*n:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ L*n by have := g.large; omega)
  refine le_trans ?_ (host_prices g hκ _ δ hδ.le hδ' E R P)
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
  obtain ⟨c,hc,M,hh⟩ := near_sdp ha.le ha' hρ hρ' hκ
  obtain ⟨B,hB⟩ := eventually_atTop.mp (small_eventually hδ ha)
  have := scale_pos hκ
  refine ⟨c,scale κ*δ^(3/2:ℝ)/16,hc,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop B] with n hn hn' S D g
  have hmn := Nat.le_mul_of_pos_left n hL
  have he : radiusAt (L*n:ℕ) a ≤ D.card := by
    exact_mod_cast ((hB (L*n) (hn'.trans hmn)).trans g.far.le)
  obtain ⟨T,hT,ht⟩ := exists_subset_card_eq he
  have hdist := g.nearest T hT
  rw [ht] at hdist
  refine ⟨g.far,g.nearest D (Subset.rfl),hard_far g hκ hδ (by linarith),T,hT,ht,hdist,?_⟩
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

end FixedHost.Rank.PSD

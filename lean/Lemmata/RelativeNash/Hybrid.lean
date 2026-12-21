module

public import Lemmata.RelativeNash.Sampling

@[expose] public section

/-!
Ordinary hybrid approximation on finite games. The exact floor change of
variables is separate from the auxiliary floor used in the uniform bound,
which also works at the additive endpoint.
-/

noncomputable section

namespace Lemmata.RelativeNash
open Finset

variable {I J : Type} [Fintype I] [Fintype J]

def HybridGood (ε δ : ℝ) (A : I → J → ℝ) (p : I → ℝ) (q : J → ℝ) : Prop :=
  ∀ i, (1 - ε) * vals A q i ≤ avg p (vals A q) + δ

def HybridANE (ε δ : ℝ) (A : I → J → ℝ) (B : J → I → ℝ)
    (x : I → ℝ) (y : J → ℝ) : Prop :=
  x ∈ distSet I ∧ y ∈ distSet J ∧ HybridGood ε δ A x y ∧ HybridGood ε δ B y x

def withFloor (f : ℝ) (A : I → J → ℝ) : I → J → ℝ :=
  fun i j => f + (1 - f) * A i j

lemma avg_affine {p : I → ℝ} (hp : p ∈ distSet I) (a b : ℝ) (u : I → ℝ) :
    avg p (fun i => a + b * u i) = a + b * avg p u := by
  simp only [avg, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp.2, one_mul]
  rw [Finset.mul_sum]
  exact congrArg (a + ·) (sum_congr rfl fun i _ => mul_left_comm _ _ _)

omit [Fintype I] in
lemma vals_withFloor {q : J → ℝ} (hq : q ∈ distSet J) (f : ℝ) (A : I → J → ℝ) :
    vals (withFloor f A) q = fun i => f + (1-f) * vals A q i := by
  ext i
  exact avg_affine hq _ _ (A i)

lemma good_withFloor {A : I → J → ℝ} {p : I → ℝ} {q : J → ℝ}
    (hp : p ∈ distSet I) (hq : q ∈ distSet J)
    {f ε δ : ℝ} (hf : f < 1) (he : ε * f = (1-f) * δ) :
    Good ε (withFloor f A) p q ↔ HybridGood ε δ A p q := by
  unfold Good HybridGood
  rw [vals_withFloor hq, avg_affine hp]
  apply forall_congr'
  intro i
  constructor
  · intro hi
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hf)
    linarith only [hi, he]
  · intro hi
    linarith only [mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hf.le), he]

/-- At fixed positive relative error, lifting each payoff to floor
δ/(ε+δ) gives precisely the hybrid inequalities in the initial game. -/
theorem floor_equivalence (A : I → J → ℝ) (B : J → I → ℝ)
    (x : I → ℝ) (y : J → ℝ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) :
    RelativeANE ε (withFloor (δ/(ε+δ)) A) (withFloor (δ/(ε+δ)) B) x y ↔
      HybridANE ε δ A B x y := by
  have hr : 0 < ε+δ := by linarith
  have hf : δ/(ε+δ) < 1 := (div_lt_one hr).mpr (by linarith)
  have he : ε * (δ/(ε+δ)) = (1-δ/(ε+δ)) * δ := by field_simp; ring
  exact ⟨fun h => ⟨h.1, h.2.1, (good_withFloor h.1 h.2.1 hf he).mp h.2.2.1,
      (good_withFloor h.2.1 h.1 hf he).mp h.2.2.2⟩,
    fun h => ⟨h.1, h.2.1, (good_withFloor h.1 h.2.1 hf he).mpr h.2.2.1,
      (good_withFloor h.2.1 h.1 hf he).mpr h.2.2.2⟩⟩

omit [Fintype I] [Fintype J] in
lemma floor_unit {A : I → J → ℝ} (hA : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1)
    {f : ℝ} (hf : f ≤ 1) (i : I) (j : J) :
    f ≤ withFloor f A i j ∧ withFloor f A i j ≤ 1 := by
  unfold withFloor
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hf) (hA i j).1)
  · linarith only [mul_le_mul_of_nonneg_left (hA i j).2 (sub_nonneg.mpr hf)]

def hybridScale (ε δ : ℝ) := max ((ε+δ)^3) ((ε+δ)*δ)

/-- The two proposed versions of the transition scale are comparable. -/
theorem interpolation {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hr : ε+δ ≤ 1) :
    (ε^3+δ*(δ+ε))/2 ≤ hybridScale ε δ ∧
    hybridScale ε δ ≤ 4*(ε^3+δ*(δ+ε)) := by
  unfold hybridScale
  have h : ε^3 ≤ (ε+δ)^3 := pow_le_pow_left₀ hε (by linarith) _
  constructor
  · linarith only [h, le_max_left ((ε+δ)^3) ((ε+δ)*δ),
      le_max_right ((ε+δ)^3) ((ε+δ)*δ)]
  · apply max_le
    · have hδ' : δ^3 ≤ δ*(δ+ε) := by
        nlinarith only [mul_le_mul_of_nonneg_left (show δ ≤ 1 by linarith) (sq_nonneg δ),
          mul_nonneg hδ hε]
      nlinarith only [hδ', mul_nonneg (add_nonneg hε hδ) (sq_nonneg (ε-δ))]
    · nlinarith only [show 0 ≤ ε^3 by positivity, show 0 ≤ (ε+δ)*δ by positivity]


/-- Spending half the total error on a multiplicative term and half the
additive allowance is sufficient in any unit-bounded game. -/
lemma hybrid_of_half {A : I → J → ℝ} (hA : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1)
    {p : I → ℝ} {q : J → ℝ} (hq : q ∈ distSet J)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (h : HybridGood ((ε+δ)/2) (δ/2) A p q) :
    HybridGood ε δ A p q := by
  intro i
  have hn : 0 ≤ vals A q i := le_avg_of_le hq fun j _ => (hA i j).1
  have hh : vals A q i ≤ 1 := avg_le_of_le hq fun j _ => (hA i j).2
  linarith only [h i, mul_nonneg hε hn, mul_le_mul_of_nonneg_left hh hδ]

/-- Comparison of the uniform sample budget with the scale of the
auxiliary relative problem. -/
lemma hybrid_budget {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hr : 0 < ε+δ)
    (k : ℕ) :
    (k : ℝ) * hybridScale ε δ / 1024 ≤
      (k : ℝ) * ((ε+δ)/4)^2 * max ((ε+δ)/4) ((δ/2)/((ε+δ)/2 + δ/2)) / 16 := by
  let ρ := ε + δ
  have h : 0 < ρ := hr
  have hf : 0 < ρ/2 + δ/2 := by positivity
  let f := (δ/2)/(ρ/2 + δ/2)
  have he : f * (ρ/2 + δ/2) = δ/2 := div_mul_cancel₀ _ hf.ne'
  have hn : 0 ≤ f := div_nonneg (by positivity) hf.le
  have hδr : δ ≤ ρ := by unfold ρ; linarith
  have hh : δ ≤ 2*ρ*f := by
    linarith only [he, mul_le_mul_of_nonneg_right hδr hn]
  have hs : hybridScale ε δ ≤ 4 * ρ^2 * max (ρ/4) f := by
    apply max_le
    · change ρ ^ 3 ≤ _
      linarith only [mul_le_mul_of_nonneg_left (le_max_left (ρ/4) f) (sq_nonneg ρ)]
    · change ρ * δ ≤ _
      linarith only [mul_le_mul_of_nonneg_left hh h.le,
        mul_le_mul_of_nonneg_left (le_max_right (ρ/4) f) (sq_nonneg ρ),
        mul_nonneg (sq_nonneg ρ) hn]
  change _ ≤ (k : ℝ) * (ρ/4)^2 * max (ρ/4) f / 16
  linarith only [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (k : ℝ))]

/-- Hybrid support of order log(n)/max(ρ³,ρδ) for the full range of
nonnegative slacks. Every witness has an empirical part and a single atom. -/
theorem hybrid_support [Nonempty I] [Nonempty J] [DecidableEq I] [DecidableEq J]
    {A : I → J → ℝ} {B : J → I → ℝ}
    (hA : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1) (hB : ∀ j i, 0 ≤ B j i ∧ B j i ≤ 1)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hr : 0 < ε+δ) (hr1 : ε+δ ≤ 1)
    {k : ℕ} (hk : 0 < k)
    (hki : Real.log (2 * Fintype.card I) ≤ (k : ℝ) * hybridScale ε δ / 1024)
    (hkj : Real.log (2 * Fintype.card J) ≤ (k : ℝ) * hybridScale ε δ / 1024) :
    ∃ x y, HybridANE ε δ A B x y ∧ Short ((ε+δ)/4) k x ∧ Short ((ε+δ)/4) k y := by
  have ht : 0 < (ε+δ)/4 := by linarith
  have hh : 0 < (ε+δ)/2 := by linarith
  have hδ2 : 0 ≤ δ/2 := by positivity
  let f := (δ/2)/((ε+δ)/2 + δ/2)
  have hf : 0 ≤ f := div_nonneg hδ2 (add_nonneg hh.le hδ2)
  have hf1 : f ≤ 1 := (div_le_one (add_pos_of_pos_of_nonneg hh hδ2)).mpr (by linarith)
  have hs := hybrid_budget hε hδ hr k
  obtain ⟨x, y, h, hx, hy⟩ := floor_support hf (floor_unit hA hf1)
    (floor_unit hB hf1) ht (by linarith) hk (hki.trans hs) (hkj.trans hs)
  rw [show 2*((ε+δ)/4) = (ε+δ)/2 by ring] at h
  have hg := (floor_equivalence A B x y hh hδ2).mp h
  exact ⟨x, y, ⟨hg.1, hg.2.1, hybrid_of_half hA hg.2.1 hε hδ hg.2.2.1,
    hybrid_of_half hB hg.1 hε hδ hg.2.2.2⟩, hx, hy⟩

end Lemmata.RelativeNash

module

public import Lemmata.RelativeNash.Compression
public import Lemmata.RelativeNash.Symmetric

@[expose] public section

/-!
Sharp support upper bounds for ordinary Nash approximation on finite
nonnegative games. The proof covers real payoffs and arbitrary real error
parameters. The large constant is chosen for elementary estimates.
-/

noncomputable section

namespace Lemmata.RelativeNash
open Finset

variable {I J : Type} [Fintype I] [Fintype J]

def Small (k : ℕ) (x : I → ℝ) : Prop :=
  ∃ S : Finset I, S.card ≤ k ∧ ∀ i, 0 < x i → i ∈ S

omit [Fintype I] in
lemma small_mix [DecidableEq I] {t : ℝ} (ht : t ≤ 1) {p : I → ℝ}
    (i : I) {s : Finset I} {k : ℕ} (hs : s.card ≤ k)
    (hp : ∀ j, 0 < p j → j ∈ s) :
    Small (k+1) (mix t p (fun j => if i = j then 1 else 0)) := by
  refine ⟨insert i s, (card_insert_le _ _).trans (Nat.add_le_add_right hs 1), ?_⟩
  intro j hj
  by_cases h : i = j
  · subst j
    exact mem_insert_self _ _
  apply mem_insert_of_mem
  apply hp
  by_contra! hneg
  have hn := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht) hneg
  simp [mix, h] at hj
  exact (not_lt_of_ge hn) hj

lemma thin_against_reply [Nonempty I] {F : I → J → ℝ}
    (hF : ∀ i j, 0 ≤ F i j ∧ F i j ≤ 1)
    {f : ℝ} (hf : f ≤ 1) (hmin : ∀ i j, f ≤ F i j)
    {t u : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hu : 0 < u)
    (hscale : u ≤ 64*t^2*max t f)
    {b q : J → ℝ} (hb : b ∈ distSet J) (hq : q ∈ distSet J)
    {i : I} (hlo : 1 ≤ avg b (F i))
    {p : I → ℝ} (hp : p ∈ replies (vals (transformed F t b) q))
    {n k : ℕ} (hI : Fintype.card I ≤ n) (hJ : Fintype.card J ≤ n)
    (hk : 0 < k) (hlog : 2^34 * Real.log (1+n*u) ≤ (k:ℝ)*u) :
    ∃ (q' : J → ℝ) (s : Finset J), q' ∈ distSet J ∧ s.card ≤ k ∧
       (∀ j, 0 < q' j → j ∈ s ∧ 0 < q j) ∧
       ∀ i, |vals (transformed F t b) q' i - vals (transformed F t b) q i| ≤
         t/2 * avg p (vals (transformed F t b) q) := by
  have h1 := free_value_lower hF ht.le ht1 hlo hq hp
  have h2 : f ≤ avg p (vals (transformed F t b) q) := by
    refine le_trans ?_ (hp.2 i)
    rw [vals_transformed _ _ _ hq]
    exact le_avg_of_le (mix_dist ht.le ht1 hq hb) (fun j _ => hmin i j)
  exact Compression.logarithmic_thin (transformed F t b)
    (transformed_unit hF ht.le ht1 hb)
    (fun _ => avg p (vals (transformed F t b) q)) (fun _ => ht.trans_le h1)
    hq hp.2 ht ht1 hu
    (hscale.trans (mul_le_of_le_one_right (by positivity) (max_le ht1 hf)))
    (fun _ => hscale.trans (mul_le_mul_of_nonneg_left (max_le h1 h2) (by positivity)))
    hI hJ hk hlog

/-- Sharp upper bound with a given lower bound f on every payoff. -/
theorem sharp_floor_support [Nonempty I] [Nonempty J]
    {A : I → J → ℝ} {B : J → I → ℝ} {f : ℝ} (hf : 0 ≤ f) (hf1 : f ≤ 1)
    (hAF : ∀ i j, f ≤ A i j ∧ A i j ≤ 1) (hBF : ∀ j i, f ≤ B j i ∧ B j i ≤ 1)
    {t u : ℝ} (ht : 0 < t) (ht2 : 2*t ≤ 1) (hu : 0 < u)
    (hscale : u ≤ 64*t^2*max t f)
    {n k : ℕ} (hI : Fintype.card I ≤ n) (hJ : Fintype.card J ≤ n)
    (hk : 0 < k) (hlog : 2^34 * Real.log (1+n*u) ≤ (k:ℝ)*u) :
    ∃ x y, RelativeANE (2*t) A B x y ∧ Small (k+1) x ∧ Small (k+1) y := by
  classical
  have hA (i j) := hf.trans (hAF i j).1
  have hB (j i) := hf.trans (hBF j i).1
  obtain ⟨F, iA, jA, cA, hcA, hscA, hF, hmaxA⟩ := normalize_nonnegative hA
  obtain ⟨G, jB, iB, cB, hcB, hscB, hG, hmaxB⟩ := normalize_nonnegative hB
  let a := fun i => if iB = i then (1 : ℝ) else 0
  let b := fun j => if jA = j then (1 : ℝ) else 0
  have ha : a ∈ distSet I := point_mem iB
  have hb : b ∈ distSet J := point_mem jA
  have ht1 : t ≤ 1 := by linarith
  obtain ⟨p, q, hp, hq⟩ := nash (transformed F t b) (transformed G t a)
  have hloA : 1 ≤ avg b (F iA) := by simp [avg, b, ite_mul, hmaxA]
  have hloB : 1 ≤ avg a (G jB) := by simp [avg, a, ite_mul, hmaxB]
  obtain ⟨q', sq, hq', hsq, hsubq, hcloseA⟩ :=
    thin_against_reply hF hf1 (normalized_floor hAF hscA hF hmaxA)
      ht ht1 hu hscale hb hq.1 hloA hp hI hJ hk hlog
  obtain ⟨p', sp, hp', hsp, hsubp, hcloseB⟩ :=
    thin_against_reply hG hf1 (normalized_floor hBF hscB hG hmaxB)
      ht ht1 hu hscale ha hp.1 hloB hq hJ hI hk hlog
  have hga := good_sample hF ht.le ht2 ha hb hq.1 hp hp' hq'
    (fun i hi => (hsubp i hi).2) hcloseA
  have hgb := good_sample hG ht.le ht2 hb ha hp.1 hq hq' hp'
    (fun j hj => (hsubq j hj).2) hcloseB
  exact ⟨_, _, ⟨mix_dist ht.le ht1 hp' ha, mix_dist ht.le ht1 hq' hb,
    good_scale hcA hscA hga, good_scale hcB hscB hgb⟩,
    small_mix ht1 iB hsp (fun i hi => (hsubp i hi).1),
    small_mix ht1 jA hsq (fun j hj => (hsubq j hj).1)⟩

/-- The cubic support upper bound for any two finite nonnegative matrices,
even if the maximum payoff is arbitrarily large or zero. -/
theorem sharp_relative_support [Nonempty I] [Nonempty J]
    {A : I → J → ℝ} {B : J → I → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ j i, 0 ≤ B j i)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {n k : ℕ} (hI : Fintype.card I ≤ n) (hJ : Fintype.card J ≤ n)
    (hk : 0 < k) (hlog : 2^34 * Real.log (1+n*ε^3) ≤ (k:ℝ)*ε^3) :
    ∃ x y, RelativeANE ε A B x y ∧ Small (k+1) x ∧ Small (k+1) y := by
  obtain ⟨F, _, _, cA, hcA, hscA, hF, _⟩ := normalize_nonnegative hA
  obtain ⟨G, _, _, cB, hcB, hscB, hG, _⟩ := normalize_nonnegative hB
  have ht : 0 < ε/2 := by positivity
  have hte : 2*(ε/2) = ε := by ring
  obtain ⟨x, y, h, hx, hy⟩ := sharp_floor_support (le_refl (0:ℝ)) zero_le_one hF hG
    ht (hte.le.trans hε1) (show 0 < ε^3 by positivity)
    (by rw [max_eq_left ht.le]; linarith only [show 0 < ε^3 by positivity])
    hI hJ hk hlog
  rw [hte] at h
  exact ⟨x, y, ⟨h.1, h.2.1, good_scale hcA hscA h.2.2.1,
    good_scale hcB hscB h.2.2.2⟩, hx, hy⟩


lemma scale_auxiliary {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hr : 0 < ε+δ) :
    0 < hybridScale ε δ ∧
    hybridScale ε δ ≤ 64*((ε+δ)/4)^2 * max ((ε+δ)/4) ((δ/2)/((ε+δ)/2 + δ/2)) := by
  have hh := hybrid_budget hε hδ hr 1
  rw [Nat.cast_one, one_mul, one_mul] at hh
  exact ⟨lt_of_lt_of_le (pow_pos hr _) (le_max_left _ _), by linarith only [hh]⟩

/-- Sharp upper bound with both error terms. This includes zero error
in either one of the parameters. -/
theorem sharp_hybrid_support [Nonempty I] [Nonempty J]
    {A : I → J → ℝ} {B : J → I → ℝ}
    (hA : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1) (hB : ∀ j i, 0 ≤ B j i ∧ B j i ≤ 1)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hr : 0 < ε+δ) (hr1 : ε+δ ≤ 1)
    {n k : ℕ} (hI : Fintype.card I ≤ n) (hJ : Fintype.card J ≤ n)
    (hk : 0 < k)
    (hlog : 2^34 * Real.log (1+n*hybridScale ε δ) ≤ (k:ℝ)*hybridScale ε δ) :
    ∃ x y, HybridANE ε δ A B x y ∧ Small (k+1) x ∧ Small (k+1) y := by
  have ht : 0 < (ε+δ)/4 := by linarith
  have hh : 0 < (ε+δ)/2 := by linarith
  have hδ2 : 0 ≤ δ/2 := by positivity
  let f := (δ/2)/((ε+δ)/2 + δ/2)
  have hf : 0 ≤ f := div_nonneg hδ2 (add_nonneg hh.le hδ2)
  have hf1 : f ≤ 1 := (div_le_one (add_pos_of_pos_of_nonneg hh hδ2)).mpr (by linarith)
  obtain ⟨hu, hs⟩ := scale_auxiliary hε hδ hr
  obtain ⟨x, y, h, hx, hy⟩ := sharp_floor_support hf hf1 (floor_unit hA hf1)
    (floor_unit hB hf1) ht (by linarith) hu hs hI hJ hk hlog
  rw [show 2*((ε+δ)/4) = (ε+δ)/2 by ring] at h
  have hg := (floor_equivalence A B x y hh hδ2).mp h
  exact ⟨x, y, ⟨hg.1, hg.2.1, hybrid_of_half hA hg.2.1 hε hδ hg.2.2.1,
    hybrid_of_half hB hg.1 hε hδ hg.2.2.2⟩, hx, hy⟩

theorem sharp_symmetric_floor [Nonempty I]
    {A : I → I → ℝ} {f : ℝ} (hf : 0 ≤ f) (hf1 : f ≤ 1)
    (hA : ∀ i j, f ≤ A i j ∧ A i j ≤ 1)
    {t u : ℝ} (ht : 0 < t) (ht2 : 2*t ≤ 1) (hu : 0 < u)
    (hscale : u ≤ 64*t^2*max t f)
    {n k : ℕ} (hI : Fintype.card I ≤ n)
    (hk : 0 < k) (hlog : 2^34 * Real.log (1+n*u) ≤ (k:ℝ)*u) :
    ∃ x, RelativeANE (2*t) A A x x ∧ Small (k+1) x := by
  classical
  obtain ⟨F, iA, jA, cA, hcA, hscA, hF, hmaxA⟩ :=
    normalize_nonnegative (A := A) (fun i j => hf.trans (hA i j).1)
  let a := fun i => if jA = i then (1 : ℝ) else 0
  have ha : a ∈ distSet I := point_mem jA
  have ht1 : t ≤ 1 := by linarith
  obtain ⟨p, hp⟩ := symmetric_nash (transformed F t a)
  have hloA : 1 ≤ avg a (F iA) := by simp [avg, a, ite_mul, hmaxA]
  obtain ⟨p', s, hp', hs, hsub, hclose⟩ :=
    thin_against_reply hF hf1 (normalized_floor hA hscA hF hmaxA)
      ht ht1 hu hscale ha hp.1 hloA hp hI hI hk hlog
  have hg := good_scale hcA hscA (good_sample hF ht.le ht2 ha ha hp.1 hp hp' hp'
    (fun i hi => (hsub i hi).2) hclose)
  have hx := mix_dist ht.le ht1 hp' ha
  exact ⟨_, ⟨hx, hx, hg, hg⟩, small_mix ht1 jA hs (fun j hj => (hsub j hj).1)⟩

/-- A common strategy with the hybrid support bound. -/
theorem sharp_symmetric_hybrid [Nonempty I] {A : I → I → ℝ}
    (hA : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hr : 0 < ε+δ) (hr1 : ε+δ ≤ 1)
    {n k : ℕ} (hI : Fintype.card I ≤ n)
    (hk : 0 < k)
    (hlog : 2^34 * Real.log (1+n*hybridScale ε δ) ≤ (k:ℝ)*hybridScale ε δ) :
    ∃ x, HybridANE ε δ A A x x ∧ Small (k+1) x := by
  have ht : 0 < (ε+δ)/4 := by linarith
  have hh : 0 < (ε+δ)/2 := by linarith
  have hδ2 : 0 ≤ δ/2 := by positivity
  let f := (δ/2)/((ε+δ)/2 + δ/2)
  have hf : 0 ≤ f := div_nonneg hδ2 (add_nonneg hh.le hδ2)
  have hf1 : f ≤ 1 := (div_le_one (add_pos_of_pos_of_nonneg hh hδ2)).mpr (by linarith)
  obtain ⟨hu, hs⟩ := scale_auxiliary hε hδ hr
  obtain ⟨x, h, hx⟩ := sharp_symmetric_floor hf hf1 (floor_unit hA hf1)
    ht (by linarith) hu hs hI hk hlog
  rw [show 2*((ε+δ)/4) = (ε+δ)/2 by ring] at h
  have hg := (floor_equivalence A A x x hh hδ2).mp h
  have hg' := hybrid_of_half hA hg.1 hε hδ hg.2.2.1
  exact ⟨x, ⟨hg.1, hg.1, hg', hg'⟩, hx⟩

end Lemmata.RelativeNash

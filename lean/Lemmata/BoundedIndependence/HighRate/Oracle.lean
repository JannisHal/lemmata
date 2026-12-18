module

public import Lemmata.BoundedIndependence.HighRate.Grid
public import Lemmata.BoundedIndependence.FixedHost.SplitMatroid.Accessible
public import Lemmata.BoundedIndependence.LPPCP.Matroid.Welch
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! The independence oracle of Appendix D (Lemma D.5 of the main paper): generalized minimum
distance decoding of arbitrary subsets. For every outer position the input set is compared with
the inner word of every symbol (`dist2`, twice the distance `e_i` of the paper), the nearest symbol
is kept with an integer reliability, and for each of the `D` integer thresholds the symbols of
higher reliability are decoded by Berlekamp--Welch with erasures. One cap is checked per
threshold. If some cap is violated, some threshold decodes exactly the violating polynomial. -/
noncomputable section
open Finset Polynomial
open FixedHost FixedHost.Rank FixedHost.Rank.SplitMatroid
open scoped Classical symmDiff
set_option linter.unusedSectionVars false
namespace HighRate
variable {F E : Type} [_root_.Field F] [Fintype F] [DecidableEq E] [Fintype E]
  {K L Q h : ℕ}

section Blocks
variable (e : Fin K × Fin L × Fin Q ↪ E) (U : F → (Fin L → Fin Q))

/-- The grid elements of `W` in outer position `i`, as position-letter pairs. -/
def blk (W : Finset E) (i : Fin K) : Finset (Fin L × Fin Q) :=
  univ.filter fun p => e (i, p.1, p.2) ∈ W

/-- The inner word of a symbol, as position-letter pairs. -/
def iword (b : F) : Finset (Fin L × Fin Q) := univ.image fun j => (j, U b j)

/-- Twice the distance of the block from a symbol: the size of the symmetric difference. -/
def dist2 (W : Finset E) (i : Fin K) (b : F) : ℕ := (blk e W i ∆ iword U b).card

lemma card_iword (b : F) : (iword U b).card = L := by
  rw [iword, card_image_of_injective _ (fun j j' h => congrArg Prod.fst h), card_univ,
    Fintype.card_fin]

lemma mem_iword (b : F) (j : Fin L) (q : Fin Q) : (j, q) ∈ iword U b ↔ U b j = q := by
  simp only [iword, mem_image, mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨j1, h1, h2⟩; subst h1; exact h2
  · intro hq; exact ⟨j, rfl, hq⟩

lemma iword_inter (b c : F) : (iword U b ∩ iword U c).card = agree (U b) (U c) := by
  have he : iword U b ∩ iword U c = (univ.filter fun j => U b j = U c j).image
      fun j => (j, U b j) := by
    ext ⟨j, q⟩
    rw [mem_inter, mem_iword, mem_iword]
    simp only [mem_image, mem_filter, mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨j, h1.trans h2.symm, rfl, h1⟩
    · rintro ⟨j1, h1, rfl, rfl⟩; exact ⟨rfl, h1.symm⟩
  rw [he, card_image_of_injective _ (fun j j' h => congrArg Prod.fst h)]
  rfl

/-- Symmetric differences: `|A ∆ B| + 2 |A ∩ B| = |A| + |B|`. -/
lemma card_symm {α : Type} [DecidableEq α] (A B : Finset α) :
    (A ∆ B).card + 2 * (A ∩ B).card = A.card + B.card := by
  rw [symmDiff_def, sup_eq_union, card_union_of_disjoint (disjoint_sdiff_sdiff)]
  have h1 := card_sdiff_add_card_inter A B
  have h2 := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at h2
  omega

/-- Two different symbols are far apart, so no block is close to both. -/
lemma dist2_pair (hU : ∀ b c, b ≠ c → agree (U b) (U c) < h) (W : Finset E) (i : Fin K)
    {b c : F} (hbc : b ≠ c) : 2 * (L - h) ≤ dist2 e U W i b + dist2 e U W i c := by
  have ht : iword U b ∆ iword U c ⊆ (iword U b ∆ blk e W i) ∪ (blk e W i ∆ iword U c) :=
    symmDiff_triangle _ _ _
  have hc := (card_le_card ht).trans (card_union_le _ _)
  have hs := card_symm (iword U b) (iword U c)
  rw [card_iword, card_iword, iword_inter] at hs
  have ha := hU b c hbc
  unfold dist2
  rw [symmDiff_comm (iword U b) (blk e W i)] at hc
  omega

/-- The blocks together contain at most the elements of `W`. -/
lemma sum_blk_le (W : Finset E) : ∑ i, (blk e W i).card ≤ W.card := by
  have hcard : ∑ i, (blk e W i).card =
      (univ.filter fun q : Fin K × Fin L × Fin Q => e q ∈ W).card := by
    rw [card_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [blk, card_filter, Fintype.sum_prod_type]
  rw [hcard]
  have := card_le_card_of_injOn (s := univ.filter fun q : Fin K × Fin L × Fin Q => e q ∈ W)
    (t := W) e (fun q hq => (mem_filter.mp hq).2) (fun a _ b _ hab => e.injective hab)
  exact this

/-- The blocks meet the inner words of a field word exactly in the center of the word. -/
lemma sum_blk_inter (σ : Cube (Fin h) ≃ F) (W : Finset E) (f : Vec F K) :
    ∑ i, (blk e W i ∩ iword U (f i)).card = (W ∩ crow e U σ (asWord σ f)).card := by
  have he : W ∩ crow e U σ (asWord σ f) =
      (univ.filter fun p : Fin K × Fin L => cell e U σ (asWord σ f) p ∈ W).image
        (cell e U σ (asWord σ f)) := by
    ext x
    simp only [mem_inter, crow, mem_image, mem_univ, true_and, mem_filter]
    constructor
    · rintro ⟨hx, p, rfl⟩; exact ⟨p, hx, rfl⟩
    · rintro ⟨p, hp, rfl⟩; exact ⟨hp, p, rfl⟩
  rw [he, card_image_of_injective _ (cell_inj e U σ _), card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  have hi : blk e W i ∩ iword U (f i) =
      (univ.filter fun j : Fin L => e (i, j, U (f i) j) ∈ W).image fun j => (j, U (f i) j) := by
    ext ⟨j, q⟩
    simp only [blk, iword, mem_inter, mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨hw, j1, rfl, rfl⟩; exact ⟨j1, hw, rfl, rfl⟩
    · rintro ⟨j1, hw, rfl, rfl⟩; exact ⟨hw, j1, rfl, rfl⟩
  rw [hi, card_image_of_injective _ (fun j j' h => congrArg Prod.fst h), card_filter]
  refine sum_congr rfl fun j _ => ?_
  simp [cell, symbol_asWord]

end Blocks

section Decode
variable (v : Fin K ≃ F) (k d D : ℕ) (e : Fin K × Fin L × Fin Q ↪ E)
  (U : F → (Fin L → Fin Q)) (σ : Cube (Fin h) ≃ F)

/-- A nearest symbol of a block, with an arbitrary fixed choice among the nearest. -/
def best (W : Finset E) (i : Fin K) : F :=
  Classical.choose (exists_min_image univ (dist2 e U W i) univ_nonempty)

lemma best_le (W : Finset E) (i : Fin K) (b : F) :
    dist2 e U W i (best e U W i) ≤ dist2 e U W i b :=
  (Classical.choose_spec (exists_min_image univ (dist2 e U W i) univ_nonempty)).2 b (mem_univ _)

/-- The integer reliability `D w_i` of the nearest symbol. -/
def rel (W : Finset E) (i : Fin K) : ℕ := D - dist2 e U W i (best e U W i)

/-- The positions kept at threshold `t`. -/
def kept (W : Finset E) (t : ℕ) : Finset (Fin K) := univ.filter fun i => t < rel D e U W i

/-- Errors-and-erasures decoding of the kept symbols. -/
def decode (W : Finset E) (t : ℕ) : LPPCP.Bases.RS.Msg F k :=
  LPPCP.Bases.RS.recover v.toEmbedding (fun r : kept D e U W t => (r : Fin K))
    (fun r => best e U W r) k (((kept D e U W t).card - k) / 2)

/-- The codeword of a message. -/
def cw (P : LPPCP.Bases.RS.Msg F k) : rs v k := ⟨evalAt v k P, LinearMap.mem_range_self _ P⟩

/-- **The independence test**: the size bound and one cap for each of the `D` thresholds. -/
def check (W : Finset E) : Bool :=
  decide (W.card ≤ K * L) && (List.range D).all fun t =>
    decide ((W ∩ center v (e := e) (U := U) (σ := σ) (cw v k (decode v k D e U W t))).card ≤
      K * L - d)

variable {v k d D e U σ}

/-- Charge of one position: at most twice its distance from the true symbol. -/
lemma charge_le (hU : ∀ b c, b ≠ c → agree (U b) (U c) < h) (hD : D = L - h)
    (W : Finset E) (i : Fin K) (a : F) :
    (D - rel D e U W i) + 2 * (if best e U W i ≠ a then rel D e U W i else 0) ≤
      dist2 e U W i a := by
  have hb := best_le e U W i a
  unfold rel
  split_ifs with hne
  · have hp := dist2_pair e U hU W i hne
    subst hD
    omega
  · push Not at hne
    rw [hne] at hb ⊢
    omega

/-- The violation inequality: a violated cap makes the distances small on average. -/
lemma violation (W : Finset E) (hW : W.card ≤ K * L) (f : Vec F K)
    (hv : K * L - d < (W ∩ crow e U σ (asWord σ f)).card) :
    ∑ i, dist2 e U W i (f i) + 2 ≤ 2 * d := by
  have hs : ∀ i, dist2 e U W i (f i) + 2 * (blk e W i ∩ iword U (f i)).card =
      (blk e W i).card + L := by
    intro i
    have := card_symm (blk e W i) (iword U (f i))
    rw [card_iword] at this
    exact this
  have hsum : ∑ i, dist2 e U W i (f i) + 2 * ∑ i, (blk e W i ∩ iword U (f i)).card =
      ∑ i, (blk e W i).card + K * L := by
    rw [mul_sum, ← sum_add_distrib, sum_congr rfl fun i _ => hs i, sum_add_distrib, sum_const,
      card_univ, Fintype.card_fin, smul_eq_mul]
  rw [sum_blk_inter e U σ W f] at hsum
  have hb := sum_blk_le e W
  have hle : (W ∩ crow e U σ (asWord σ f)).card ≤ K * L :=
    (card_le_card inter_subset_left).trans hW
  omega

/-- Counting thresholds: a position of reliability `r ≤ D` is erased at `D - r` thresholds
and kept at `r`. -/
lemma threshold_count (r : ℕ) (hr : r ≤ D) (c : ℕ) :
    ∑ t ∈ range D, ((if r ≤ t then 1 else 0) + c * (if t < r then 1 else 0)) =
      (D - r) + c * r := by
  rw [sum_add_distrib, ← mul_sum, sum_boole, sum_boole]
  have h1 : (range D).filter (fun t => r ≤ t) = Ico r D := by
    ext t; simp [mem_Ico, and_comm]
  have h2 : (range D).filter (fun t => t < r) = range r := by
    ext t; simp only [mem_filter, mem_range]; omega
  rw [h1, h2, Nat.card_Ico, card_range]
  simp

/-- **Generalized minimum distance decoding.** If the cap of the codeword of `P` is violated,
some threshold decodes `P`. -/
theorem gmd (hA : Admissible K h k d U) (hD : D = L - h) (W : Finset E) (hW : W.card ≤ K * L)
    (P : LPPCP.Bases.RS.Msg F k)
    (hv : K * L - d < (W ∩ center v (e := e) (U := U) (σ := σ) (cw v k P)).card) :
    ∃ t < D, decode v k D e U W t = P := by
  set a : Vec F K := (cw v k P).val with ha_def
  have hviol := violation W hW a (by simpa [center, ha_def] using hv)
  -- charge at each threshold
  let errs : ℕ → Finset (Fin K) := fun t =>
    (kept D e U W t).filter fun i => best e U W i ≠ a i
  let charge : ℕ → ℕ := fun t => ∑ i, ((if rel D e U W i ≤ t then 1 else 0) +
    2 * (if t < rel D e U W i ∧ best e U W i ≠ a i then 1 else 0))
  have hrelD : ∀ i, rel D e U W i ≤ D := fun i => Nat.sub_le _ _
  have hsum : ∑ t ∈ range D, charge t ≤ ∑ i, dist2 e U W i (a i) := by
    have hi : ∀ i, ∑ t ∈ range D, ((if rel D e U W i ≤ t then 1 else 0) +
        2 * (if t < rel D e U W i ∧ best e U W i ≠ a i then 1 else 0)) =
        (D - rel D e U W i) + 2 * (if best e U W i ≠ a i then rel D e U W i else 0) := by
      intro i
      by_cases hb : best e U W i ≠ a i
      · have := threshold_count (D := D) (rel D e U W i) (hrelD i) 2
        simpa [hb] using this
      · have hb' : best e U W i = a i := not_not.mp hb
        have := threshold_count (D := D) (rel D e U W i) (hrelD i) 0
        simpa [hb'] using this
    calc ∑ t ∈ range D, charge t
        = ∑ i, ∑ t ∈ range D, ((if rel D e U W i ≤ t then 1 else 0) +
          2 * (if t < rel D e U W i ∧ best e U W i ≠ a i then 1 else 0)) := by
          simp only [charge]; rw [sum_comm]
      _ = ∑ i, ((D - rel D e U W i) +
          2 * (if best e U W i ≠ a i then rel D e U W i else 0)) := sum_congr rfl fun i _ => hi i
      _ ≤ ∑ i, dist2 e U W i (a i) := sum_le_sum fun i _ => charge_le hA.inner hD W i (a i)
  have hcharge : ∀ t, charge t = (univ.filter fun i => rel D e U W i ≤ t).card +
      2 * (errs t).card := by
    intro t
    simp only [charge, errs, kept, sum_add_distrib, ← mul_sum, card_filter, filter_filter]
  -- some threshold has small charge
  have hroom : 2 * d ≤ (K - k) * D := by rw [hD]; exact hA.room
  obtain ⟨t, ht, hct⟩ : ∃ t ∈ range D, charge t < K - k := by
    by_contra hall
    have hall' : ∀ t ∈ range D, K - k ≤ charge t := fun t ht => by
      by_contra hc; exact hall ⟨t, ht, by omega⟩
    have := sum_le_sum hall'
    rw [sum_const, card_range, smul_eq_mul] at this
    have : D * (K - k) ≤ ∑ i, dist2 e U W i (a i) := this.trans hsum
    have : D * (K - k) = (K - k) * D := Nat.mul_comm _ _
    omega
  refine ⟨t, mem_range.mp ht, ?_⟩
  -- decode at threshold t
  set n := (kept D e U W t).card with hn
  have hsplit : (univ.filter fun i => rel D e U W i ≤ t).card + n = K := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin K)))
      (fun i => rel D e U W i ≤ t)
    rw [card_univ, Fintype.card_fin] at this
    rw [hn, kept]
    convert this using 3
    ext i; simp
  set τ := (n - k) / 2 with hτ
  have hkK := hA.kK
  have hs1 : (errs t).card ≤ τ := by
    have : 2 * (errs t).card + k < n := by
      rw [hcharge] at hct; omega
    omega
  let good := (kept D e U W t).filter fun i => best e U W i = a i
  have hgood : k + τ ≤ good.card := by
    have hc := card_filter_add_card_filter_not (s := kept D e U W t)
      (fun i => best e U W i = a i)
    have he : ((kept D e U W t).filter fun i => ¬ best e U W i = a i) = errs t := rfl
    rw [he] at hc
    have : 2 * (errs t).card + k < n := by
      rw [hcharge] at hct; omega
    change k + τ ≤ ((kept D e U W t).filter fun i => best e U W i = a i).card
    omega
  refine LPPCP.Bases.RS.recover_correct v.toEmbedding (fun r : kept D e U W t => (r : Fin K))
    (fun r => best e U W r) P (errs t) good hs1 hgood ?_ ?_
  · intro r hr
    exact mem_filter.mpr ⟨r.property, hr⟩
  · intro i hi
    obtain ⟨hk, hb⟩ := mem_filter.mp hi
    exact ⟨⟨i, hk⟩, rfl, hb⟩

/-- **The independence test decides independence.** -/
theorem check_iff (hA : Admissible K h k d U) (hD : D = L - h) (W : Finset E) :
    check v k d D e U σ W = true ↔ (rules v (e := e) (σ := σ) hA).Indep W := by
  constructor
  · intro hc
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
      at hc
    obtain ⟨hW, hcap⟩ := hc
    refine ⟨hW, fun x => ?_⟩
    by_contra hx
    push Not at hx
    obtain ⟨P, hP⟩ := x.property
    have hxP : cw v k P = x := Subtype.ext hP
    obtain ⟨t, ht, hdec⟩ := gmd (σ := σ) hA hD W hW P (by rw [hxP]; exact hx)
    have := hcap t ht
    rw [hdec, hxP] at this
    exact absurd this (by simp [rules] at hx ⊢; omega)
  · rintro ⟨hW, hfit⟩
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    exact ⟨hW, fun t _ => hfit _⟩

theorem check_indep (hA : Admissible K h k d U) (hD : D = L - h) (W : Finset E) :
    check v k d D e U σ W = true ↔ (matroid v (e := e) (σ := σ) hA).Indep W := by
  rw [check_iff hA hD, matroid, Rules.isIndep]

end Decode

end HighRate

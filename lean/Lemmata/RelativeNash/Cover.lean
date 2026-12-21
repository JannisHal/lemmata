module

public import Lemmata.RelativeNash.Core
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-!
# Lemma 6.1: a counting obstruction to fewer monitor sets

If a family of sets of at most `L/4` labels catches every pair of label distributions up to
`D/L`, then it has at least `2^{r/2}` members, `r = ⌊L/(4D)⌋`. Stated as `2^r ≤ |𝓕|²`.
-/

noncomputable section
namespace Lemmata.RelativeNash.Cover
open Finset

/-- `C(s,j) L^j ≤ C(L,j) s^j` for `s ≤ L`. -/
lemma choose_ratio {s L : ℕ} (hsL : s ≤ L) (j : ℕ) : s.choose j * L ^ j ≤ L.choose j * s ^ j := by
  have hd : ∀ j, s.descFactorial j * L ^ j ≤ L.descFactorial j * s ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
      have key : (s - j) * L ≤ (L - j) * s := by
        rcases le_or_gt j s with h | h
        · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h
          obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hsL
          simp only [Nat.add_sub_cancel_left]
          rw [show j + a + b - j = a + b by omega]
          nlinarith
        · rw [Nat.sub_eq_zero_of_le h.le, zero_mul]; exact Nat.zero_le _
      calc (s - j) * s.descFactorial j * (L ^ j * L)
          = (s.descFactorial j * L ^ j) * ((s - j) * L) := by ring
        _ ≤ (L.descFactorial j * s ^ j) * ((L - j) * s) := Nat.mul_le_mul ih key
        _ = (L - j) * L.descFactorial j * (s ^ j * s) := by ring
  have h1 := hd j
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at h1
  have hf : 0 < j.factorial := Nat.factorial_pos j
  have : j.factorial * (s.choose j * L ^ j) ≤ j.factorial * (L.choose j * s ^ j) := by
    calc j.factorial * (s.choose j * L ^ j) = j.factorial * s.choose j * L ^ j := by ring
      _ ≤ j.factorial * L.choose j * s ^ j := h1
      _ = j.factorial * (L.choose j * s ^ j) := by ring
  exact Nat.le_of_mul_le_mul_left this hf

variable {L : ℕ}

/-- The `r`-sets containing a given set `T`. -/
lemma card_supersets (T : Finset (Fin L)) {r : ℕ} (hT : T.card ≤ r) :
    ((powersetCard r (univ : Finset (Fin L))).filter (fun U => T ⊆ U)).card =
      (L - T.card).choose (r - T.card) := by
  · rw [show (L - T.card) = (univ \ T).card by
      rw [card_sdiff_of_subset (subset_univ T), card_univ, Fintype.card_fin]]
    rw [← card_powersetCard]
    refine card_bij (fun U _ => U \ T) ?_ ?_ ?_
    · intro U hU
      obtain ⟨hU1, hU2⟩ := mem_filter.mp hU
      rw [mem_powersetCard] at hU1 ⊢
      refine ⟨sdiff_subset_sdiff (subset_univ _) le_rfl, ?_⟩
      rw [card_sdiff_of_subset hU2, hU1.2]
    · intro U hU V hV h
      have h1 := (mem_filter.mp hU).2
      have h2 := (mem_filter.mp hV).2
      rw [← sdiff_union_of_subset h1, ← sdiff_union_of_subset h2, h]
    · intro V hV
      rw [mem_powersetCard] at hV
      refine ⟨V ∪ T, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, subset_union_right⟩, ?_⟩
      · have hd : Disjoint V T := disjoint_of_subset_left hV.1 sdiff_disjoint
        rw [card_union_of_disjoint hd, hV.2]; omega
      · have hd : Disjoint V T := disjoint_of_subset_left hV.1 sdiff_disjoint
        exact union_sdiff_cancel_right hd

/-- The `r`-sets meeting `S` in at least `j` elements, for `4|S| ≤ L`, number at most
`C(L,r) 2^r / 4^j`. -/
lemma card_meeting (S : Finset (Fin L)) (hS : 4 * S.card ≤ L) {r j : ℕ} (hjr : j ≤ r)
    (hrL : r ≤ L) :
    ((powersetCard r (univ : Finset (Fin L))).filter (fun U => j ≤ (U ∩ S).card)).card * 4 ^ j ≤
      L.choose r * 2 ^ r := by
  set C := (powersetCard r (univ : Finset (Fin L))).filter (fun U => j ≤ (U ∩ S).card)
  have hsub : C ⊆ (powersetCard j S).biUnion
      (fun T => (powersetCard r (univ : Finset (Fin L))).filter (fun U => T ⊆ U)) := by
    intro U hU
    obtain ⟨hU1, hU2⟩ := mem_filter.mp hU
    obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq hU2
    refine mem_biUnion.mpr ⟨T, mem_powersetCard.mpr ⟨hT.trans inter_subset_right, hTc⟩, ?_⟩
    exact mem_filter.mpr ⟨hU1, hT.trans inter_subset_left⟩
  have hC : C.card ≤ S.card.choose j * (L - j).choose (r - j) := by
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    rw [← card_powersetCard j S, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun T hT => ?_
    have hTc := (mem_powersetCard.mp hT).2
    rw [card_supersets T (hTc ▸ hjr), hTc]
  have hjL : j ≤ L := hjr.trans hrL
  have hid : L.choose j * (L - j).choose (r - j) = L.choose r * r.choose j :=
    (Nat.choose_mul (n := L) hjr).symm
  have hratio := choose_ratio (show S.card ≤ L by omega) j
  have hL0 : 0 < L ^ j ∨ j = 0 := by
    rcases Nat.eq_zero_or_pos L with h | h
    · subst h; right; omega
    · left; positivity
  -- C ⋅ L^j ⋅ 4^j ≤ C(L,r) C(r,j) (4|S|)^j ≤ C(L,r) C(r,j) L^j
  have h1 : C.card * L ^ j * 4 ^ j ≤ L.choose r * r.choose j * L ^ j := by
    calc C.card * L ^ j * 4 ^ j ≤ S.card.choose j * (L - j).choose (r - j) * L ^ j * 4 ^ j := by
          gcongr
      _ = (S.card.choose j * L ^ j) * (L - j).choose (r - j) * 4 ^ j := by ring
      _ ≤ (L.choose j * S.card ^ j) * (L - j).choose (r - j) * 4 ^ j := by gcongr
      _ = (L.choose j * (L - j).choose (r - j)) * (4 * S.card) ^ j := by ring
      _ = L.choose r * r.choose j * (4 * S.card) ^ j := by rw [hid]
      _ ≤ L.choose r * r.choose j * L ^ j := by gcongr
  have h2 : C.card * 4 ^ j ≤ L.choose r * r.choose j := by
    rcases hL0 with h | h
    · have : C.card * 4 ^ j * L ^ j ≤ L.choose r * r.choose j * L ^ j := by
        calc C.card * 4 ^ j * L ^ j = C.card * L ^ j * 4 ^ j := by ring
          _ ≤ _ := h1
      exact Nat.le_of_mul_le_mul_right this h
    · subst h
      simp only [pow_zero, mul_one, Nat.choose_zero_right]
      calc C.card ≤ (powersetCard r (univ : Finset (Fin L))).card := card_le_card (filter_subset _ _)
        _ = L.choose r := by rw [card_powersetCard, card_univ, Fintype.card_fin]
  calc C.card * 4 ^ j ≤ L.choose r * r.choose j := h2
    _ ≤ L.choose r * 2 ^ r := Nat.mul_le_mul_left _ (Nat.choose_le_two_pow r j)

/-- **Lemma 6.1.** Let `D ≥ 1` and `L ≥ 4D`, and let `𝓕` be a family of sets of at most `L/4`
labels such that for all distributions `p, d` some member `S` has
`∑_{i ∉ S} p_i d_i ≤ D/L`. Then `2^r ≤ |𝓕|²` with `r = ⌊L/(4D)⌋`, i.e. `|𝓕| ≥ 2^{r/2}`. -/
theorem cover_lower {D : ℝ} (hD : 1 ≤ D) (hL : 4 * D ≤ L) (Fam : Finset (Finset (Fin L)))
    (hsize : ∀ S ∈ Fam, 4 * S.card ≤ L)
    (hcov : ∀ p d : Fin L → ℝ, p ∈ distSet (Fin L) → d ∈ distSet (Fin L) →
      ∃ S ∈ Fam, ∑ i ∈ univ.filter (fun i => i ∉ S), p i * d i ≤ D / L) :
    2 ^ ⌊(L : ℝ) / (4 * D)⌋₊ ≤ Fam.card ^ 2 := by
  set r := ⌊(L : ℝ) / (4 * D)⌋₊ with hr
  have hL0 : (0 : ℝ) < L := by linarith
  have hr1 : 1 ≤ r := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ (by linarith)]; linarith)
  have hrR : (r : ℝ) ≤ L / (4 * D) := Nat.floor_le (by positivity)
  have hrL : r ≤ L := by
    have : (r : ℝ) ≤ L := hrR.trans (div_le_self hL0.le (by linarith))
    exact_mod_cast this
  set j := (3 * r + 3) / 4 with hj
  have hjr : j ≤ r := by omega
  -- every r-set is covered by some member
  have hcovU : ∀ U ∈ powersetCard r (univ : Finset (Fin L)), ∃ S ∈ Fam, j ≤ (U ∩ S).card := by
    intro U hU
    have hUc := (mem_powersetCard.mp hU).2
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr1
    let p : Fin L → ℝ := fun i => if i ∈ U then 1 / r else 0
    have hp : p ∈ distSet (Fin L) := by
      refine ⟨fun i => by simp only [p]; split_ifs <;> positivity, ?_⟩
      simp only [p, sum_ite_mem, univ_inter, sum_const, hUc, nsmul_eq_mul]
      field_simp
    obtain ⟨S, hS, hsum⟩ := hcov p p hp hp
    have hval : ∑ i ∈ univ.filter (fun i => i ∉ S), p i * p i = ((U \ S).card : ℝ) / r ^ 2 := by
      have : ∀ i, p i * p i = if i ∈ U then 1 / (r : ℝ) ^ 2 else 0 := fun i => by
        simp only [p]; split_ifs <;> field_simp; ring
      simp only [this, sum_ite_mem, sum_const, nsmul_eq_mul]
      rw [show univ.filter (fun i => i ∉ S) ∩ U = U \ S by ext i; simp [and_comm]]
      ring
    rw [hval, div_le_div_iff₀ (by positivity) hL0] at hsum
    -- |U \ S| ≤ D r²/L ≤ r/4
    have h4 : 4 * ((U \ S).card : ℝ) ≤ r := by
      have hDr : 4 * D * r ≤ L := by rw [le_div_iff₀ (by linarith)] at hrR; linarith
      nlinarith
    have h4n : 4 * (U \ S).card ≤ r := by exact_mod_cast h4
    have hsplit : (U ∩ S).card + (U \ S).card = U.card := card_inter_add_card_sdiff U S
    exact ⟨S, hS, by omega⟩
  -- double counting
  have hsumC : L.choose r ≤ ∑ S ∈ Fam,
      ((powersetCard r (univ : Finset (Fin L))).filter (fun U => j ≤ (U ∩ S).card)).card := by
    rw [show L.choose r = (powersetCard r (univ : Finset (Fin L))).card by
      rw [card_powersetCard, card_univ, Fintype.card_fin]]
    refine (card_le_card ?_).trans card_biUnion_le
    intro U hU
    obtain ⟨S, hS, hj'⟩ := hcovU U hU
    exact mem_biUnion.mpr ⟨S, hS, mem_filter.mpr ⟨hU, hj'⟩⟩
  have hmain : L.choose r * 4 ^ j ≤ Fam.card * (L.choose r * 2 ^ r) := by
    calc L.choose r * 4 ^ j ≤ (∑ S ∈ Fam,
          ((powersetCard r (univ : Finset (Fin L))).filter (fun U => j ≤ (U ∩ S).card)).card) * 4 ^ j :=
          Nat.mul_le_mul_right _ hsumC
      _ = ∑ S ∈ Fam, ((powersetCard r (univ : Finset (Fin L))).filter
            (fun U => j ≤ (U ∩ S).card)).card * 4 ^ j := by rw [sum_mul]
      _ ≤ ∑ _S ∈ Fam, L.choose r * 2 ^ r :=
          sum_le_sum fun S hS => card_meeting S (hsize S hS) hjr hrL
      _ = Fam.card * (L.choose r * 2 ^ r) := by rw [sum_const, smul_eq_mul]
  have hpos : 0 < L.choose r := Nat.choose_pos hrL
  have h4 : 4 ^ j ≤ Fam.card * 2 ^ r := by
    have : L.choose r * 4 ^ j ≤ L.choose r * (Fam.card * 2 ^ r) := by
      calc L.choose r * 4 ^ j ≤ Fam.card * (L.choose r * 2 ^ r) := hmain
        _ = L.choose r * (Fam.card * 2 ^ r) := by ring
    exact Nat.le_of_mul_le_mul_left this hpos
  -- 2^(3r) ≤ 16^j ≤ |𝓕|² 4^r
  have h16 : 2 ^ (3 * r) ≤ 2 ^ (4 * j) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsq : 2 ^ (4 * j) ≤ Fam.card ^ 2 * 2 ^ (2 * r) := by
    have := Nat.mul_le_mul h4 h4
    calc 2 ^ (4 * j) = 4 ^ j * 4 ^ j := by
          rw [show 4 * j = 2 * j + 2 * j by ring, pow_add, pow_mul]; norm_num
      _ ≤ (Fam.card * 2 ^ r) * (Fam.card * 2 ^ r) := this
      _ = Fam.card ^ 2 * 2 ^ (2 * r) := by ring
  have : 2 ^ r * 2 ^ (2 * r) ≤ Fam.card ^ 2 * 2 ^ (2 * r) := by
    calc 2 ^ r * 2 ^ (2 * r) = 2 ^ (3 * r) := by rw [← pow_add]; ring_nf
      _ ≤ _ := h16.trans hsq
  exact Nat.le_of_mul_le_mul_right this (by positivity)

end Lemmata.RelativeNash.Cover

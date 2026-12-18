module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! Inner codes for Appendix D of the main paper: `2^h` words of length `a h` over an alphabet
of `16 a` letters, any two of which agree in fewer than `h` positions. Existence by counting:
the words agreeing with a fixed word in at least `h` positions number at most
`C(L,h) Q^(L-h)`, and `2^h C(ah,h) ≤ (6a)^h ≤ Q^h`. The paper constructs such a code
deterministically by the method of conditional expectations; here only existence is used. -/
noncomputable section
open Finset
open scoped Classical
set_option linter.unusedSectionVars false
namespace HighRate

/-- Number of positions where two words agree. -/
def agree {L Q : ℕ} (u z : Fin L → Fin Q) : ℕ := (univ.filter fun j => u j = z j).card

lemma agree_comm {L Q : ℕ} (u z : Fin L → Fin Q) : agree u z = agree z u := by
  unfold agree; congr 1; ext j; simp [eq_comm]

/-- Words with prescribed values on a set of positions. -/
lemma card_fixed {L Q : ℕ} (S : Finset (Fin L)) (z : Fin L → Fin Q) :
    (univ.filter fun u : Fin L → Fin Q => ∀ j ∈ S, u j = z j).card = Q ^ (L - S.card) := by
  let e : {u : Fin L → Fin Q // ∀ j ∈ S, u j = z j} ≃ ({j : Fin L // j ∉ S} → Fin Q) :=
    { toFun := fun u j => u.1 j.1
      invFun := fun g => ⟨fun j => if h : j ∈ S then z j else g ⟨j, h⟩,
        fun j hj => by simp [hj]⟩
      left_inv := fun u => by
        ext j
        by_cases h : j ∈ S
        · simp [h, u.2 j h]
        · simp [h]
      right_inv := fun g => by
        funext j
        simp [j.2] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]

/-- Words agreeing with `z` in at least `h` positions. -/
lemma card_close {L Q : ℕ} (h : ℕ) (z : Fin L → Fin Q) :
    (univ.filter fun u : Fin L → Fin Q => h ≤ agree u z).card ≤
      L.choose h * Q ^ (L - h) := by
  have hsub : (univ.filter fun u : Fin L → Fin Q => h ≤ agree u z) ⊆
      (univ.powersetCard h).biUnion fun S =>
        univ.filter fun u : Fin L → Fin Q => ∀ j ∈ S, u j = z j := by
    intro u hu
    rw [mem_filter] at hu
    obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq hu.2
    rw [mem_biUnion]
    refine ⟨S, mem_powersetCard.mpr ⟨subset_univ _, hcard⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    intro j hj
    exact (mem_filter.mp (hS hj)).2
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  have : ∀ S ∈ (univ : Finset (Fin L)).powersetCard h,
      (univ.filter fun u : Fin L → Fin Q => ∀ j ∈ S, u j = z j).card = Q ^ (L - h) := by
    intro S hS
    rw [card_fixed, (mem_powersetCard.mp hS).2]
  rw [sum_congr rfl this, sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]

/-- The counting inequality `2^h C(ah,h) ≤ (16 a)^h`. -/
lemma choose_bound (a h : ℕ) : 2^h * (a*h).choose h ≤ (16*a)^h := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · simp
  have hc : ((a*h).choose h : ℝ) ≤ ((a*h : ℕ) : ℝ)^h / (h.factorial : ℝ) :=
    Nat.choose_le_pow_div h (a*h)
  have hf : (h:ℝ)^h / (h.factorial : ℝ) ≤ 3^h := by
    have h1 := Real.pow_div_factorial_le_exp (x := (h:ℝ)) (by positivity) h
    have h2 : Real.exp h = Real.exp 1 ^ h := by rw [← Real.exp_nat_mul, mul_one]
    have h3 : Real.exp 1 ^ h ≤ 3^h :=
      pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le h
    linarith
  have hpos : (0:ℝ) < h.factorial := by exact_mod_cast Nat.factorial_pos h
  have key : (2^h * (a*h).choose h : ℝ) ≤ (6*a : ℝ)^h := by
    calc (2^h * (a*h).choose h : ℝ) ≤ 2^h * (((a*h : ℕ) : ℝ)^h / (h.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hc (by positivity)
      _ = (2*a : ℝ)^h * ((h:ℝ)^h / (h.factorial : ℝ)) := by
          push_cast; rw [mul_pow, mul_pow]; ring
      _ ≤ (2*a : ℝ)^h * 3^h := mul_le_mul_of_nonneg_left hf (by positivity)
      _ = (6*a : ℝ)^h := by rw [← mul_pow]; ring_nf
  have h6 : (6*a : ℝ)^h ≤ (16*a : ℝ)^h :=
    pow_le_pow_left₀ (by positivity) (by nlinarith [(Nat.cast_nonneg a : (0:ℝ) ≤ a)]) h
  exact_mod_cast key.trans h6

/-- **Inner codes.** For `n ≤ 2^h` there are `n` words of length `a h` over `16 a` letters,
any two of which agree in fewer than `h` positions. -/
theorem exists_words (a h : ℕ) (ha : 1 ≤ a) :
    ∀ n ≤ 2^h, ∃ U : Fin n → (Fin (a*h) → Fin (16*a)),
      ∀ b c, b ≠ c → agree (U b) (U c) < h := by
  intro n
  induction n with
  | zero => exact fun _ => ⟨fun i => i.elim0, fun b => b.elim0⟩
  | succ n ih =>
    intro hn
    obtain ⟨U, hU⟩ := ih (by omega)
    let L := a*h
    let Q := 16*a
    -- the words close to some previous word
    let bad := univ.biUnion fun i : Fin n =>
      univ.filter fun u : Fin L → Fin Q => h ≤ agree u (U i)
    have hbad : bad.card < Fintype.card (Fin L → Fin Q) := by
      have h1 : bad.card ≤ n * (L.choose h * Q^(L - h)) := by
        refine card_biUnion_le.trans ?_
        calc ∑ i : Fin n, (univ.filter fun u : Fin L → Fin Q => h ≤ agree u (U i)).card
            ≤ ∑ _i : Fin n, L.choose h * Q^(L - h) := sum_le_sum fun i _ => card_close h (U i)
          _ = n * (L.choose h * Q^(L - h)) := by simp
      have hQ : 0 < Q := by simp only [Q]; omega
      have hLh : h ≤ L := Nat.le_mul_of_pos_left h ha
      have h2 : n * (L.choose h * Q^(L - h)) < 2^h * L.choose h * Q^(L - h) := by
        have hc : 0 < L.choose h := Nat.choose_pos hLh
        have : n < 2^h := by omega
        have hq : 0 < Q^(L-h) := pow_pos hQ _
        nlinarith [Nat.mul_lt_mul_of_pos_right this (Nat.mul_pos hc hq)]
      have h3 : 2^h * L.choose h * Q^(L - h) ≤ Q^h * Q^(L - h) :=
        Nat.mul_le_mul_right _ (choose_bound a h)
      have h4 : Q^h * Q^(L - h) = Fintype.card (Fin L → Fin Q) := by
        rw [← pow_add, Nat.add_sub_cancel' hLh, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin]
      omega
    obtain ⟨u, hu⟩ : ∃ u, u ∉ bad := by
      by_contra hall
      have : (univ : Finset (Fin L → Fin Q)) ⊆ bad := fun u _ =>
        by_contra fun h => hall ⟨u, h⟩
      have := card_le_card this
      rw [card_univ] at this
      omega
    refine ⟨Fin.snoc U u, fun b c hbc => ?_⟩
    have hfar : ∀ i : Fin n, agree u (U i) < h := by
      intro i
      by_contra hc
      exact hu (mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩)
    revert hbc
    refine Fin.lastCases ?_ (fun b' => ?_) b <;> refine Fin.lastCases ?_ (fun c' => ?_) c
    · intro hb; exact absurd rfl hb
    · intro _; simpa [Fin.snoc_last, Fin.snoc_castSucc] using hfar c'
    · intro _; simpa [Fin.snoc_last, Fin.snoc_castSucc, agree_comm] using hfar b'
    · intro hb
      simpa [Fin.snoc_castSucc] using hU b' c' (fun h => hb (by rw [h]))

end HighRate

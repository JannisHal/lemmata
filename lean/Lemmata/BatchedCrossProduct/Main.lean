module

public import Lemmata.BatchedCrossProduct.Certificate
public import Lemmata.BatchedCrossProduct.Geometry
public import Lemmata.BatchedCrossProduct.ManyColumns
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false
open Lemmata.TensorRank

namespace Lemmata.BatchedCrossProduct

/-- The exact rank over fields containing the required quadratic root. -/
theorem rank_eq_nine {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (s : K) (hs : 3 * s^2 + 1 = 0) :
    (tensor K).rank = 9 := by
  apply le_antisymm
  · exact (Tensor.rank_le_iff _ _).mpr (rankLE_nine h2 s hs)
  · exact nine_le_rank h2

/-- The exact rank in characteristic three, via the saturated trace obstruction. -/
theorem rank_eq_ten_charThree {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (h3 : (3 : K) = 0) : (tensor K).rank = 10 := by
  have hu := (Tensor.rank_le_iff (tensor K) 10).mpr (rankLE_ten h2)
  have hl := nine_le_rank h2
  by_contra h
  have he : (tensor K).rank = 9 := by omega
  have h9 : (tensor K).RankLE 9 := (Tensor.rank_le_iff _ _).mp (by omega)
  exact not_rankLE_nine_charThree h2 h3 h9

/-- The ten-term decomposition is optimal in the absence of a quadratic root. -/
theorem rank_eq_ten_of_no_root {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (h3 : (3 : K) ≠ 0)
    (hn : ¬ ∃ s : K, 3 * s^2 + 1 = 0) : (tensor K).rank = 10 := by
  have hu := (Tensor.rank_le_iff (tensor K) 10).mpr (rankLE_ten h2)
  have hl := nine_le_rank h2
  by_contra h
  have he : (tensor K).rank = 9 := by omega
  have h9 : (tensor K).RankLE 9 := (Tensor.rank_le_iff _ _).mp (by omega)
  exact hn (saturated_implies_root h2 h3 h9)

private theorem exists_root_iff_card_mod_three {K : Type*} [Field K] [Fintype K]
    (h2 : (2 : K) ≠ 0) :
    (∃ s : K, 3 * s^2 + 1 = 0) ↔ Fintype.card K % 3 = 1 := by
  classical
  have h1lt : 1 < Fintype.card K := Fintype.one_lt_card
  have hcu : Fintype.card Kˣ = Fintype.card K - 1 := Fintype.card_units K
  constructor
  · rintro ⟨s, hs⟩
    have h3 : (3 : K) ≠ 0 := by
      intro h; rw [h, zero_mul, zero_add] at hs; exact one_ne_zero hs
    let ζ : K := (-1 + 3 * s) / 2
    have hζ3 : ζ ^ 3 = 1 := by
      dsimp [ζ]
      field_simp [h2]
      linear_combination 9 * (s - 1) * hs
    have hζne1 : ζ ≠ 1 := by
      intro heq
      have h3s : 3 * s = 3 := by
        dsimp [ζ] at heq
        have h' : -1 + 3 * s = 2 := by
          have := congrArg (· * (2 : K)) heq
          field_simp [h2] at this
          linear_combination this
        linear_combination h'
      have hs1 : s = 1 := mul_left_cancel₀ h3 (by simpa using h3s)
      rw [hs1] at hs
      have h4 : (2 : K) * 2 = 0 := by linear_combination hs
      exact mul_ne_zero h2 h2 h4
    have hζ0 : ζ ≠ 0 := by
      intro h0; rw [h0] at hζ3; norm_num at hζ3
    let u : Kˣ := Units.mk0 ζ hζ0
    have hu3 : u ^ 3 = 1 := by
      ext; simpa [u] using hζ3
    have hu1 : u ≠ 1 := by
      intro h1; exact hζne1 (congrArg Units.val h1)
    have hdvd3 : orderOf u ∣ 3 := orderOf_dvd_of_pow_eq_one hu3
    have hne1 : orderOf u ≠ 1 := orderOf_eq_one_iff.not.mpr hu1
    have hord : orderOf u = 3 := (Nat.Prime.eq_one_or_self_of_dvd (by decide) _ hdvd3).resolve_left hne1
    have hdvd : 3 ∣ Fintype.card K - 1 := by
      rw [← hord, ← hcu]
      exact orderOf_dvd_card
    obtain ⟨m, hm⟩ := hdvd
    omega
  · intro hmod
    set k : ℕ := (Fintype.card K - 1) / 3 with hk_def
    have hcard_u : Fintype.card Kˣ = 3 * k := by omega
    have hkpos : 0 < k := by
      by_contra hk0
      have hk_eq : k = 0 := by omega
      have hcu0 : Fintype.card Kˣ = 0 := by omega
      exact Fintype.card_pos_iff.mpr ⟨(1 : Kˣ)⟩ |>.ne' hcu0
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
    have hordg : orderOf g = 3 * k := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard_u]
    let u : Kˣ := g ^ k
    have hu3 : u ^ 3 = 1 := by
      dsimp [u]
      rw [← pow_mul, mul_comm, ← hordg, pow_orderOf_eq_one]
    have hu1 : u ≠ 1 := by
      intro h1
      have hdvd : orderOf g ∣ k := orderOf_dvd_of_pow_eq_one h1
      have hle : orderOf g ≤ k := Nat.le_of_dvd hkpos hdvd
      omega
    let ζ : K := u.val
    have hζ3 : ζ ^ 3 = 1 := by
      simpa [ζ] using congrArg Units.val hu3
    have hζne1 : ζ ≠ 1 := fun h => hu1 (Units.ext h)
    have h3 : (3 : K) ≠ 0 := by
      intro h3z
      have hcube : (ζ - 1) ^ 3 = 0 := by
        calc
          (ζ - 1) ^ 3 = ζ ^ 3 - 1 - 3 * ζ * (ζ - 1) := by ring
          _ = 1 - 1 - 0 * ζ * (ζ - 1) := by rw [hζ3, h3z]
          _ = 0 := by ring
      have hz : ζ - 1 = 0 := by
        have h0 : (ζ - 1) * ((ζ - 1) * (ζ - 1)) = 0 := by linear_combination hcube
        rcases mul_eq_zero.mp h0 with h | h
        · exact h
        · exact (mul_eq_zero.mp h).elim id id
      exact hζne1 (sub_eq_zero.mp hz)
    have hquad : ζ ^ 2 + ζ + 1 = 0 := by
      have hfac : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0 := by
        linear_combination hζ3
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hζne1)
    refine ⟨(2 * ζ + 1) / 3, ?_⟩
    field_simp [h3]
    linear_combination 4 * hquad

-- DOCS_BEGIN_MAIN
/-- Classification over every field of characteristic different from two. -/
theorem rank_classification {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    ((tensor K).rank = 9 ↔ ∃ s : K, 3 * s^2 + 1 = 0) ∧
    ((tensor K).rank = 10 ↔ ¬ ∃ s : K, 3 * s^2 + 1 = 0) := by
  by_cases h3 : (3 : K) = 0
  · simp [h3, rank_eq_ten_charThree h2 h3]
  by_cases hr : ∃ s : K, 3 * s^2 + 1 = 0
  · obtain ⟨s, hs⟩ := hr
    simp [rank_eq_nine h2 s hs, show ∃ t : K, 3 * t^2 + 1 = 0 from ⟨s, hs⟩]
  · simp [hr, rank_eq_ten_of_no_root h2 h3 hr]

theorem no_root_real : ¬ ∃ s : ℝ, 3 * s^2 + 1 = 0 := by
  rintro ⟨s,hs⟩
  nlinarith [sq_nonneg s]

theorem no_root_rat : ¬ ∃ s : ℚ, 3 * s^2 + 1 = 0 := by
  rintro ⟨s,hs⟩
  nlinarith [sq_nonneg s]

theorem rank_rat : (tensor ℚ).rank = 10 :=
  (rank_classification (by norm_num : (2 : ℚ) ≠ 0)).2.mpr no_root_rat

theorem rank_real : (tensor ℝ).rank = 10 :=
  (rank_classification (by norm_num : (2 : ℝ) ≠ 0)).2.mpr no_root_real

theorem rank_complex : (tensor ℂ).rank = 9 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-1/3 : ℂ) (n := 2) (by decide)
  exact rank_eq_nine (by norm_num) s (by rw [hs]; norm_num)

/-- Exact ranks over the rationals, reals, and complex numbers. -/
theorem standard_fields :
    (tensor ℚ).rank = 10 ∧ (tensor ℝ).rank = 10 ∧ (tensor ℂ).rank = 9 :=
  ⟨rank_rat, rank_real, rank_complex⟩

/-- Exact rank over every finite field of odd characteristic:
    rank 9 iff `|K| ≡ 1 (mod 3)`, and rank 10 otherwise. -/
theorem rank_finite_field {K : Type*} [Field K] [Fintype K] (h2 : (2 : K) ≠ 0) :
    ((tensor K).rank = 9 ↔ Fintype.card K % 3 = 1) ∧
    ((tensor K).rank = 10 ↔ Fintype.card K % 3 ≠ 1) := by
  have hcl := rank_classification h2
  have hiff := exists_root_iff_card_mod_three h2
  exact ⟨hcl.1.trans hiff, hcl.2.trans hiff.not⟩

/-- Concrete specializations of the general certificate. -/
theorem rank_F7 : (tensor (ZMod 7)).rank = 9 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact rank_eq_nine (by decide) (3 : ZMod 7) (by decide)

theorem rank_F13 : (tensor (ZMod 13)).rank = 9 := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact rank_eq_nine (by decide) (2 : ZMod 13) (by decide)

theorem rank_F3 : (tensor (ZMod 3)).rank = 10 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact rank_eq_ten_charThree (K := ZMod 3) (by decide) (by decide)

theorem rank_F5 : (tensor (ZMod 5)).rank = 10 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact (rank_classification (by decide : (2 : ZMod 5) ≠ 0)).2.mpr (by decide)
-- DOCS_END_MAIN

end Lemmata.BatchedCrossProduct

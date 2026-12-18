module

public import Lemmata.BoundedIndependence.HighRate.Cutoff
public import Lemmata.BoundedIndependence.FixedHost.SplitMatroid.Upper
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-!
# The factor-two formulations of Appendix D

* `class_upper` is **Proposition D.9**: for every elementary split presentation with a base, the
  box constraints, the cardinality constraint and the single cap below half the rank, `2N+2`
  inequalities in total, contain the incidence vectors of all independent sets and certify
  factor two for every nonnegative weight vector.
* `uniform_factor_two` gives the formulation with `2N+1` inequalities (box and cardinality) for
  every matroid with uniform caps between half the rank and the rank, again for all nonnegative
  weights; `explicit_factor_two` and `cutoff_factor_two` apply it to the families of
  Theorems D.1 and D.2.

The guarantee is stated for bases; since every base is independent and every independent set
extends to a base, it is also the factor-two guarantee for independent sets.
-/
noncomputable section
namespace HighRate
open Finset
open FixedHost.Rank FixedHost.Rank.SplitMatroid

section Class
variable {E X : Type} [DecidableEq E] [Fintype E]

/-- **Proposition D.9.** -/
theorem class_upper (G : Rules E X) (hG : ∃ B, G.Base B) :
    Fintype.card (Rows E) = 2 * Fintype.card E + 2 ∧
    (∀ I : Finset E, G.Indep I → Feasible G.keep.constraints (point I)) ∧
    (∀ (w : E → ℝ) (I : Finset E), ∑ i, w i * point I i = ∑ i ∈ I, w i) ∧
    ∀ (w : E → ℝ), (∀ i, 0 ≤ w i) → ∀ p : E → ℝ, Feasible G.keep.constraints p →
      ∃ B, G.Base B ∧ ∑ i, w i * p i ≤ 2 * ∑ i ∈ B, w i := by
  refine ⟨row_count E, fun I hI => ?_, fun w I => point_weight w I, fun w hw p hp =>
    Rules.Keep.weighted ((G.keep.feasible_iff p).mp hp) hG w hw⟩
  obtain ⟨B, hB, hIB⟩ := Rules.full G hI hG
  rw [Rules.Keep.feasible_iff]
  refine ⟨fun i => ?_, fun i => ?_, ?_, ?_⟩
  · unfold point; split <;> norm_num
  · unfold point; split <;> norm_num
  · rw [point_sum, univ_inter]
    exact_mod_cast hI.1
  · rw [point_sum]
    have h1 : (G.keep.S ∩ I).card ≤ (B ∩ G.keep.S).card :=
      card_le_card (fun x hx => mem_inter.mpr ⟨hIB (mem_inter.mp hx).2, (mem_inter.mp hx).1⟩)
    exact_mod_cast h1.trans (G.keep.ok B hB)

end Class

section Uniform

/-- Rows of the formulation with `2N+1` inequalities: two box constraints per element and the
cardinality constraint. -/
abbrev BoxRows (E : Type) := (E × Bool) ⊕ Unit

lemma boxRows_card (E : Type) [Fintype E] :
    Fintype.card (BoxRows E) = 2 * Fintype.card E + 1 := by
  simp [BoxRows, mul_comm]

variable {E : Type} [DecidableEq E] [Fintype E]

/-- The box constraints `0 ≤ p_i ≤ 1` and the cardinality constraint `∑ p_i ≤ m`. -/
def boxCard (m : ℕ) : BoxRows E → Form (E → ℝ)
  | .inl (i, false) => massForm {i}
  | .inl (i, true) => upper {i} 1
  | .inr () => upper univ m

lemma boxCard_iff (m : ℕ) (p : E → ℝ) :
    Feasible (boxCard m) p ↔ (∀ i, 0 ≤ p i) ∧ (∀ i, p i ≤ 1) ∧ ∑ i, p i ≤ m := by
  constructor
  · intro h
    exact ⟨fun i => by simpa [boxCard] using h (.inl (i, false)),
      fun i => by simpa [boxCard] using h (.inl (i, true)),
      by simpa [boxCard] using h (.inr ())⟩
  · rintro ⟨hn, hb, ht⟩ (⟨i, _ | _⟩ | ⟨⟩)
    · simpa [boxCard] using hn i
    · simpa [boxCard] using hb i
    · simpa [boxCard] using ht

/-- The cap of size zero on the empty set, retained when every cap is at least half the rank. -/
def emptyKeep {X : Type} (G : Rules E X) (h : ∀ x, G.rank ≤ 2 * G.cap x) : G.Keep :=
  ⟨∅, 0, fun _ _ => by simp, fun x => .inl (h x)⟩

/-- **The factor-two formulation with `2N+1` inequalities** for a matroid with uniform caps
between half the rank and the rank, for all nonnegative weights. -/
theorem uniform_factor_two {M : Matroid E} (h : UniformCaps M) :
    Fintype.card (BoxRows E) = 2 * Fintype.card E + 1 ∧ ∃ m : ℕ,
    (∀ I : Finset E, M.Indep ↑I → Feasible (boxCard m) (point I)) ∧
    (∀ (w : E → ℝ) (I : Finset E), ∑ i, w i * point I i = ∑ i ∈ I, w i) ∧
    ∀ (w : E → ℝ), (∀ i, 0 ≤ w i) → ∀ p : E → ℝ, Feasible (boxCard m) p →
      ∃ B : Finset E, M.IsBase ↑B ∧ ∑ i, w i * p i ≤ 2 * ∑ i ∈ B, w i := by
  obtain ⟨X, _, G, hG, r, rfl, _, hr2, hcaps⟩ := h
  have hhalf : ∀ x, G.rank ≤ 2 * G.cap x := fun x => by rw [(hcaps x).1]; omega
  refine ⟨boxRows_card E, G.rank, fun I hI => ?_, fun w I => point_weight w I,
    fun w hw p hp => ?_⟩
  · obtain ⟨B, hB, hIB⟩ := Matroid.Indep.exists_isBase_superset hI
    have hBf : B = ↑(Set.toFinite B).toFinset := by simp
    rw [hBf] at hB hIB
    have hb := (Rules.isBase G hG _).mp hB
    rw [boxCard_iff]
    refine ⟨fun i => ?_, fun i => ?_, ?_⟩
    · unfold point; split <;> norm_num
    · unfold point; split <;> norm_num
    · rw [point_sum, univ_inter]
      have hle : I.card ≤ ((Set.toFinite B).toFinset).card :=
        card_le_card (fun x hx => by exact_mod_cast hIB (mem_coe.mpr hx))
      exact_mod_cast hle.trans hb.1.le
  · obtain ⟨hn, hb, ht⟩ := (boxCard_iff _ p).mp hp
    have hrel : (emptyKeep G hhalf).Relax p := ⟨hn, hb, ht, by simp [emptyKeep]⟩
    obtain ⟨B, hB, hw'⟩ := Rules.Keep.weighted hrel hG w hw
    exact ⟨B, (Rules.isBase G hG B).mpr hB, hw'⟩

end Uniform

namespace Family
open scoped Classical

/-- **Theorem D.1(1), the upper bound**: at factor two, `2N+1` inequalities suffice for the
explicit matroids, for all nonnegative weights, bases and independent sets. -/
theorem explicit_factor_two : ∃ N₀ : ℕ, ∀ (C : ∀ n, Choice (ratio n) n), ∀ N ≥ N₀,
    Fintype.card (BoxRows (Fin N)) = 2 * N + 1 ∧ ∃ m : ℕ,
    (∀ I : Finset (Fin N), (explicitMatroid C N).Indep ↑I → Feasible (boxCard m) (point I)) ∧
    ∀ (w : Fin N → ℝ), (∀ i, 0 ≤ w i) → ∀ p : Fin N → ℝ, Feasible (boxCard m) p →
      ∃ B : Finset (Fin N), (explicitMatroid C N).IsBase ↑B ∧
        ∑ i, w i * p i ≤ 2 * ∑ i ∈ B, w i := by
  obtain ⟨c, _, N₀, h⟩ := explicit_max (b := 1) le_rfl (by norm_num)
  refine ⟨N₀, fun C N hN => ?_⟩
  obtain ⟨hcard, m, hI, _, hg⟩ := uniform_factor_two (h C N hN).2.1
  exact ⟨by simpa using hcard, m, hI, hg⟩

/-- The same for the families of Theorem D.2 with a fixed cutoff `b < 2`. -/
theorem cutoff_factor_two {b : ℝ} (hb1 : 1 ≤ b) (hb : b < 2) :
    ∃ N₀ : ℕ, ∀ (C : ∀ n, Choice (cutoffRatio b) n), ∀ N ≥ N₀,
    Fintype.card (BoxRows (Fin N)) = 2 * N + 1 ∧ ∃ m : ℕ,
    (∀ I : Finset (Fin N), (cutoffMatroid b C N).Indep ↑I → Feasible (boxCard m) (point I)) ∧
    ∀ (w : Fin N → ℝ), (∀ i, 0 ≤ w i) → ∀ p : Fin N → ℝ, Feasible (boxCard m) p →
      ∃ B : Finset (Fin N), (cutoffMatroid b C N).IsBase ↑B ∧
        ∑ i, w i * p i ≤ 2 * ∑ i ∈ B, w i := by
  obtain ⟨c, _, N₀, h⟩ := cutoff_max hb1 hb
  refine ⟨N₀, fun C N hN => ?_⟩
  obtain ⟨hcard, m, hI, _, hg⟩ := uniform_factor_two (h C N hN).2.1
  exact ⟨by simpa using hcard, m, hI, hg⟩

end Family

end HighRate

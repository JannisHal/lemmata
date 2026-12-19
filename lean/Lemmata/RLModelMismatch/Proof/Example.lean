module

public import Lemmata.RLModelMismatch.Proof.Bellman
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace Lemmata.RLModelMismatch.SignedExample

open Function
open scoped BigOperators

noncomputable section

/-- The state vector `(a,b)`, in coordinates zero and one. -/
def two (a b : ℝ) (s : Fin 2) : ℝ := if s = 0 then a else b

/-- Both simulator states are absorbing. -/
def nominal (s : Fin 2) : StateValues (Fin 2) := if s = 0 then two 1 0 else two 0 1

/-- Discount one fourth, with state costs one and zero. -/
def model : Simulator (Fin 2) Unit where
  discount := 1 / 4
  discount_nonneg := by norm_num
  discount_lt_one := by norm_num
  cost := fun i => two 1 0 i.1
  nominal := fun i => nominal i.1
  nominal_prob := by
    rintro ⟨s, _⟩
    constructor
    · intro j
      change 0 ≤ nominal s j
      by_cases hs : s = 0 <;> by_cases hj : j = 0 <;> norm_num [nominal, two, hs, hj]
    · change ∑ j, nominal s j = 1
      by_cases hs : s = 0 <;> norm_num [Fin.sum_univ_two, nominal, two, hs]

def zeroRows : RowSet (Fin 2) := ⟨{0}, Set.singleton_nonempty _, isCompact_singleton⟩
def offset : StateValues (Fin 2) := two (1 / 2) (-1 / 2)
def signedOffsets : RowSet (Fin 2) :=
  ⟨{0, offset}, ⟨0, by simp⟩, isCompact_singleton.insert _⟩

/-- The proxy adds offset `(1/2,-1/2)` at state zero, giving the signed row `(3/2,-1/2)`. -/
def confidence : Uncertainty model where
  trueOffsets := fun _ => zeroRows
  proxyOffsets := fun i => if i.1 = 0 then signedOffsets else zeroRows
  true_subset_proxy := by
    intro i u hu
    have he : u = 0 := by simpa only [zeroRows, Set.mem_singleton_iff] using hu
    subst u
    by_cases h : i.1 = 0 <;> simp [h, signedOffsets, zeroRows]
  true_prob := by
    intro i u hu
    have he : u = 0 := by simpa only [zeroRows, Set.mem_singleton_iff] using hu
    subst u
    simpa only [add_zero] using model.nominal_prob i

/-- The respective exact Q-tables of the true and proxy Bellman maps. -/
def trueTable : QTable (Fin 2) Unit := fun i => two (4 / 3) 0 i.1
def proxyTable : QTable (Fin 2) Unit := fun i => two (8 / 5) 0 i.1

private lemma mismatch_one : confidence.MismatchBound 1 := by
  intro i y hy
  refine ⟨0, by simp [confidence, zeroRows], ?_⟩
  by_cases h : i.1 = 0
  · have hy' : y = 0 ∨ y = offset := by simpa [confidence, h, signedOffsets] using hy
    rcases hy' with rfl | rfl <;> norm_num [rowL1, Fin.sum_univ_two, offset, two]
  · have hy' : y = 0 := by simpa [confidence, h, zeroRows] using hy
    subst y
    norm_num [rowL1]

private lemma support_zero (v : StateValues (Fin 2)) : zeroRows.support v = 0 := by
  apply le_antisymm
  · apply zeroRows.support_le v
    intro p hp
    have hp' : p = 0 := by simpa [zeroRows] using hp
    simp [hp', rowDot]
  · simpa only [rowDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero] using
      zeroRows.dot_le_support v (show (0 : StateValues (Fin 2)) ∈ zeroRows.carrier by simp [zeroRows])

private lemma support_signed (v : StateValues (Fin 2)) :
    signedOffsets.support v = max 0 (rowDot offset v) := by
  apply le_antisymm
  · apply signedOffsets.support_le v
    intro p hp
    have hp' : p = 0 ∨ p = offset := by simpa [signedOffsets] using hp
    rcases hp' with rfl | rfl
    · simpa only [rowDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero] using
        (le_max_left (0 : ℝ) (rowDot offset v))
    · exact le_max_right _ _
  · apply max_le
    · simpa only [rowDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero] using
        signedOffsets.dot_le_support v
          (show (0 : StateValues (Fin 2)) ∈ signedOffsets.carrier by simp [signedOffsets])
    · exact signedOffsets.dot_le_support v (by simp [signedOffsets])

private lemma greedy_unit (q : QTable (Fin 2) Unit) (s : Fin 2) : greedyValues q s = q (s, ()) := by
  obtain ⟨⟨⟩, ha⟩ := exists_greedy_action q s
  exact ha.symm

private lemma true_fixed : IsFixedPt (model.bellmanQ confidence.trueOffsets) trueTable := by
  funext i
  change model.bellmanRows confidence.trueOffsets (greedyValues trueTable) i = trueTable i
  rw [model.bellmanRows_apply]
  by_cases h : i.1 = 0 <;>
    norm_num [model, confidence, nominal, trueTable, two, h, support_zero, rowDot, Fin.sum_univ_two, greedy_unit]

private lemma proxy_fixed : IsFixedPt (model.bellmanQ confidence.proxyOffsets) proxyTable := by
  funext i
  change model.bellmanRows confidence.proxyOffsets (greedyValues proxyTable) i = proxyTable i
  rw [model.bellmanRows_apply]
  by_cases h : i.1 = 0 <;>
    norm_num [model, confidence, nominal, proxyTable, two, h, offset, support_zero, support_signed,
      rowDot, Fin.sum_univ_two, greedy_unit, max_eq_right]

/-- A contractive proxy with genuine signed rows, whose fixed point differs from the true
Q-table by exactly `4/15` in the sup norm. -/
theorem signed_proxy_example : confidence.MismatchBound 1 ∧ model.discount * (1 + 1) < 1 ∧
    (∃ p ∈ ((confidence.proxyOffsets (0, ())).translate (model.nominal (0, ()))).carrier,
      p 1 = -(1 / 2 : ℝ)) ∧
    IsFixedPt (model.bellmanQ confidence.trueOffsets) trueTable ∧
    IsFixedPt (model.bellmanQ confidence.proxyOffsets) proxyTable ∧
    ‖proxyTable - trueTable‖ = 4 / 15 := by
  refine ⟨mismatch_one, by norm_num [model], ?_, true_fixed, proxy_fixed, ?_⟩
  · refine ⟨model.nominal (0, ()) + offset, ⟨offset, ?_, rfl⟩, ?_⟩
    · simp [confidence, signedOffsets]
    · norm_num [model, nominal, offset, two, Pi.add_apply]
  · apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 15)).mpr
      intro i
      by_cases h : i.1 = 0 <;> norm_num [Pi.sub_apply, Real.norm_eq_abs, proxyTable, trueTable, two, h]
    · have h := norm_le_pi_norm (proxyTable - trueTable) (0, ())
      norm_num [Pi.sub_apply, Real.norm_eq_abs, proxyTable, trueTable, two] at h
      exact h

end

end Lemmata.RLModelMismatch.SignedExample

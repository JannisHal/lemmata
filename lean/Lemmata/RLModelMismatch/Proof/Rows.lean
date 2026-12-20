module

public import Lemmata.RLModelMismatch.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Lemmata.RLModelMismatch

open scoped BigOperators

variable {S : Type*} [Fintype S]

lemma rowDot_add_left (p u v : StateValues S) : rowDot (p + u) v = rowDot p v + rowDot u v := by
  simp only [rowDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma rowDot_sub_left (p u v : StateValues S) : rowDot (p - u) v = rowDot p v - rowDot u v := by
  simp only [rowDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma rowDot_sub_right (p v w : StateValues S) : rowDot p (v - w) = rowDot p v - rowDot p w := by
  simp only [rowDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma rowDot_mono_right {p v w : StateValues S} (hp : ∀ j, 0 ≤ p j) (hvw : v ≤ w) :
    rowDot p v ≤ rowDot p w :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hvw j) (hp j)

lemma continuous_rowDot_left (v : StateValues S) : Continuous (fun p => rowDot p v) :=
  continuous_finsetSum _ fun j _ => (continuous_apply j).mul continuous_const

lemma rowL1_nonneg (p : StateValues S) : 0 ≤ rowL1 p :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma rowL1_neg (p : StateValues S) : rowL1 (-p) = rowL1 p := by
  simp [rowL1]

lemma rowL1_add_le (p u : StateValues S) : rowL1 (p + u) ≤ rowL1 p + rowL1 u := by
  rw [rowL1, rowL1, rowL1, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => abs_add_le (p j) (u j)

lemma rowL1_eq_one {p : StateValues S} (hp : IsProbabilityRow p) : rowL1 p = 1 := by
  simp [rowL1, abs_of_nonneg, hp.1, hp.2]

lemma rowL1_le_card_mul_norm (p : StateValues S) : rowL1 p ≤ (Fintype.card S : ℝ) * ‖p‖ := by
  calc
    rowL1 p ≤ ∑ _j : S, ‖p‖ :=
      Finset.sum_le_sum fun j _ => by simpa only [Real.norm_eq_abs] using norm_le_pi_norm p j
    _ = _ := by simp

lemma continuous_rowL1 : Continuous (rowL1 (S := S)) :=
  continuous_finsetSum _ fun j _ => (continuous_apply j).abs

/-- Duality of the sum-of-absolute-values norm and the sup norm, including signed rows. -/
theorem abs_rowDot_le (p v : StateValues S) : |rowDot p v| ≤ rowL1 p * ‖v‖ := by
  calc
    |rowDot p v| ≤ ∑ j, |p j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, |p j| * |v j| := by simp only [abs_mul]
    _ ≤ ∑ j, |p j| * ‖v‖ := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v j)
        (abs_nonneg _)
    _ = rowL1 p * ‖v‖ := (Finset.sum_mul ..).symm

namespace RowSet

/-- The nonempty compact row set attains its support value in every direction. -/
theorem exists_support (U : RowSet S) (v : StateValues S) :
    ∃ p ∈ U.carrier, U.support v = rowDot p v := by
  obtain ⟨p, hp, hmax⟩ := U.compact.exists_isMaxOn U.nonempty
    (continuous_rowDot_left v).continuousOn
  have hg : IsGreatest ((fun q => rowDot q v) '' U.carrier) (rowDot p v) := by
    refine ⟨⟨p, hp, rfl⟩, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact hmax hq
  exact ⟨p, hp, hg.csSup_eq⟩

lemma dot_le_support (U : RowSet S) (v : StateValues S) {p : StateValues S}
    (hp : p ∈ U.carrier) : rowDot p v ≤ U.support v :=
  le_csSup (U.compact.image (continuous_rowDot_left v)).bddAbove ⟨p, hp, rfl⟩

lemma support_le (U : RowSet S) (v : StateValues S) {r : ℝ}
    (h : ∀ p ∈ U.carrier, rowDot p v ≤ r) : U.support v ≤ r := by
  obtain ⟨p, hp, heq⟩ := U.exists_support v
  rw [heq]
  exact h p hp

lemma support_mono (U V : RowSet S) (hUV : U.carrier ⊆ V.carrier) (v : StateValues S) :
    U.support v ≤ V.support v :=
  U.support_le v fun _ hp => V.dot_le_support v (hUV hp)

lemma support_mono_vector (U : RowSet S) (hU : ∀ p ∈ U.carrier, ∀ j, 0 ≤ p j)
    {v w : StateValues S} (hvw : v ≤ w) : U.support v ≤ U.support w :=
  U.support_le v fun p hp => (rowDot_mono_right (hU p hp) hvw).trans (U.dot_le_support w hp)

/-- Translation by the simulator row extracts the expectation appearing in a sampled update. -/
theorem support_translate (U : RowSet S) (p v : StateValues S) :
    (U.translate p).support v = rowDot p v + U.support v := by
  apply le_antisymm
  · apply (U.translate p).support_le v
    rintro _ ⟨u, hu, rfl⟩
    rw [rowDot_add_left]
    exact add_le_add le_rfl (U.dot_le_support v hu)
  · obtain ⟨u, hu, heq⟩ := U.exists_support v
    rw [heq, ← rowDot_add_left]
    exact (U.translate p).dot_le_support v ⟨u, hu, rfl⟩

private lemma support_sub_le (U : RowSet S) {L : ℝ} (hL : ∀ p ∈ U.carrier, rowL1 p ≤ L)
    (v w : StateValues S) : U.support v - U.support w ≤ L * ‖v - w‖ := by
  obtain ⟨p, hp, heq⟩ := U.exists_support v
  calc
    U.support v - U.support w ≤ rowDot p v - rowDot p w := by
      rw [heq]; exact sub_le_sub_left (U.dot_le_support w hp) _
    _ = rowDot p (v - w) := (rowDot_sub_right ..).symm
    _ ≤ |rowDot p (v - w)| := le_abs_self _
    _ ≤ L * ‖v - w‖ :=
      (abs_rowDot_le p (v - w)).trans (mul_le_mul_of_nonneg_right (hL p hp) (norm_nonneg _))

/-- A support map is Lipschitz with the absolute row-mass bound, not a bound on signed mass. -/
theorem support_lipschitz (U : RowSet S) {L : ℝ} (hL : ∀ p ∈ U.carrier, rowL1 p ≤ L)
    (v w : StateValues S) : |U.support v - U.support w| ≤ L * ‖v - w‖ := by
  rw [abs_le]
  refine ⟨?_, U.support_sub_le hL v w⟩
  have h := U.support_sub_le hL w v
  rw [norm_sub_rev w v] at h
  linarith only [h]

/-- A nearest true offset exists for each proxy offset. -/
theorem exists_nearest (U : RowSet S) (v : StateValues S) :
    ∃ p ∈ U.carrier, U.nearestError v = rowL1 (v - p) := by
  have hc : Continuous (fun p => rowL1 (v - p)) :=
    continuous_rowL1.comp (continuous_const.sub continuous_id)
  obtain ⟨p, hp, hmin⟩ := U.compact.exists_isMinOn U.nonempty hc.continuousOn
  have hl : IsLeast ((fun q => rowL1 (v - q)) '' U.carrier) (rowL1 (v - p)) := by
    refine ⟨⟨p, hp, rfl⟩, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact hmin hq
  exact ⟨p, hp, hl.csInf_eq⟩

lemma nearestError_le (U : RowSet S) (v : StateValues S) {p : StateValues S}
    (hp : p ∈ U.carrier) : U.nearestError v ≤ rowL1 (v - p) :=
  csInf_le ⟨0, by rintro _ ⟨q, _, rfl⟩; exact rowL1_nonneg _⟩ ⟨p, hp, rfl⟩

lemma nearestError_nonneg (U : RowSet S) (v : StateValues S) : 0 ≤ U.nearestError v := by
  obtain ⟨p, _, hp⟩ := U.exists_nearest v
  rw [hp]; exact rowL1_nonneg _

private lemma nearestError_sub_le (U : RowSet S) (v w : StateValues S) :
    U.nearestError v - U.nearestError w ≤ rowL1 (v - w) := by
  obtain ⟨p, hp, heq⟩ := U.exists_nearest w
  have h₁ := U.nearestError_le v hp
  rw [← sub_add_sub_cancel v w p] at h₁
  have h₂ := rowL1_add_le (v - w) (w - p)
  rw [← heq] at h₂
  linarith only [h₁, h₂]

lemma continuous_nearestError (U : RowSet S) : Continuous U.nearestError := by
  have h : LipschitzWith (Fintype.card S) U.nearestError := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    rw [Real.dist_eq, dist_eq_norm, NNReal.coe_natCast]
    apply (show |U.nearestError v - U.nearestError w| ≤ rowL1 (v - w) from ?_).trans
      (rowL1_le_card_mul_norm _)
    rw [abs_le]
    refine ⟨?_, U.nearestError_sub_le v w⟩
    have hrev := U.nearestError_sub_le w v
    rw [← neg_sub v w, rowL1_neg] at hrev
    linarith only [hrev]
  exact h.continuous

/-- The outer maximum in the paper's directed discrepancy also exists. -/
theorem exists_mismatch (U V : RowSet S) :
    ∃ p ∈ V.carrier, U.mismatch V = U.nearestError p := by
  obtain ⟨p, hp, hmax⟩ := V.compact.exists_isMaxOn V.nonempty U.continuous_nearestError.continuousOn
  have hg : IsGreatest (U.nearestError '' V.carrier) (U.nearestError p) := by
    refine ⟨⟨p, hp, rfl⟩, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact hmax hq
  exact ⟨p, hp, hg.csSup_eq⟩

lemma nearestError_le_mismatch (U V : RowSet S) {p : StateValues S} (hp : p ∈ V.carrier) :
    U.nearestError p ≤ U.mismatch V :=
  le_csSup (V.compact.image U.continuous_nearestError).bddAbove ⟨p, hp, rfl⟩

lemma mismatch_nonneg (U V : RowSet S) : 0 ≤ U.mismatch V := by
  obtain ⟨p, hp⟩ := V.nonempty
  exact (U.nearestError_nonneg p).trans (U.nearestError_le_mismatch V hp)

/-- The comparison-witness hypothesis is exactly a bound on the max-min discrepancy. -/
theorem mismatchBound_iff (U V : RowSet S) (β : ℝ) :
    U.MismatchBound V β ↔ U.mismatch V ≤ β := by
  constructor
  · intro h
    obtain ⟨y, hy, heq⟩ := U.exists_mismatch V
    obtain ⟨x, hx, hxy⟩ := h y hy
    rw [heq]
    exact (U.nearestError_le y hx).trans hxy
  · intro h y hy
    obtain ⟨x, hx, heq⟩ := U.exists_nearest y
    refine ⟨x, hx, ?_⟩
    rw [← heq]
    exact (U.nearestError_le_mismatch V hy).trans h

/-- Lemma 3.2 and its lower bound for nested regions. Translation by a common row cancels. -/
theorem support_gap (U V : RowSet S) (hUV : U.carrier ⊆ V.carrier) {β : ℝ}
    (hnear : U.MismatchBound V β) (v : StateValues S) :
    0 ≤ V.support v - U.support v ∧ V.support v - U.support v ≤ β * ‖v‖ := by
  refine ⟨sub_nonneg.mpr (U.support_mono V hUV v), ?_⟩
  obtain ⟨y, hy, heq⟩ := V.exists_support v
  obtain ⟨x, hx, hxy⟩ := hnear y hy
  calc
    V.support v - U.support v ≤ rowDot y v - rowDot x v := by
      rw [heq]; exact sub_le_sub_left (U.dot_le_support v hx) _
    _ = rowDot (y - x) v := (rowDot_sub_left ..).symm
    _ ≤ |rowDot (y - x) v| := le_abs_self _
    _ ≤ β * ‖v‖ := (abs_rowDot_le (y - x) v).trans
      (mul_le_mul_of_nonneg_right hxy (norm_nonneg v))

/-- A proxy row need not be nonnegative. Its absolute mass is bounded using a nearby true row. -/
theorem translate_proxy_mass (U V : RowSet S) (p : StateValues S) {β : ℝ}
    (hprob : ∀ x ∈ U.carrier, IsProbabilityRow (p + x)) (hnear : U.MismatchBound V β)
    {q : StateValues S} (hq : q ∈ (V.translate p).carrier) : rowL1 q ≤ 1 + β := by
  obtain ⟨y, hy, rfl⟩ := hq
  obtain ⟨x, hx, hxy⟩ := hnear y hy
  have heq : p + y = (p + x) + (y - x) := by
    funext j
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  change rowL1 (p + y) ≤ 1 + β
  rw [heq]
  exact (rowL1_add_le _ _).trans (add_le_add (rowL1_eq_one (hprob x hx)).le hxy)

end RowSet

variable {A : Type*} [Fintype A] [Nonempty S] [Nonempty A] {M : Simulator S A}

lemma Uncertainty.mismatchBound_beta (C : Uncertainty M) : C.MismatchBound C.beta := by
  intro i
  apply ((C.trueOffsets i).mismatchBound_iff (C.proxyOffsets i) C.beta).mpr
  exact Finset.le_sup' (fun j => (C.trueOffsets j).mismatch (C.proxyOffsets j)) (Finset.mem_univ i)

lemma Uncertainty.beta_nonneg (C : Uncertainty M) : 0 ≤ C.beta := by
  obtain ⟨i⟩ := (inferInstance : Nonempty (S × A))
  exact ((C.trueOffsets i).mismatch_nonneg (C.proxyOffsets i)).trans
    (Finset.le_sup' (fun j => (C.trueOffsets j).mismatch (C.proxyOffsets j)) (Finset.mem_univ i))

/-- Remark 3.4: with nested compact sets, zero discrepancy means no relaxation at any row. -/
theorem Uncertainty.beta_zero_iff (C : Uncertainty M) :
    C.beta = 0 ↔ ∀ i, (C.trueOffsets i).carrier = (C.proxyOffsets i).carrier := by
  constructor
  · intro h i
    apply Set.Subset.antisymm (C.true_subset_proxy i)
    intro y hy
    obtain ⟨x, hx, hxy⟩ := C.mismatchBound_beta i y hy
    rw [h] at hxy
    have he : y = x := by
      funext j
      have hj : |(y - x) j| ≤ rowL1 (y - x) :=
        Finset.single_le_sum (fun k _ => abs_nonneg ((y - x) k)) (Finset.mem_univ j)
      exact sub_eq_zero.mp (abs_nonpos_iff.mp (hj.trans hxy))
    exact he.symm ▸ hx
  · intro h
    apply le_antisymm _ C.beta_nonneg
    apply Finset.sup'_le
    intro i _
    apply ((C.trueOffsets i).mismatchBound_iff (C.proxyOffsets i) 0).mp
    intro y hy
    exact ⟨y, (h i).symm ▸ hy, by simp [rowL1]⟩

end Lemmata.RLModelMismatch

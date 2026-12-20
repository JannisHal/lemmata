module

public import Lemmata.RLModelMismatch.Proof.Bellman
public import Mathlib.Order.Filter.AtTopBot.Field

@[expose] public section

namespace Lemmata.RLModelMismatch
open Filter
open scoped Topology

/-- A nonnegative error subject to eventual relaxed descent to every positive threshold
vanishes if the total step length diverges. -/
theorem vanishes_of_relaxed_descent {x a : ℕ → ℝ} (hx : ∀ n, 0 ≤ x n)
    (ha : ∀ n, 0 ≤ a n) (ha₁ : ∀ n, a n ≤ 1)
    (hs : Tendsto (fun n => ∑ i ∈ Finset.range n, a i) atTop atTop)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, x (n + 1) ≤ (1 - a n) * x n + a n * ε) :
    Tendsto x atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun b hb => Eventually.of_forall fun n => hb.trans_le (hx n), ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h (ε / 2) (half_pos hε))
  have he : ∃ n ≥ N, x n < ε := by
    by_contra! hlarge
    have hbound : ∀ n ≥ N, x n + (ε / 2) * (∑ i ∈ Finset.range n, a i) ≤
        x N + (ε / 2) * (∑ i ∈ Finset.range N, a i) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact le_rfl
      | succ n hn ih =>
        rw [Finset.sum_range_succ]
        linarith only [ih, hN n hn, mul_le_mul_of_nonneg_left (hlarge n hn) (ha n)]
    obtain ⟨n, hn, hgt⟩ := ((eventually_ge_atTop N).and
      ((hs.const_mul_atTop (half_pos hε)).eventually
        (eventually_gt_atTop (x N + (ε / 2) * (∑ i ∈ Finset.range N, a i))))).exists
    linarith only [hgt, hbound n hn, hx n]
  obtain ⟨n, hn, hlt⟩ := he
  apply eventually_atTop.2
  refine ⟨n, ?_⟩
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact hlt
  | succ m hm ih =>
    apply (hN m (hn.trans hm)).trans_lt
    have hmax := max_lt ih (half_lt_self hε)
    calc
      _ ≤ (1 - a m) * max (x m) (ε / 2) + a m * max (x m) (ε / 2) :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) (sub_nonneg.mpr (ha₁ m)))
          (mul_le_mul_of_nonneg_left (le_max_right ..) (ha m))
      _ = max (x m) (ε / 2) := by ring
      _ < ε := hmax

end Lemmata.RLModelMismatch

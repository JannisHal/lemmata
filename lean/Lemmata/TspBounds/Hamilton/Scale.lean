module

public import Lemmata.TspBounds.Common.Entropy
public import Lemmata.TspBounds.Hamilton.Transfer
public import Lemmata.BoundedIndependence.FixedHost.Local.Exponential

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! Fix the small-set cutoff before taking the number of rows large.
The exponential rate of the column partition can be made smaller than
the rate in the signed test, uniformly for the two city budgets. -/
noncomputable section
namespace Hamilton
open Finset Filter TspCount FixedHost.Rank
open Real (exp)
set_option synthInstance.maxSize 512

def penalty := growth 0.000001 / (8 * multiplier full * (full:ℝ))
def rate := penalty / 74

lemma full_pos : 0 < full := by decide
lemma multi_pos : 0 < multiplier full := by decide
lemma penalty_pos : 0 < penalty := by
  have := growth_pos (η := 0.000001) (by norm_num) (by norm_num)
  have := multi_pos
  have := full_pos
  unfold penalty
  positivity
lemma rate_pos : 0 < rate := by exact div_pos penalty_pos (by norm_num)

structure Scale (n d K : ℕ) : Prop where
  high : 2*full ≤ K
  many : K ≤ n
  sparse : (K:ℝ) * allowance full K ≤ (n:ℝ)
  count : ∀ F : Finset (Finset (Place steps n)),
    (∀ S ∈ F, (K:ℝ) * S.card ≤ 2*Fintype.card (Place steps n)) →
    (F.card:ℝ) ≤ exp (2*penalty*Fintype.card (Place steps n))
  positive : 1 ≤ d
  depth : n ≤ 2*multiplier full*d
  absorb : 4*108 / 0.000001 ≤ rate*n

theorem scales : ∀ᶠ n : ℕ in atTop, ∃ d K, Scale n d K ∧ Nonempty (Layout n d K) := by
  obtain ⟨K,hK,hcount⟩ := sparse_count penalty_pos (2*full)
  obtain ⟨a,ha⟩ := exists_nat_gt ((4*108 / 0.000001) / rate)
  filter_upwards [layouts K,eventually_ge_atTop K,eventually_ge_atTop (K*allowance full K),
    eventually_ge_atTop a,eventually_ge_atTop (multiplier full)] with n hl hk hr hb hn
  let d := n / multiplier full
  have hd : 1 ≤ d := Nat.div_pos hn multi_pos
  have ht := Nat.div_add_mod n (multiplier full)
  have hu := Nat.mod_lt n multi_pos
  have hw : multiplier full ≤ multiplier full * d := Nat.le_mul_of_pos_right _ hd
  refine ⟨d,K,⟨hK,hk,?_,hcount _,hd,?_,?_⟩,hl d (Nat.mul_div_le _ _)⟩
  · exact_mod_cast hr
  · rw [mul_assoc]; unfold d at *; omega
  · rw [mul_comm rate]
    exact (div_le_iff₀ rate_pos).mp (ha.le.trans (show (a:ℝ) ≤ n by exact_mod_cast hb))

variable {n d K N : ℕ}

lemma Scale.depth_bound (a : Scale n d K) :
    4*penalty*Fintype.card (Place steps n) ≤ growth 0.000001 * d := by
  rw [places_card,Nat.cast_mul]
  have h : (n:ℝ) ≤ 2 * (multiplier full:ℝ) * d := by exact_mod_cast a.depth
  have hpos := full_pos
  have hmul := multi_pos
  calc
    _ ≤ 4*penalty*((full:ℝ)*(2*(multiplier full:ℝ)*d)) := by
      have := penalty_pos
      gcongr
    _ = _ := by unfold penalty; field_simp; ring

lemma Scale.size (a : Scale n d K) (hn : n ≤ N)
    (hu : N ≤ 37 * Fintype.card (Place steps n))
    {F : Finset (Finset (Place steps n))}
    (hF : ∀ S ∈ F, (K:ℝ) * S.card ≤ 2*Fintype.card (Place steps n)) (hf : F.Nonempty)
    (R : Type) [Fintype R]
    (h : Large (0.000001 * exp (growth 0.000001 * d) / (Fintype.card ↥F:ℝ)) R) :
    exp (rate*N) ≤ Fintype.card R := by
  have hsmall := a.count F hF
  have hrate := rate_pos
  have hb : 4*108 / 0.000001 ≤ rate*N := a.absorb.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hn) hrate.le)
  refine Local.absorb (by positivity) (by norm_num) (by norm_num) hb (le_trans ?_ h)
  rw [Fintype.card_coe,le_div_iff₀ (by exact_mod_cast card_pos.mpr hf : (0:ℝ) < F.card)]
  have he : 4 * (rate*N) ≤ 2*penalty*Fintype.card (Place steps n) := by
    have hc : (N:ℝ) ≤ 37 * (Fintype.card (Place steps n):ℝ) := by exact_mod_cast hu
    unfold rate
    linarith [mul_le_mul_of_nonneg_left hc penalty_pos.le]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (mul_le_mul_of_nonneg_left hsmall (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith [a.depth_bound]

namespace Layout
variable (A : Layout n d K)

theorem sparse_marks (a : Scale n d K) (s : Tie (Place steps n) → Strip) (u : Word n) :
    ∃ J, (A.net.before u s).Marks (A.net.factor u s) (Network.tip s) J ∧ J.card ≤ n ∧
      (K:ℝ)*J.card ≤ 2*Fintype.card (Place steps n) := by
  obtain ⟨J,hj,h⟩ := A.net.marks u s (K := K) (by rw [lane_card]; have := a.many; omega)
  have hs : small A.net.name K ≤ allowance full K := A.sparse
  have hh := (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg K)).trans a.sparse
  have ht : (n:ℝ) ≤ (Fintype.card (Place steps n):ℝ) := by
    rw [places_card]; exact_mod_cast Nat.le_mul_of_pos_left n full_pos
  have hb : (K:ℝ)*J.card ≤ 2*Fintype.card (Place steps n) := by linarith
  refine ⟨J,hj,?_,hb⟩
  rw [places_card] at hb
  have hle : K*J.card ≤ 2*(full*n) := by exact_mod_cast hb
  exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ a.high).trans
    (hle.trans_eq (mul_assoc _ _ _).symm)) (Nat.mul_pos (by decide) full_pos)

end Layout
end Hamilton

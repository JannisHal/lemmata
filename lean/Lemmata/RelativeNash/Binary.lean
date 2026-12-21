module

public import Lemmata.RelativeNash.Core
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Adding the two ordinary loss budgets cancels the conditional transfer.
All label masses have been divided by the corresponding maximum. -/

noncomputable section
namespace Lemmata.RelativeNash.Binary
open Finset

/-- At a heavy row label the coefficient of the column mass must be
negative. Replacing that mass by one can only decrease the total loss. -/
lemma peak_sum {a' b V W z : ℝ} (ha' : a' ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hv : 1/2 ≤ V) (hz : z ≤ 1/10) (hl : V + b*(W-1-a') ≤ z) :
    V + W ≤ 2 + z := by
  have hneg : W-1-a' ≤ 0 := by
    by_contra! h'
    linarith only [mul_nonneg hb h'.le, hl, hv, hz]
  linarith only [hl, mul_le_mul_of_nonpos_right hb' hneg, ha']

/-- Normalize an aggregate regret or deviation budget. L counts groups.
P is a maximum own-group mass, and Q is the opposing maximum. -/
theorem normalize {P Q L t D E C : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hL : 1 ≤ L * P)
    (hc : 0 ≤ C) (ht : 0 ≤ t)
    (he : E ≤ t * (C * Q)) (hd : P * Q * D ≤ E) :
    D ≤ C * t * L := by
  apply le_of_mul_le_mul_left _ (mul_pos hP hQ)
  have hz : 0 ≤ t * (C * Q) := by positivity
  linarith only [hd, he, mul_le_mul_of_nonneg_left hL hz]

variable {I : Type} [Fintype I]

/-- Propagate from the heaviest label, comparing with W at every step. -/
lemma step {a a' b V W : ℝ} (ha : 1/4 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hv : 1/2 ≤ V) (hl : a*V + b*(W-a-a') ≤ 3/40) :
    W - 23/40 ≤ a' := by
  have h := mul_le_mul_of_nonneg_left hv (by linarith only [ha] : 0 ≤ a)
  have hneg : W-a-a' ≤ 0 := by
    by_contra! h'
    linarith only [mul_nonneg hb h'.le, hl, h, ha]
  linarith only [hl, h, ha', mul_le_mul_of_nonpos_right hb' hneg]

lemma product {a a' b V W : ℝ} (ha : 17/20 ≤ a) (ha' : a' ≤ 1) (hb : 0 ≤ b)
    (hv : 1/2 ≤ V) (hw : 57/40 ≤ W) (hl : a*V + b*(W-a-a') ≤ 3/40) :
    7/10 ≤ a*b := by
  have ha0 : 0 ≤ a := by linarith only [ha]
  have hi : a/2 - 3/40 ≤ b*(a-17/40) := by
    linarith only [hl, mul_le_mul_of_nonneg_left hv ha0,
      mul_le_mul_of_nonneg_left (show 17/40 ≤ W-a' by linarith only [hw,ha']) hb]
  apply le_of_mul_le_mul_right _ (by linarith only [ha] : 0 < a-17/40)
  linarith only [mul_le_mul_of_nonneg_left hi ha0,
    mul_nonneg (by linarith only [ha] : 0 ≤ a-17/20) (by linarith only [ha] : 0 ≤ a-7/10)]

/-- The gap bound uses only total loss, feasible within-label deviations,
and the single orbit. The total budget improves once V+W is bounded. -/
theorem cycle (next : I → I) (orbit : ∀ i j, ∃ k : ℕ, next^[k] i = j)
    (a b D G : I → ℝ) {V W t : ℝ}
    (ha : ∀ i, a i ≤ 1) (hb0 : ∀ i, 0 ≤ b i) (hb : ∀ i, b i ≤ 1)
    (hmax : ∃ i, a i = 1) (hn : Function.Surjective next)
    (hv : 1/2 ≤ V) (hw : 1 ≤ W) (hvW : V + W ≤ 3)
    (hcol : ∀ i, a (next i) + a i/2 ≤ W)
    (hl : ∀ i, a i * V + b i*(W-a i-a (next i)) = D i)
    (hd : ∀ i, 0 ≤ D i)
    (hloss : ∀ c : ℝ, 2 ≤ c → V + W ≤ c → ∑ i, D i ≤ c * (17/16) * t * Fintype.card I)
    (ht : t * Fintype.card I ≤ 1/32)
    (hg : ∀ i, 0 ≤ G i)
    (hgain : ∑ i, a i * b i * G i ≤ ∑ i, D i) :
    (∀ i, 0 < a i ∧ 0 < b i) ∧ ∑ i, G i ≤ (10/3)*t*Fintype.card I := by
  obtain ⟨i,hi⟩ := hmax
  have hd' (j : I) := single_le_sum (f := D) (fun l _ => hd l) (mem_univ j)
  have hvW' : V + W ≤ 21/10 := by
    have hu := hl i
    rw [hi,one_mul] at hu
    have h : V + W ≤ 2 + 1/10 :=
      peak_sum (ha (next i)) (hb0 i) (hb i) hv le_rfl
        (by linarith only [hu, hd' i,hloss 3 (by norm_num) hvW, ht])
    linarith only [h]
  have hbudget : ∑ j, D j ≤ 9/4*t*Fintype.card I := by
    have h1 := hloss (21/10) (by norm_num) hvW'
    linarith only [h1, sum_nonneg (s := univ) (fun j _ => hd j)]
  have hone (j : I) : a j * V + b j*(W-a j-a (next j)) ≤ 3/40 := by
    rw [hl j]
    linarith only [hd' j, hbudget, ht]
  have spread (j : I) : W - 23/40 ≤ a j := by
    obtain ⟨m,hm⟩ := orbit (next i) j
    rw [← hm]
    clear hm
    induction m with
    | zero => exact step (by rw [hi]; norm_num) (ha i) (hb0 i) (hb i) hv (hone i)
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      apply step _ (ha _) (hb0 _) (hb _) hv (hone _)
      linarith only [ih, hw]
  obtain ⟨j,hj⟩ := hn i
  have hw' : 57/40 ≤ W := by
    have hh := hcol j
    rw [hj, hi] at hh
    linarith only [hh, spread j]
  have allA (l : I) : 17/20 ≤ a l := by linarith only [spread l,hw']
  have both (l : I) := product (allA l) (ha _) (hb0 l) hv hw' (hone l)
  constructor
  · intro l
    exact ⟨by linarith only [allA l], by linarith only [both l,mul_le_mul_of_nonneg_right (ha l) (hb0 l)]⟩
  have hc : (7/10) * ∑ l, G l ≤ ∑ l, a l * b l * G l := by
    rw [Finset.mul_sum]
    exact sum_le_sum (fun l _ => mul_le_mul_of_nonneg_right (both l) (hg l))
  linarith only [hbudget, hgain, hc, sum_nonneg (s := univ) (fun l _ => hg l)]

/-- At least a third of the labels escape the sparse-support penalty. -/
theorem few_bad (G : I → ℝ) (bad : Finset I) {t : ℝ}
    (ht : 0 < t) (hG : ∀ i, 0 ≤ G i)
    (hg : ∑ i, G i ≤ (10/3)*t*Fintype.card I)
    (hb : ∀ i ∈ bad, 5*t ≤ G i) :
    3 * (bad.card : ℝ) ≤ 2 * Fintype.card I := by
  have h₁ : (bad.card : ℝ) * (5*t) ≤ ∑ i ∈ bad, G i := by
    simpa using sum_le_sum (s := bad) (f := fun _ => 5*t) hb
  have h₂ : (∑ i ∈ bad, G i) ≤ ∑ i, G i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ bad) (fun i _ _ => hG i)
  apply le_of_mul_le_mul_right _ ht
  linarith only [h₁, h₂, hg]

end Lemmata.RelativeNash.Binary

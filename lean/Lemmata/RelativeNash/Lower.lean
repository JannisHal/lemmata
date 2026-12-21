module

public import Lemmata.RelativeNash.GroupGame

@[expose] public section

/-!
Sharp support lower bound for the explicit binary family. All statements
are for expected payoff approximation. The only sums of regrets are the
two ordinary regret budgets of the full game.
-/

noncomputable section
namespace Lemmata.RelativeNash.Binary
open Finset Blocks
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
  {D : J → J → ℝ} {k : ℕ} {b : ℝ} {next : I → I}
  {p q : I × J → ℝ} {a c : I → ℝ} {u v : I → J → ℝ}
  {P Q V W t : ℝ}

def bonus (k : ℕ) (b : ℝ) (p : J → ℝ) : ℝ := if Small k p then b else 0

omit [Fintype J] in
lemma bonus_nonneg (k : ℕ) (hb : 0 ≤ b) (p : J → ℝ) : 0 ≤ bonus k b p := by
  unfold bonus
  split <;> simp [hb]

omit [Fintype J] in
lemma bonus_cases (k : ℕ) (b : ℝ) (p : J → ℝ) :
    bonus k b p = 0 ∨ (bonus k b p = b ∧ Small k p) := by
  unfold bonus
  split <;> simp_all

lemma row_bounds (hD : Threat D k b) (hb : 0 ≤ b) (hq : Split q c v)
    (hQ : ∀ i, c i ≤ Q) (hQ' : ∃ i, c i = Q)
    (hV : ∀ x, vals (row I D) q x ≤ V) (hV' : ∃ x, vals (row I D) q x = V) :
    (1/2)*Q ≤ V ∧ V ≤ Q ∧
    ∀ i, c i * ((1 + bonus k b (v i))/2) ≤ V := by
  have hh (i : I) := (hD.move (v i) (hq.inner i) _ (bonus_cases k b _)).1
  have hu (i : I) : c i * ((1 + bonus k b (v i))/2) ≤ V := by
    obtain ⟨x,hx⟩ := hh i
    refine le_trans ?_ (hV (i,x))
    rw [row_value hq]
    exact mul_le_mul_of_nonneg_left (by linarith only [hx]) (hq.outer.1 _)
  obtain ⟨i,hi⟩ := hQ'
  refine ⟨?_,?_,hu⟩
  · rw [← hi, mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_left
      (by linarith only [bonus_nonneg k hb (v i)]) (hq.outer.1 i)) (hu i)
  · obtain ⟨⟨j,x⟩,hj⟩ := hV'
    rw [← hj, row_value hq]
    refine le_trans ?_ (hQ j)
    exact mul_le_of_le_one_right (hq.outer.1 _) (sub_le_self _
      (cost_range (hq.inner _) hD x x).1.1)

lemma col_bounds (hD : Threat D k b) (hb : 0 ≤ b) (hp : Split p a u)
    (hn : Function.Surjective next) (hP : ∀ i, a i ≤ P) (hP' : ∃ i, a i = P)
    (hW : ∀ y, vals (col next D) p y ≤ W) (hW' : ∃ y, vals (col next D) p y = W) :
    P ≤ W ∧ W ≤ 2*P ∧
    ∀ i, a (next i) + a i * ((1 + bonus k b (u i))/2) ≤ W := by
  have hu (i : I) : a (next i) + a i * ((1 + bonus k b (u i))/2) ≤ W := by
    obtain ⟨y,hy⟩ := (hD.move (u i) (hp.inner i) _ (bonus_cases k b _)).2
    refine le_trans ?_ (hW (i,y))
    rw [col_value hp]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hy (hp.outer.1 i))
  refine ⟨?_,?_,hu⟩
  · obtain ⟨i,hi⟩ := hP'
    obtain ⟨j,hj⟩ := hn i
    rw [← hi, ← hj]
    exact le_trans (le_add_of_nonneg_right (mul_nonneg (hp.outer.1 _)
      (div_nonneg (add_nonneg zero_le_one (bonus_nonneg k hb _)) (by norm_num)))) (hu j)
  · obtain ⟨⟨j,y⟩,hj⟩ := hW'
    rw [← hj, col_value hp, two_mul]
    exact add_le_add (hP _) ((mul_le_of_le_one_right (hp.outer.1 _)
      (cost_range (hp.inner _) hD y y).2.2).trans (hP j))

/-- When divided by the product of the two maximum masses, the two
deviations pay for both support bonuses. -/
lemma gain {r r' s z z' d : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hv : s * ((1+z')/2) ≤ V) (hw : r' + r*((1+z)/2) ≤ W) :
    r/P * (s/Q) * ((z+z')/2) ≤ r/P * (V/Q - s/Q*(1-d)) +
      s/Q * (W/P-r'/P-r/P*d) := by
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hv hr, mul_le_mul_of_nonneg_left hw hs]

omit [DecidableEq I] in
lemma dense (hp : Split p a u) (ha : ∀ i, 0 < a i)
    (G : I → ℝ) (ht : 0 < t)
    (hG : ∀ i, 0 ≤ G i) (hg : ∑ i, G i ≤ (10/3)*t*Fintype.card I)
    (hh : ∀ i, Small k (u i) → 5*t ≤ G i) :
    Fintype.card I * (k+1) ≤ 3 * suppSize p := by
  let B := univ.filter (fun i => Small k (u i))
  have hb : 3 * (B.card : ℝ) ≤ 2 * Fintype.card I :=
    few_bad G B ht hG hg (fun i hi => hh i (mem_filter.mp hi).2)
  have hc : 3 * B.card ≤ 2 * Fintype.card I := by exact_mod_cast hb
  have hh' : (univ \ B).card * (k+1) ≤ ∑ i, suppSize (u i) := by
    have hu : ∑ _ ∈ univ \ B, (k+1) ≤ ∑ i ∈ univ \ B, suppSize (u i) := by
      apply sum_le_sum
      intro i hi
      apply Nat.succ_le_iff.mpr
      exact lt_of_not_ge fun h =>
        (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,small_iff.mpr h⟩)
    rw [sum_const, smul_eq_mul] at hu
    exact hu.trans (sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _))
  rw [card_sdiff_of_subset (subset_univ B), card_univ] at hh'
  rw [hp.card_eq ha]
  exact le_trans (Nat.mul_le_mul_right _ (show Fintype.card I ≤
    3 * (Fintype.card I - B.card) by omega)) (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hh')

/-- Main reduction from the two global regret inequalities to support.
Keep the actual best response in both regret budgets. -/
theorem from_regret {ε δ : ℝ} (hD : Threat D k b) (hb : b = 10*t)
    (hp : Split p a u) (hq : Split q c v) (hn : Function.Surjective next)
    (horbit : ∀ i j, ∃ l : ℕ, next^[l] i = j)
    (ht : 0 < t) (htL : t*Fintype.card I ≤ 1/32)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hE : ε + δ*Fintype.card I ≤ 17/16*t)
    (hP : 0 < P) (hLP : 1 ≤ Fintype.card I * P) (hP₁ : ∀ i, a i ≤ P) (hP₂ : ∃ i, a i = P)
    (hQ : 0 < Q) (hLQ : 1 ≤ Fintype.card I * Q) (hQ₁ : ∀ i, c i ≤ Q) (hQ₂ : ∃ i, c i = Q)
    (hV : ∀ x, vals (row I D) q x ≤ V) (hV' : ∃ x, vals (row I D) q x = V)
    (hW : ∀ y, vals (col next D) p y ≤ W) (hW' : ∃ y, vals (col next D) p y = W)
    (hr : V - avg p (vals (row I D) q) ≤ ε*V + δ)
    (hs : W - avg q (vals (col next D) p) ≤ ε*W + δ) :
    Fintype.card I * (k+1) ≤ 3 * suppSize p ∧ Fintype.card I * (k+1) ≤ 3 * suppSize q := by
  have hb0 : 0 ≤ b := by linarith only [hb,ht]
  obtain ⟨hV₀,hV₁,hVr⟩ := row_bounds hD hb0 hq hQ₁ hQ₂ hV hV'
  obtain ⟨hW₀,hW₁,hWr⟩ := col_bounds hD hb0 hp hn hP₁ hP₂ hW hW'
  let d := fun i => avg (u i) (vals D (v i))
  let r := fun i => a i/P
  let s := fun i => c i/Q
  let R := fun i => r i * (V/Q - s i * (1-d i))
  let S := fun i => s i * (W/P - (r (next i) + r i*d i))
  let L : ℝ := Fintype.card I
  have hL : 0 ≤ L := by unfold L; positivity
  have hV0 : 0 ≤ V := by linarith only [hV₀,hQ]
  have hW0 := hP.le.trans hW₀
  have hR : (∀ i, 0 ≤ R i) ∧ ∑ i, R i ≤ (ε*(V/Q)+δ*L) * 1 * L := by
    refine budget (V := V/Q) (t := 1) (C := ε*(V/Q)+δ*L) hp (vals (row I D) q)
      (fun i => s i*(1-d i)) hP hQ hLP (by positivity) zero_le_one
      (by rw [mul_div_cancel₀ _ hQ.ne']; exact hV)
      (fun i => by rw [row_mean hq hp.inner]; unfold s d; field_simp) ?_
    rw [mul_div_cancel₀ _ hQ.ne', one_mul, add_mul, mul_assoc ε, div_mul_cancel₀ _ hQ.ne']
    unfold L
    linarith only [hr, mul_le_mul_of_nonneg_left hLQ hδ]
  have hS : (∀ i, 0 ≤ S i) ∧ ∑ i, S i ≤ (ε*(W/P)+δ*L) * 1 * L := by
    refine budget (V := W/P) (t := 1) (C := ε*(W/P)+δ*L) hq (vals (col next D) p)
      (fun i => r (next i) + r i*d i) hQ hP hLQ (by positivity) zero_le_one
      (by rw [mul_div_cancel₀ _ hP.ne']; exact hW)
      (fun i => by rw [col_mean hp hq.inner]; unfold r d; field_simp) ?_
    rw [mul_div_cancel₀ _ hP.ne', one_mul, add_mul, mul_assoc ε, div_mul_cancel₀ _ hP.ne']
    unfold L
    linarith only [hs, mul_le_mul_of_nonneg_left hLP hδ]
  have hloss (z : ℝ) (hz : 2 ≤ z) (hzw : V/Q+W/P ≤ z) :
      ∑ i, (R i + S i) ≤ z * (17/16) * t * L := by
    rw [sum_add_distrib]
    refine (add_le_add hR.2 hS.2).trans ?_
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ hL
    have hz0 : 0 ≤ z := by linarith only [hz]
    change ε + δ*L ≤ 17/16*t at hE
    linarith only [mul_le_mul_of_nonneg_left hzw hε, mul_le_mul_of_nonneg_left hE hz0,
      mul_le_mul_of_nonneg_right hz (mul_nonneg hδ hL)]
  let G := fun i => (bonus k b (u i) + bonus k b (v i))/2
  have hg (i : I) : 0 ≤ G i :=
    div_nonneg (add_nonneg (bonus_nonneg _ hb0 _) (bonus_nonneg _ hb0 _)) (by norm_num)
  have hgain : ∑ i, r i * s i * G i ≤ (∑ i, R i) + (∑ i, S i) := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    unfold R S
    rw [← sub_sub]
    exact gain hP hQ (hp.outer.1 i) (hq.outer.1 i) (hVr i) (hWr i)
  have hrm : ∃ i, r i = 1 := by obtain ⟨i,hi⟩ := hP₂; exact ⟨i, by simp [r,hi,hP.ne']⟩
  have hcol (i : I) : r (next i) + r i/2 ≤ W/P := by
    unfold r
    field_simp
    linarith only [hWr i, mul_nonneg (hp.outer.1 i) (bonus_nonneg k hb0 (u i))]
  have hvw : V/Q + W/P ≤ 3 := by
    linarith only [(div_le_one hQ).mpr hV₁, (div_le_iff₀ hP).mpr hW₁]
  obtain ⟨hall,hg'⟩ := cycle next horbit r s (fun i => R i + S i) G
    (V := V/Q) (W := W/P)
    (fun i => (div_le_one hP).mpr (hP₁ i)) (fun i => div_nonneg (hq.outer.1 i) hQ.le)
    (fun i => (div_le_one hQ).mpr (hQ₁ i)) hrm hn
    ((le_div_iff₀ hQ).mpr hV₀) ((one_le_div hP).mpr hW₀) hvw hcol
    (fun i => by unfold R S; ring) (fun i => add_nonneg (hR.1 i) (hS.1 i))
    hloss htL hg (by rw [sum_add_distrib]; exact hgain)
  constructor
  · have ha (i : I) : 0 < a i := by
      simpa using (lt_div_iff₀ hP).mp (hall i).1
    apply dense hp ha G ht hg hg'
    intro i hi
    have he : bonus k b (u i) = b := by simp [bonus,hi]
    unfold G
    linarith only [he,hb,bonus_nonneg k hb0 (v i)]
  · have hc (i : I) : 0 < c i := by
      simpa using (lt_div_iff₀ hQ).mp (hall i).2
    apply dense hq hc G ht hg hg'
    intro i hi
    have he : bonus k b (v i) = b := by simp [bonus,hi]
    unfold G
    linarith only [he,hb,bonus_nonneg k hb0 (u i)]

end Lemmata.RelativeNash.Binary

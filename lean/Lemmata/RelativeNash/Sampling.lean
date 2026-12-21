module

public import Lemmata.RelativeNash.Core
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! A finite-potential proof of the logarithmic support bound.
We choose samples by conditional expectation. No probability-space or
concentration theorem is assumed. The counts in the result are natural numbers. -/

noncomputable section

namespace Lemmata.RelativeNash
open Finset Real

variable {I J : Type} [Fintype I] [Fintype J]

lemma avg_const {p : I → ℝ} (hp : p ∈ distSet I) (a : ℝ) :
    avg p (fun _ => a) = a := by
  simp [avg, ← sum_mul, hp.2]

lemma avg_le_of_le {p u : I → ℝ} (hp : p ∈ distSet I) {a : ℝ}
    (hu : ∀ i, 0 < p i → u i ≤ a) : avg p u ≤ a := by
  calc
    _ ≤ avg p (fun _ => a) := by
      apply Finset.sum_le_sum
      intro i _
      rcases (hp.1 i).eq_or_lt with h | h
      · simp [← h]
      exact mul_le_mul_of_nonneg_left (hu i h) h.le
    _ = _ := avg_const hp a

lemma le_avg_of_le {p u : I → ℝ} (hp : p ∈ distSet I) {a : ℝ}
    (hu : ∀ i, 0 < p i → a ≤ u i) : a ≤ avg p u := by
  calc
    _ = avg p (fun _ => a) := (avg_const hp a).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rcases (hp.1 i).eq_or_lt with h | h
      · simp [← h]
      exact mul_le_mul_of_nonneg_left (hu i h) h.le

lemma choose_in_support {p : I → ℝ} (hp : p ∈ distSet I)
    (u : I → ℝ) : ∃ i, 0 < p i ∧ u i ≤ avg p u := by
  by_contra! h
  have hn : ∃ i, 0 < p i := by
    by_contra! neg
    have hh : ∀ i, p i = 0 := fun i => le_antisymm (neg i) (hp.1 i)
    simpa [hh] using hp.2
  obtain ⟨i, hi⟩ := hn
  have bad : avg p (fun _ => avg p u) < avg p u := by
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, mem_univ _, ?_⟩
    · rcases (hp.1 j).eq_or_lt with hj | hj
      · simp [← hj]
      exact mul_le_mul_of_nonneg_left (h j hj).le hj.le
    exact mul_lt_mul_of_pos_left (h i hi) hi
  rw [avg_const hp] at bad
  exact lt_irrefl _ bad

/-- Each action with positive weight in an exact best response is optimal. -/
lemma reply_eq {p u : I → ℝ} (hp : p ∈ replies u) {i : I} (hi : 0 < p i) :
    u i = avg p u := by
  refine le_antisymm (hp.2 i) (le_of_not_gt fun h => ?_)
  have bad : avg p u < avg p (fun _ => avg p u) := by
    exact Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hp.2 j) (hp.1.1 j))
      ⟨i, mem_univ _, mul_lt_mul_of_pos_left h hi⟩
  rw [avg_const hp.1] at bad
  exact lt_irrefl _ bad

/-- Moment bound exploiting 0 ≤ f ≤ 1 and hence f² ≤ f. -/
lemma moment {q f : J → ℝ} (hq : q ∈ distSet J)
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) {u : ℝ} (hu : |u| ≤ 1) :
    avg q (fun j => exp (u * f j - (u + u ^ 2) * avg q f)) ≤ 1 := by
  have point (j : J) : exp (u * f j) ≤ 1 + (u + u ^ 2) * f j := by
    obtain ⟨hl, hh⟩ := hf j
    have hb : |u * f j| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hl]
      exact (mul_le_mul_of_nonneg_right hu hl).trans (by simpa using hh)
    have h := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le hb)
    have hsq := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh hl) (sq_nonneg u)
    linarith only [h, hsq]
  have hsum : avg q (fun j => exp (u * f j)) ≤ exp ((u + u ^ 2) * avg q f) := by
    calc
      _ ≤ avg q (fun j => 1 + (u + u ^ 2) * f j) :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (point j) (hq.1 j)
      _ = (u + u ^ 2) * avg q f + 1 := by
        unfold avg
        simp only [mul_add, mul_one, sum_add_distrib, hq.2, Finset.mul_sum]
        rw [add_comm]
        congr 1
        exact sum_congr rfl fun j _ => by ring
      _ ≤ _ := Real.add_one_le_exp _
  simp only [avg, exp_sub, ← mul_div_assoc, ← Finset.sum_div]
  exact (div_le_one (Real.exp_pos _)).mpr hsum

def weight (w : J → ℕ) (u : J → ℝ) : ℝ := ∑ j, (w j : ℝ) * u j

def potential (cost : I → J → ℝ) (w : J → ℕ) : ℝ :=
  ∑ i, exp (weight w (cost i))

/-- The expected new potential is at most the old potential. -/
lemma step_avg {q : J → ℝ} (cost : I → J → ℝ)
    (hc : ∀ i, avg q (fun j => exp (cost i j)) ≤ 1) (w : J → ℕ) :
    avg q (fun j => ∑ i, exp (weight w (cost i) + cost i j)) ≤ potential cost w := by
  simp only [avg, Finset.mul_sum, Real.exp_add, potential]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ = exp (weight w (cost i)) * avg q (fun j => exp (cost i j)) := by
      rw [avg, Finset.mul_sum]
      exact sum_congr rfl fun j _ => by ring
    _ ≤ _ := mul_le_of_le_one_right (Real.exp_pos _).le (hc i)

theorem trials {q : J → ℝ} (hq : q ∈ distSet J) (cost : I → J → ℝ)
    (hc : ∀ i, avg q (fun j => exp (cost i j)) ≤ 1) (k : ℕ) :
    ∃ (w : J → ℕ) (s : Finset J), (∑ j, w j) = k ∧ s.card ≤ k ∧
      (∀ j, 0 < w j → j ∈ s ∧ 0 < q j) ∧ potential cost w ≤ Fintype.card I := by
  classical
  induction k with
  | zero =>
    exact ⟨fun _ => 0, ∅, by simp, by simp, by simp, by simp [potential, weight]⟩
  | succ k ih =>
    obtain ⟨w, s, hsum, hcard, hsupport, hpot⟩ := ih
    obtain ⟨j, hj, hj'⟩ := choose_in_support hq
      (fun j => ∑ i, exp (weight w (cost i) + cost i j))
    let w' := fun l => w l + if j = l then 1 else 0
    refine ⟨w', insert j s, by simp [w', sum_add_distrib, hsum],
      (card_insert_le _ _).trans (Nat.add_le_add_right hcard 1), ?_, ?_⟩
    · intro l hl
      by_cases he : j = l
      · subst l
        exact ⟨mem_insert_self _ _, hj⟩
      obtain ⟨hl', hq'⟩ := hsupport l (by simpa [w', he] using hl)
      exact ⟨mem_insert_of_mem hl', hq'⟩
    · have hstep (i : I) : weight w' (cost i) = weight w (cost i) + cost i j := by
        simp [weight, w', add_mul, sum_add_distrib, ite_mul]
      simp only [potential, hstep]
      exact hj'.trans ((step_avg cost hc w).trans hpot)


def frequency (w : J → ℕ) (k : ℕ) : J → ℝ :=
  fun j => (w j : ℝ) / k

lemma frequency_dist {w : J → ℕ} {k : ℕ} (hk : 0 < k) (hw : ∑ j, w j = k) :
    frequency w k ∈ distSet J := by
  refine ⟨fun j => by unfold frequency; positivity, ?_⟩
  simp only [frequency, ← Finset.sum_div, ← Nat.cast_sum, hw]
  exact div_self (by positivity)

lemma weight_avg {w : J → ℕ} {k : ℕ} (hk : 0 < k) (f : J → ℝ) :
    weight w f = (k : ℝ) * avg (frequency w k) f := by
  rw [avg, mul_sum, weight]
  apply Finset.sum_congr rfl
  intro j _
  unfold frequency
  rw [← mul_assoc, mul_div_cancel₀ _ (by positivity : (k : ℝ) ≠ 0)]

def costAt (q f : J → ℝ) (u : ℝ) : J → ℝ :=
  fun j => u * f j - (u + u ^ 2) * avg q f

lemma weight_costAt {w : J → ℕ} {k : ℕ} (hk : 0 < k) (hw : ∑ j, w j = k)
    (q f : J → ℝ) (u : ℝ) :
    weight w (costAt q f u) =
    (k : ℝ) * (u * avg (frequency w k) f - (u + u ^ 2) * avg q f) := by
  rw [weight_avg hk]
  congr 1
  unfold costAt
  simp only [avg, mul_sub, sum_sub_distrib]
  rw [← sum_mul, (frequency_dist hk hw).2, one_mul]
  congr 1
  rw [Finset.mul_sum]
  exact sum_congr rfl fun j _ => by ring

/-- Uniform two-sided concentration at the scale set by the largest payoff. -/
theorem concentrate_at_scale [Nonempty I] {F : I → J → ℝ}
    (hF : ∀ i j, 0 ≤ F i j ∧ F i j ≤ 1) {q : J → ℝ} (hq : q ∈ distSet J)
    {t V : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hV : ∀ i, vals F q i ≤ V)
    {k : ℕ} (hk : 0 < k)
    (hk' : Real.log (2 * Fintype.card I) ≤ (k : ℝ) * t ^ 2 * V / 16) :
    ∃ (w : J → ℕ) (s : Finset J), (∑ j, w j) = k ∧ s.card ≤ k ∧
       (∀ j, 0 < w j → j ∈ s ∧ 0 < q j) ∧
       ∀ i, |vals F (frequency w k) i - vals F q i| ≤ t / 2 * V := by
  classical
  let u := t / 4
  have hu : 0 < u := by unfold u; positivity
  let dir : Bool → ℝ := fun b => if b then u else -u
  let costs : I × Bool → J → ℝ := fun ib => costAt q (F ib.1) (dir ib.2)
  have hc : ∀ ib, avg q (fun j => exp (costs ib j)) ≤ 1 := by
    intro ib
    apply moment hq (hF ib.1)
    unfold dir
    split <;> simp only [abs_neg, abs_of_pos hu] <;> unfold u <;> linarith
  obtain ⟨w, s, hw, hs, hs', hpot⟩ := trials hq costs hc k
  refine ⟨w, s, hw, hs, hs', ?_⟩
  intro i
  have one (b : Bool) : (k : ℝ) *
      (dir b * vals F (frequency w k) i - (dir b + dir b ^ 2) * vals F q i)
      ≤ (k : ℝ) * u ^ 2 * V := by
    change (k : ℝ) * (dir b * avg (frequency w k) (F i) -
      (dir b + dir b ^ 2) * avg q (F i)) ≤ _
    rw [← weight_costAt hk hw]
    have hi : exp (weight w (costs (i,b))) ≤ potential costs w :=
      Finset.single_le_sum (fun j _ => (exp_pos (weight w (costs j))).le) (mem_univ _)
    have hcard : (Fintype.card (I × Bool) : ℝ) = 2 * Fintype.card I := by
      simp [mul_comm]
    have hb := hi.trans hpot
    rw [hcard] at hb
    have hc' : weight w (costs (i,b)) ≤ Real.log (2 * Fintype.card I) := by
      rw [← Real.log_exp (weight w (costs (i,b)))]
      exact Real.log_le_log (Real.exp_pos _) hb
    refine hc'.trans (hk'.trans ?_)
    unfold u
    exact le_of_eq (by ring)
  have plus := one true
  have minus := one false
  simp only [dir, ite_true, Bool.false_eq_true, ite_false] at plus minus
  have pts := mul_le_mul_of_nonneg_left (hV i) (by positivity : 0 ≤ (k : ℝ) * u ^ 2)
  have ht4 : t = 4 * u := by unfold u; ring
  rw [ht4]
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_left _ (by positivity : 0 < (k : ℝ) * u)
    linarith only [minus, pts]
  · apply le_of_mul_le_mul_left _ (by positivity : 0 < (k : ℝ) * u)
    linarith only [plus, pts]

/-- Useful specialization when the value is at least the reservation weight. -/
theorem concentrate [Nonempty I] {F : I → J → ℝ}
    (hF : ∀ i j, 0 ≤ F i j ∧ F i j ≤ 1) {q : J → ℝ} (hq : q ∈ distSet J)
    {t V : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hV : ∀ i, vals F q i ≤ V) (htV : t ≤ V)
    {k : ℕ} (hk : 0 < k)
    (hk' : Real.log (2 * Fintype.card I) ≤ (k : ℝ) * t ^ 3 / 16) :
    ∃ (w : J → ℕ) (s : Finset J), (∑ j, w j) = k ∧ s.card ≤ k ∧
       (∀ j, 0 < w j → j ∈ s ∧ 0 < q j) ∧
       ∀ i, |vals F (frequency w k) i - vals F q i| ≤ t / 2 * V := by
  apply concentrate_at_scale hF hq ht ht1 hV hk
  linarith only [hk', mul_le_mul_of_nonneg_left htV (by positivity : 0 ≤ (k : ℝ) * t ^ 2)]

/-- Even a zero matrix can be written as zero times a game of maximum one. -/
theorem normalize_nonnegative [Nonempty I] [Nonempty J] {A : I → J → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) :
    ∃ (F : I → J → ℝ) (i : I) (j : J) (c : ℝ), 0 ≤ c ∧
      (∀ a b, A a b = c * F a b) ∧ (∀ a b, 0 ≤ F a b ∧ F a b ≤ 1) ∧ F i j = 1 := by
  classical
  obtain ⟨⟨i,j⟩, _, hm⟩ := Finset.exists_max_image Finset.univ
    (fun ij : I × J => A ij.1 ij.2) Finset.univ_nonempty
  have hh (a b) : A a b ≤ A i j := hm (a,b) (mem_univ _)
  rcases (hA i j).eq_or_lt with h | h
  · refine ⟨fun _ _ => 1, i, j, 0, le_rfl, ?_, by simp, rfl⟩
    intro a b
    simpa using (le_antisymm ((hh a b).trans (ge_of_eq h)) (hA a b))
  · refine ⟨fun a b => A a b / A i j, i, j, A i j, h.le, ?_, ?_, div_self h.ne'⟩
    · intro a b
      exact (mul_div_cancel₀ _ h.ne').symm
    · exact fun a b => ⟨div_nonneg (hA a b) h.le, (div_le_one h).mpr (hh a b)⟩

lemma good_scale {A F : I → J → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i j, A i j = c * F i j) {p : I → ℝ} {q : J → ℝ} {ε : ℝ}
    (hg : Good ε F p q) : Good ε A p q := by
  intro i
  have hvals (i : I) : vals A q i = c * vals F q i := by
    unfold vals avg
    rw [Finset.mul_sum]
    exact sum_congr rfl fun j _ => by rw [h]; ring
  have havg : avg p (vals A q) = c * avg p (vals F q) := by
    rw [avg, avg, Finset.mul_sum]
    exact sum_congr rfl fun j _ => by rw [hvals]; ring
  rw [havg, hvals, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hg i) hc

omit [Fintype I] in
lemma transformed_unit {A : I → J → ℝ} (hA : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) {b : J → ℝ} (hb : b ∈ distSet J)
    (i : I) (j : J) : 0 ≤ transformed A t b i j ∧ transformed A t b i j ≤ 1 := by
  have hl : 0 ≤ avg b (A i) := le_avg_of_le hb fun l _ => (hA i l).1
  have hh : avg b (A i) ≤ 1 := avg_le_of_le hb fun l _ => (hA i l).2
  unfold transformed
  constructor
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (hA i j).1) (mul_nonneg ht hl)
  · linarith only [mul_le_mul_of_nonneg_left (hA i j).2 (sub_nonneg.mpr ht1),
      mul_le_mul_of_nonneg_left hh ht]

lemma free_value_lower {A : I → J → ℝ} (hA : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) {i : I} {b q : J → ℝ} (hb : 1 ≤ avg b (A i))
    (hq : q ∈ distSet J) {p : I → ℝ} (hp : p ∈ replies (vals (transformed A t b) q)) :
    t ≤ avg p (vals (transformed A t b) q) := by
  refine le_trans ?_ (hp.2 i)
  apply le_avg_of_le hq
  intro j _
  unfold transformed
  exact le_add_of_nonneg_of_le (mul_nonneg (sub_nonneg.mpr ht1) (hA i j).1)
    (by simpa using mul_le_mul_of_nonneg_left hb ht)

lemma good_sample {A : I → J → ℝ} (hA : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (ht2 : 2 * t ≤ 1)
    {p a p' : I → ℝ} {q b q' : J → ℝ}
    (ha : a ∈ distSet I) (hb : b ∈ distSet J) (hq : q ∈ distSet J)
    (hp : p ∈ replies (vals (transformed A t b) q))
    (hp' : p' ∈ distSet I) (hq' : q' ∈ distSet J)
    (hs : ∀ i, 0 < p' i → 0 < p i)
    (hclose : ∀ i, |vals (transformed A t b) q' i - vals (transformed A t b) q i| ≤
      t / 2 * avg p (vals (transformed A t b) q)) :
    Good (2*t) A (mix t p' a) (mix t q' b) := by
  let F := transformed A t b
  let V := avg p (vals F q)
  have ht1 : t ≤ 1 := by linarith
  have hs' (i : I) (hi : 0 < p' i) : V - t / 2 * V ≤ vals F q' i := by
    have hc : -(t / 2 * V) ≤ vals F q' i - vals F q i := (abs_le.mp (hclose i)).1
    have he : vals F q i = V := reply_eq hp (hs i hi)
    linarith only [hc, he]
  have low : V - t / 2 * V ≤ avg p' (vals F q') := le_avg_of_le hp' hs'
  have nonneg : 0 ≤ avg a (vals F q') :=
    payoff_nonnegative (fun i j => (transformed_unit hA ht ht1 hb i j).1) ha hq'
  intro i
  have high : vals F q' i ≤ V + t / 2 * V := by
    have hc : vals F q' i - vals F q i ≤ t / 2 * V := (abs_le.mp (hclose i)).2
    have he : vals F q i ≤ V := hp.2 i
    linarith only [hc, he]
  have hv : 0 ≤ V := payoff_nonnegative
    (fun i j => (transformed_unit hA ht ht1 hb i j).1) hp.1 hq
  rw [← vals_transformed A t b hq']
  change (1 - 2*t) * vals F q' i ≤ avg ((1-t) • p' + t • a) (vals F q')
  rw [avg_mix]
  linarith only [mul_le_mul_of_nonneg_left low (sub_nonneg.mpr ht1),
    mul_le_mul_of_nonneg_left high (sub_nonneg.mpr ht2), mul_nonneg ht nonneg,
    mul_nonneg (sq_nonneg t) hv]

/-- A distribution is obtained by adding weight t on a single action to
the rescaled empirical distribution of k samples. One extra action suffices. -/
def Short [DecidableEq I] (t : ℝ) (k : ℕ) (x : I → ℝ) : Prop :=
  (∃ (i : I) (w : I → ℕ), (∑ j, w j) = k ∧
     x = mix t (frequency w k) (fun j => if i = j then 1 else 0)) ∧
  ∃ S : Finset I, S.card ≤ k + 1 ∧ ∀ i, 0 < x i → i ∈ S

lemma short_mix [DecidableEq I] (i : I) {t : ℝ} {w : I → ℕ} {k : ℕ}
    (hw : ∑ j, w j = k) {s : Finset I} (hs : s.card ≤ k)
    (hs' : ∀ j, 0 < w j → j ∈ s) :
    Short t k (mix t (frequency w k) (fun j => if i = j then 1 else 0)) := by
  refine ⟨⟨i, w, hw, rfl⟩, insert i s, (card_insert_le _ _).trans
    (Nat.add_le_add_right hs 1), ?_⟩
  intro j hj
  by_cases h : i = j
  · subst j
    exact mem_insert_self _ _
  apply mem_insert_of_mem
  apply hs'
  by_contra! hzero
  simp [mix, frequency, h, Nat.eq_zero_of_le_zero hzero] at hj

omit [Fintype I] in
lemma positive_frequency {w : I → ℕ} {k : ℕ} {i : I}
    (hi : 0 < frequency w k i) : 0 < w i := by
  by_contra! h
  simp [frequency, Nat.eq_zero_of_le_zero h] at hi

omit [Fintype I] [Fintype J] in
lemma normalized_floor {A F : I → J → ℝ} {c f : ℝ} {i : I} {j : J}
    (hA : ∀ a b, f ≤ A a b ∧ A a b ≤ 1) (hsc : ∀ a b, A a b = c * F a b)
    (hF : ∀ a b, 0 ≤ F a b ∧ F a b ≤ 1) (hm : F i j = 1) (a : I) (b : J) :
    f ≤ F a b := by
  have hc : c ≤ 1 := by simpa [hsc, hm] using (hA i j).2
  exact (hA a b).1.trans ((hsc a b).le.trans (mul_le_of_le_one_left (hF a b).1 hc))

lemma sample_budget [Nonempty I] {F : I → J → ℝ}
    (hF : ∀ i j, 0 ≤ F i j ∧ F i j ≤ 1)
    {f : ℝ} (hmin : ∀ i j, f ≤ F i j)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    {b q : J → ℝ} (hb : b ∈ distSet J) (hq : q ∈ distSet J)
    {i : I} (hlo : 1 ≤ avg b (F i))
    {p : I → ℝ} (hp : p ∈ replies (vals (transformed F t b) q))
    {k : ℕ} (hki : Real.log (2 * Fintype.card I) ≤ (k : ℝ) * t ^ 2 * max t f / 16) :
    Real.log (2 * Fintype.card I) ≤
      (k : ℝ) * t ^ 2 * avg p (vals (transformed F t b) q) / 16 := by
  have h1 := free_value_lower hF ht ht1 hlo hq hp
  have h2 : f ≤ avg p (vals (transformed F t b) q) := by
    refine le_trans ?_ (hp.2 i)
    rw [vals_transformed _ _ _ hq]
    exact le_avg_of_le (mix_dist ht ht1 hq hb) (fun j _ => hmin i j)
  exact hki.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (max_le h1 h2) (by positivity)) (by norm_num))

/-- The factor 1/V in the sample size can exploit a payoff floor as
well as the value forced by the reserved action. -/
theorem floor_support [Nonempty I] [Nonempty J] [DecidableEq I] [DecidableEq J]
    {A : I → J → ℝ} {B : J → I → ℝ} {f : ℝ} (hf : 0 ≤ f)
    (hAF : ∀ i j, f ≤ A i j ∧ A i j ≤ 1) (hBF : ∀ j i, f ≤ B j i ∧ B j i ≤ 1)
    {t : ℝ} (ht : 0 < t) (ht2 : 2*t ≤ 1) {k : ℕ} (hk : 0 < k)
    (hki : Real.log (2 * Fintype.card I) ≤ (k : ℝ) * t ^ 2 * max t f / 16)
    (hkj : Real.log (2 * Fintype.card J) ≤ (k : ℝ) * t ^ 2 * max t f / 16) :
    ∃ x y, RelativeANE (2*t) A B x y ∧ Short t k x ∧ Short t k y := by
  have hA (i j) := hf.trans (hAF i j).1
  have hB (j i) := hf.trans (hBF j i).1
  obtain ⟨F, iA, jA, cA, hcA, hscA, hF, hmaxA⟩ := normalize_nonnegative hA
  obtain ⟨G, jB, iB, cB, hcB, hscB, hG, hmaxB⟩ := normalize_nonnegative hB
  let a := fun i => if iB = i then (1 : ℝ) else 0
  let b := fun j => if jA = j then (1 : ℝ) else 0
  have ha : a ∈ distSet I := point_mem iB
  have hb : b ∈ distSet J := point_mem jA
  have ht1 : t ≤ 1 := by linarith
  have hloF := normalized_floor hAF hscA hF hmaxA
  have hloG := normalized_floor hBF hscB hG hmaxB
  obtain ⟨p, q, hp, hq⟩ := nash (transformed F t b) (transformed G t a)
  have hloA : 1 ≤ avg b (F iA) := by simp [avg, b, ite_mul, hmaxA]
  have hloB : 1 ≤ avg a (G jB) := by simp [avg, a, ite_mul, hmaxB]
  obtain ⟨wq, sq, hwq, hsq, hsubq, hcloseA⟩ := concentrate_at_scale
    (transformed_unit hF ht.le ht1 hb) hq.1 ht ht1 hp.2 hk
    (sample_budget hF hloF ht.le ht1 hb hq.1 hloA hp hki)
  obtain ⟨wp, sp, hwp, hsp, hsubp, hcloseB⟩ := concentrate_at_scale
    (transformed_unit hG ht.le ht1 ha) hp.1 ht ht1 hq.2 hk
    (sample_budget hG hloG ht.le ht1 ha hp.1 hloB hq hkj)
  have hp' := frequency_dist hk hwp
  have hq' := frequency_dist hk hwq
  have hga := good_sample hF ht.le ht2 ha hb hq.1 hp hp' hq'
    (fun i hi => (hsubp i (positive_frequency hi)).2) hcloseA
  have hgb := good_sample hG ht.le ht2 hb ha hp.1 hq hq' hp'
    (fun j hj => (hsubq j (positive_frequency hj)).2) hcloseB
  exact ⟨_, _, ⟨mix_dist ht.le ht1 hp' ha, mix_dist ht.le ht1 hq' hb,
    good_scale hcA hscA hga, good_scale hcB hscB hgb⟩,
    short_mix iB hwp hsp (fun i hi => (hsubp i hi).1),
    short_mix jA hwq hsq (fun j hj => (hsubq j hj).1)⟩

/-- For any finite nonnegative matrices, k ≥ 128 ε^(-3) log(2 max(m,n))
suffices for a relative ε-ANE with at most k+1 actions on each side.
Both the empirical counts and the support bounds are in the conclusion. -/
theorem logarithmic_support [Nonempty I] [Nonempty J] [DecidableEq I] [DecidableEq J]
    {A : I → J → ℝ} {B : J → I → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ j i, 0 ≤ B j i)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {k : ℕ} (hk : 0 < k)
    (hki : Real.log (2 * Fintype.card I) ≤ (k : ℝ) * ε ^ 3 / 128)
    (hkj : Real.log (2 * Fintype.card J) ≤ (k : ℝ) * ε ^ 3 / 128) :
    ∃ x y, RelativeANE ε A B x y ∧ Short (ε/2) k x ∧ Short (ε/2) k y := by
  obtain ⟨F, _, _, cA, hcA, hscA, hF, _⟩ := normalize_nonnegative hA
  obtain ⟨G, _, _, cB, hcB, hscB, hG, _⟩ := normalize_nonnegative hB
  have ht : 0 < ε/2 := by positivity
  have hte : 2*(ε/2) = ε := by ring
  obtain ⟨x, y, h, hx, hy⟩ := floor_support (le_refl (0:ℝ)) hF hG ht
    (hte.le.trans hε1) hk
    (by rw [max_eq_left ht.le]; linarith only [hki])
    (by rw [max_eq_left ht.le]; linarith only [hkj])
  rw [hte] at h
  exact ⟨x, y, ⟨h.1, h.2.1, good_scale hcA hscA h.2.2.1,
    good_scale hcB hscB h.2.2.2⟩, hx, hy⟩

end Lemmata.RelativeNash

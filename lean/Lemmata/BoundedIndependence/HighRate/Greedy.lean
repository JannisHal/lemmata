module

public import Lemmata.BoundedIndependence.HighRate.Inner
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! The deterministic construction of the inner codes of Appendix D (Lemma D.8), by the method
of conditional expectations. Words are added one at a time and their letters chosen one at a
time. For a partial word `u` with `i` chosen letters and the previous words `z`, the potential is
`∑_z 4^{a_i(u,z)} (Q+3)^{L-i}`, where `a_i` counts agreements among the first `i` positions; it
is `Q^{L-i}` times the expected value of `∑_z 4^{agree(u,z)}` over uniform completions. Summed
over the next letter it does not change, so the first letter of minimum potential decreases it by
a factor `Q`. When `n (Q+3)^L < Q^L 4^h`, every new word agrees with every previous word in fewer
than `h` positions. The construction is a definite function of the parameters; its running time
is argued on paper. -/
noncomputable section
open Finset
set_option linter.unusedSectionVars false
namespace HighRate
namespace Greedy

variable {L Q : ℕ}

/-- The first letter at which `f` is smallest (ties go to the earlier letter). -/
def firstMin (hQ : 0 < Q) (f : Fin Q → ℕ) : Fin Q :=
  (List.finRange Q).foldl (fun best c => if f c < f best then c else best) ⟨0, hQ⟩

lemma foldl_min (f : Fin Q → ℕ) (l : List (Fin Q)) (b : Fin Q) :
    f (l.foldl (fun best c => if f c < f best then c else best) b) ≤ f b ∧
    ∀ c ∈ l, f (l.foldl (fun best c => if f c < f best then c else best) b) ≤ f c := by
  induction l generalizing b with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    split_ifs with hx
    · obtain ⟨h1, h2⟩ := ih x
      exact ⟨h1.trans hx.le, h1, h2⟩
    · obtain ⟨h1, h2⟩ := ih b
      exact ⟨h1, h1.trans (not_lt.mp hx), h2⟩

lemma firstMin_le (hQ : 0 < Q) (f : Fin Q → ℕ) (c : Fin Q) : f (firstMin hQ f) ≤ f c :=
  (foldl_min f _ _).2 c (List.mem_finRange c)

/-- Agreements of `u` and `z` among the first `i` positions. -/
def pre (i : ℕ) (u z : Fin L → Fin Q) : ℕ := (univ.filter fun j : Fin L => j.val < i ∧ u j = z j).card

/-- The potential of a partial word with `i` chosen letters. -/
def pot (prev : List (Fin L → Fin Q)) (i : ℕ) (u : Fin L → Fin Q) : ℕ :=
  (prev.map fun z => 4 ^ pre i u z * (Q + 3) ^ (L - i)).sum

lemma pre_zero (u z : Fin L → Fin Q) : pre 0 u z = 0 := by simp [pre]

lemma pre_full (u z : Fin L → Fin Q) : pre L u z = agree u z := by
  unfold pre agree; congr 1; ext j; simp

lemma pre_update {i : ℕ} (hi : i < L) (u z : Fin L → Fin Q) (c : Fin Q) :
    pre (i + 1) (Function.update u ⟨i, hi⟩ c) z = pre i u z + if c = z ⟨i, hi⟩ then 1 else 0 := by
  unfold pre
  have hsplit : (univ.filter fun j : Fin L => j.val < i + 1 ∧ Function.update u ⟨i, hi⟩ c j = z j) =
      (univ.filter fun j : Fin L => j.val < i ∧ u j = z j) ∪
        (if c = z ⟨i, hi⟩ then {⟨i, hi⟩} else ∅) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_union]
    by_cases hj : j = ⟨i, hi⟩
    · subst hj
      split_ifs with hc <;> simp [hc]
    · have hji : j.val ≠ i := fun h => hj (Fin.ext h)
      rw [Function.update_of_ne hj]
      split_ifs <;> simp [mem_singleton, hj] <;> omega
  rw [hsplit]
  split_ifs with hc
  · rw [card_union_of_disjoint]
    · simp
    · rw [disjoint_singleton_right]; simp
  · simp

/-- Summed over the next letter, the potential does not change. -/
lemma sum_pot (prev : List (Fin L → Fin Q)) {i : ℕ} (hi : i < L) (u : Fin L → Fin Q) :
    ∑ c : Fin Q, pot prev (i + 1) (Function.update u ⟨i, hi⟩ c) = pot prev i u := by
  unfold pot
  have hL : L - i = (L - (i + 1)) + 1 := by omega
  induction prev with
  | nil => simp
  | cons z prev ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [sum_add_distrib, ih]
    congr 1
    simp_rw [pre_update hi u z]
    have hcount : (univ.filter fun c : Fin Q => c = z ⟨i, hi⟩).card = 1 := by
      rw [filter_eq' univ (z ⟨i, hi⟩)]; simp
    have hsum : ∑ c : Fin Q, (4 : ℕ) ^ (pre i u z + if c = z ⟨i, hi⟩ then 1 else 0) =
        4 ^ pre i u z * (Q + 3) := by
      have : ∀ c : Fin Q, (4 : ℕ) ^ (pre i u z + if c = z ⟨i, hi⟩ then 1 else 0) =
          4 ^ pre i u z + (if c = z ⟨i, hi⟩ then 3 * 4 ^ pre i u z else 0) := by
        intro c; split_ifs <;> ring
      rw [sum_congr rfl fun c _ => this c, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
        ← sum_filter, sum_const, hcount]
      simp only [smul_eq_mul]; ring
    rw [← sum_mul, hsum, hL, pow_succ]; ring

/-- The partial word after `i` greedy steps. -/
def build (prev : List (Fin L → Fin Q)) (hQ : 0 < Q) : ℕ → (Fin L → Fin Q)
  | 0 => fun _ => ⟨0, hQ⟩
  | i + 1 =>
    let u := build prev hQ i
    if hi : i < L then
      Function.update u ⟨i, hi⟩ (firstMin hQ fun c => pot prev (i + 1) (Function.update u ⟨i, hi⟩ c))
    else u

/-- Each greedy step decreases the potential by a factor `Q`. -/
lemma step_pot (prev : List (Fin L → Fin Q)) (hQ : 0 < Q) {i : ℕ} (hi : i < L) :
    Q * pot prev (i + 1) (build prev hQ (i + 1)) ≤ pot prev i (build prev hQ i) := by
  set u := build prev hQ i
  have hb : build prev hQ (i + 1) = Function.update u ⟨i, hi⟩
      (firstMin hQ fun c => pot prev (i + 1) (Function.update u ⟨i, hi⟩ c)) := by
    simp only [build]
    split_ifs
    rfl
  rw [hb, ← sum_pot prev hi u]
  calc Q * pot prev (i + 1) (Function.update u ⟨i, hi⟩
        (firstMin hQ fun c => pot prev (i + 1) (Function.update u ⟨i, hi⟩ c)))
      = ∑ _c : Fin Q, pot prev (i + 1) (Function.update u ⟨i, hi⟩
          (firstMin hQ fun c => pot prev (i + 1) (Function.update u ⟨i, hi⟩ c))) := by
        simp
    _ ≤ ∑ c : Fin Q, pot prev (i + 1) (Function.update u ⟨i, hi⟩ c) :=
        sum_le_sum fun c _ => firstMin_le hQ (fun c => pot prev (i + 1) (Function.update u ⟨i, hi⟩ c)) c

lemma build_pot (prev : List (Fin L → Fin Q)) (hQ : 0 < Q) :
    ∀ i ≤ L, Q ^ i * pot prev i (build prev hQ i) ≤ prev.length * (Q + 3) ^ L := by
  intro i
  induction i with
  | zero =>
    intro _
    simp only [pow_zero, one_mul, pot, pre_zero, pow_zero, one_mul, Nat.sub_zero]
    induction prev with
    | nil => simp
    | cons z prev ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      calc (Q + 3) ^ L + (prev.map fun _ => (Q + 3) ^ L).sum
          ≤ (Q + 3) ^ L + prev.length * (Q + 3) ^ L := Nat.add_le_add_left ih _
        _ = (prev.length + 1) * (Q + 3) ^ L := by ring
  | succ i ih =>
    intro hi
    have h1 := step_pot prev hQ (i := i) (by omega)
    have h2 := ih (by omega)
    calc Q ^ (i + 1) * pot prev (i + 1) (build prev hQ (i + 1))
        = Q ^ i * (Q * pot prev (i + 1) (build prev hQ (i + 1))) := by ring
      _ ≤ Q ^ i * pot prev i (build prev hQ i) := Nat.mul_le_mul_left _ h1
      _ ≤ _ := h2

/-- The next word: `L` greedy steps. -/
def next (prev : List (Fin L → Fin Q)) (hQ : 0 < Q) : Fin L → Fin Q := build prev hQ L

/-- The new word is far from every previous word. -/
lemma next_far (prev : List (Fin L → Fin Q)) (hQ : 0 < Q) {h : ℕ}
    (hcond : prev.length * (Q + 3) ^ L < Q ^ L * 4 ^ h) :
    ∀ z ∈ prev, agree (next prev hQ) z < h := by
  intro z hz
  have hb := build_pot prev hQ L le_rfl
  have hle : 4 ^ agree (next prev hQ) z ≤ pot prev L (build prev hQ L) := by
    unfold pot
    rw [← pre_full]
    simp only [Nat.sub_self, pow_zero, mul_one]
    exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨z, hz, rfl⟩)
  have hlt : Q ^ L * 4 ^ agree (next prev hQ) z < Q ^ L * 4 ^ h :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ hle |>.trans hb) hcond
  have := lt_of_mul_lt_mul_left hlt (Nat.zero_le _)
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp this

/-- The first `n` greedy words. -/
def words (hQ : 0 < Q) : ℕ → List (Fin L → Fin Q)
  | 0 => []
  | n + 1 => words hQ n ++ [next (words hQ n) hQ]

lemma words_length (hQ : 0 < Q) (n : ℕ) : (words (L := L) hQ n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [words, ih]

/-- **The greedy code**: if `K (Q+3)^L < Q^L 4^h`, then for every `n ≤ K` the first `n` greedy
words agree pairwise in fewer than `h` positions. -/
theorem words_far (hQ : 0 < Q) {h K : ℕ} (hcond : K * (Q + 3) ^ L < Q ^ L * 4 ^ h) :
    ∀ n ≤ K, (words (L := L) hQ n).Pairwise fun u z => agree u z < h := by
  intro n
  induction n with
  | zero => intro _; exact List.Pairwise.nil
  | succ n ih =>
    intro hn
    have hfar : ∀ z ∈ words (L := L) hQ n, agree (next (words hQ n) hQ) z < h := by
      apply next_far
      rw [words_length]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hcond
    simp only [words]
    rw [List.pairwise_append]
    refine ⟨ih (by omega), List.pairwise_singleton _ _, fun u hu z hz => ?_⟩
    rw [List.mem_singleton] at hz
    rw [hz, agree_comm]
    exact hfar u hu

/-- The counting condition holds for the parameters of Appendix D: `2^h` words of length `a h`
over `16 a` letters. -/
lemma paper_condition {a h : ℕ} (ha : 1 ≤ a) (hh : 1 ≤ h) :
    2 ^ h * (16 * a + 3) ^ (a * h) < (16 * a) ^ (a * h) * 4 ^ h := by
  have hapos : (0 : ℝ) < a := by exact_mod_cast ha
  have hq : (0 : ℝ) < 16 * a := by positivity
  -- (1 + 3/(16a))^a ≤ exp(3/16) < 2
  have hbase : ((16 * a + 3 : ℝ) / (16 * a)) ^ a ≤ Real.exp (3/16) := by
    have h1 : (16 * a + 3 : ℝ) / (16 * a) ≤ Real.exp (3 / (16 * a)) := by
      have := Real.add_one_le_exp (3 / (16 * a))
      rw [div_le_iff₀ hq]
      calc (16 * a + 3 : ℝ) = (3 / (16 * a) + 1) * (16 * a) := by field_simp; ring
        _ ≤ Real.exp (3 / (16 * a)) * (16 * a) := mul_le_mul_of_nonneg_right this hq.le
    calc ((16 * a + 3 : ℝ) / (16 * a)) ^ a ≤ Real.exp (3 / (16 * a)) ^ a :=
          pow_le_pow_left₀ (by positivity) h1 a
      _ = Real.exp (3/16) := by
          rw [← Real.exp_nat_mul]; congr 1; field_simp
  have hexp : Real.exp (3/16) < 2 := by
    have h1 : Real.exp (3/16) ^ 5 = Real.exp (15/16) := by rw [← Real.exp_nat_mul]; norm_num
    have h2 : Real.exp (15/16) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
    have h3 := Real.exp_one_lt_d9
    have h5 : Real.exp (3/16) ^ 5 < 2 ^ 5 := by rw [h1]; norm_num; linarith
    exact lt_of_pow_lt_pow_left₀ 5 (by norm_num) h5
  have hratio : ((16 * a + 3 : ℝ) / (16 * a)) ^ (a * h) < 2 ^ h := by
    rw [pow_mul]
    calc (((16 * a + 3 : ℝ) / (16 * a)) ^ a) ^ h ≤ Real.exp (3/16) ^ h :=
          pow_le_pow_left₀ (by positivity) hbase h
      _ < 2 ^ h := pow_lt_pow_left₀ hexp (Real.exp_pos _).le (by omega)
  have key : (2 : ℝ) ^ h * (16 * a + 3) ^ (a * h) < (16 * a) ^ (a * h) * 4 ^ h := by
    rw [div_pow, div_lt_iff₀ (by positivity)] at hratio
    have h4 : (4 : ℝ) ^ h = 2 ^ h * 2 ^ h := by rw [← mul_pow]; norm_num
    rw [h4]
    nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) h]
  exact_mod_cast key

/-- **Lemma D.8, the deterministic construction.** For `a, h ≥ 1` the greedy algorithm produces
`2^h` words of length `a h` over `16 a` letters, any two of which agree in fewer than `h` positions,
so that their distance is at least `D = a h - h`. -/
theorem paper_words {a h : ℕ} (ha : 1 ≤ a) (hh : 1 ≤ h) :
    (words (L := a * h) (show 0 < 16 * a by omega) (2 ^ h)).length = 2 ^ h ∧
    (words (L := a * h) (show 0 < 16 * a by omega) (2 ^ h)).Pairwise fun u z => agree u z < h :=
  ⟨words_length _ _, words_far _ (paper_condition ha hh) _ le_rfl⟩

end Greedy
end HighRate

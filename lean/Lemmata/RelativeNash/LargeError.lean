module

public import Lemmata.RelativeNash.Factors
public import Lemmata.RelativeNash.Hybrid
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# Larger relative errors (Corollary C.3)

* For `ε ≥ 1/2` a pure row and a column mixing two actions always suffice.
* For `ε < 1` matching pennies with a small positive losing payoff has no pure solution.
* For `ε < 1/2` and `n ≥ 2^30`, a constant-sum game from a binary matrix without
  small covers forces support above `⌊log₂ n⌋/2` on one side (after Feder, Nazerzadeh
  and Saberi). The matrix is obtained by counting.
-/

noncomputable section
namespace Lemmata.RelativeNash.LargeError
open Finset

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

lemma avg_point (i : I) (f : I → ℝ) : avg (fun j => if i = j then (1 : ℝ) else 0) f = f i := by
  simp [avg]

/-- **Corollary C.3, `ε ≥ 1/2` (upper bound).** Support one for the row and two for the
column suffice in every nonnegative two-player game. -/
theorem half_upper [Nonempty I] [Nonempty J] {A : I → J → ℝ} {B : J → I → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ j i, 0 ≤ B j i) {ε : ℝ} (hε : 1 / 2 ≤ ε) :
    ∃ x y, RelativeANE ε A B x y ∧ Small 1 x ∧ Small 2 y := by
  obtain ⟨⟨i, j⟩, -, hij⟩ := Finset.exists_max_image (univ : Finset (I × J))
    (fun ij => A ij.1 ij.2) univ_nonempty
  obtain ⟨j', -, hj'⟩ := Finset.exists_max_image (univ : Finset J) (fun j' => B j' i) univ_nonempty
  let x : I → ℝ := fun i' => if i = i' then 1 else 0
  let y : J → ℝ := fun j'' => ((if j = j'' then 1 else 0) + (if j' = j'' then 1 else 0)) / 2
  have hx : x ∈ distSet I := point_mem i
  have hy : y ∈ distSet J := by
    refine ⟨fun j'' => by simp only [y]; split_ifs <;> norm_num, ?_⟩
    simp only [y, ← sum_div, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]; norm_num
  have yterm : ∀ (f : J → ℝ) j'', y j'' * f j'' =
      (if j = j'' then f j / 2 else 0) + (if j' = j'' then f j' / 2 else 0) := by
    intro f j''; simp only [y]
    by_cases h1 : j = j'' <;> by_cases h2 : j' = j'' <;> simp [h1, h2] <;> subst_vars <;> ring
  have yavg : ∀ f : J → ℝ, avg y f = (f j + f j') / 2 := by
    intro f; unfold avg; simp only [yterm, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]; ring
  have vy : ∀ i', vals A y i' = (A i' j + A i' j') / 2 := fun i' => yavg (A i')
  have vx : ∀ j'', vals B x j'' = B j'' i := fun j'' => avg_point i (B j'')
  refine ⟨x, y, ⟨hx, hy, fun i' => ?_, fun j'' => ?_⟩, ⟨{i}, by simp, fun i' h => ?_⟩,
    ⟨{j, j'}, card_le_two, fun j'' h => ?_⟩⟩
  · rw [show avg x (vals A y) = vals A y i from avg_point i _, vy, vy]
    have h1 := hij (i', j) (mem_univ _); have h2 := hij (i', j') (mem_univ _)
    simp only at h1 h2
    have := hA i' j; have := hA i' j'; have := hA i j'
    nlinarith
  · have hv : avg y (vals B x) = (B j i + B j' i) / 2 := by rw [yavg, vx, vx]
    rw [hv, vx]
    have := hj' j'' (mem_univ _); have := hB j i; have := hB j'' i
    nlinarith
  · simp only [x] at h; split_ifs at h with hh
    · simp [hh]
    · norm_num at h
  · simp only [y] at h
    by_cases h1 : j = j''
    · simp [h1]
    · by_cases h2 : j' = j''
      · simp [h2]
      · simp [h1, h2] at h

lemma pure_of_small {x : I → ℝ} (hx : x ∈ distSet I) (hs : suppSize x ≤ 1) :
    ∃ i, x = fun j => if i = j then 1 else 0 := by
  have hne : (univ.filter fun j => 0 < x j).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at h
    have : ∀ j, x j = 0 := fun j => le_antisymm (not_lt.mp (h (mem_univ j))) (hx.1 j)
    have := hx.2; simp [*] at this
  obtain ⟨i, hi⟩ := hne
  have hcard : (univ.filter fun j => 0 < x j) = {i} :=
    (card_le_one.mp hs |> fun h => eq_singleton_iff_unique_mem.mpr ⟨hi, fun j hj => h j hj i hi⟩)
  have hz : ∀ j, j ≠ i → x j = 0 := fun j hj => by
    refine le_antisymm (not_lt.mp fun hpos => hj ?_) (hx.1 j)
    have : j ∈ univ.filter fun j => 0 < x j := mem_filter.mpr ⟨mem_univ j, hpos⟩
    rw [hcard] at this; exact mem_singleton.mp this
  have hxi : x i = 1 := by
    have := hx.2
    rw [← Finset.add_sum_erase univ x (mem_univ i), sum_eq_zero fun j hj => hz j (ne_of_mem_erase hj),
      add_zero] at this
    exact this
  refine ⟨i, funext fun j => ?_⟩
  by_cases h : i = j
  · subst h; simp [hxi]
  · simp [h, hz j (Ne.symm h)]

/-- **Corollary C.3, `ε ≥ 1/2` (lower bound).** For `ε < 1` and `n ≥ 2`, matching pennies with
winning payoff one and a positive rational losing payoff below `1 - ε` has no pure
solution, so some player needs two actions. -/
theorem half_lower {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : ε < 1) :
    ∃ (γ : ℚ) (A B : Fin n → Fin n → ℝ), 0 < γ ∧
      (∀ i j, (A i j = 1 ∨ A i j = γ) ∧ (B j i = 1 ∨ B j i = γ)) ∧
      ∀ x y, RelativeANE ε A B x y → 2 ≤ max (suppSize x) (suppSize y) := by
  obtain ⟨γ, hγ0, hγ1⟩ := exists_rat_btwn (show (0 : ℝ) < 1 - ε by linarith)
  let e : Fin n → Bool := fun i => decide (i.val = 0)
  let A : Fin n → Fin n → ℝ := fun i j => if e i = e j then 1 else γ
  let B : Fin n → Fin n → ℝ := fun j i => if e i = e j then γ else 1
  have he : ∀ b : Bool, ∃ i, e i = b := by
    intro b; cases b
    · exact ⟨⟨1, by omega⟩, by simp [e]⟩
    · exact ⟨⟨0, by omega⟩, by simp [e]⟩
  refine ⟨γ, A, B, by exact_mod_cast hγ0, fun i j => ⟨?_, ?_⟩, fun x y h => ?_⟩
  · simp only [A]; split_ifs <;> simp
  · simp only [B]; split_ifs <;> simp
  by_contra hc
  push Not at hc
  obtain ⟨i, rfl⟩ := pure_of_small h.1 (by omega)
  obtain ⟨j, rfl⟩ := pure_of_small h.2.1 (by omega)
  by_cases hij : e i = e j
  · obtain ⟨j', hj'⟩ := he (!e i)
    have hne : ¬ e i = e j' := by rw [hj']; cases e i <;> simp
    have := h.2.2.2 j'
    rw [show vals B (fun j => if i = j then (1 : ℝ) else 0) j' = 1 by
          simp only [vals, avg_point, B, hne, ite_false],
        show avg (fun j' => if j = j' then (1 : ℝ) else 0)
          (vals B (fun j => if i = j then (1 : ℝ) else 0)) = γ by
          simp only [avg_point, vals, B, hij, ite_true]] at this
    linarith
  · obtain ⟨i', hi'⟩ := he (e j)
    have := h.2.2.1 i'
    rw [show vals A (fun j' => if j = j' then (1 : ℝ) else 0) i' = 1 by
          simp only [vals, avg_point, A, hi', ite_true],
        show avg (fun j => if i = j then (1 : ℝ) else 0)
          (vals A (fun j' => if j = j' then (1 : ℝ) else 0)) = γ by
          simp only [avg_point, vals, A, hij, ite_false]] at this
    linarith

/-! ## Binary matrices without small covers -/

section counting
variable {n : ℕ}

/-- Columns avoiding `S` everywhere: the vectors that are `false` on `S`. -/
lemma card_false_on (S : Finset (Fin n)) :
    (univ.filter fun c : Fin n → Bool => ∀ i ∈ S, c i = false).card = 2 ^ (n - S.card) := by
  have : (univ.filter fun c : Fin n → Bool => ∀ i ∈ S, c i = false) =
      Fintype.piFinset (fun i => if i ∈ S then ({false} : Finset Bool) else univ) := by
    ext c
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h i; by_cases hi : i ∈ S
      · simp [hi, h i hi]
      · simp [hi]
    · intro h i hi; have := h i; simpa [hi] using this
  rw [this, Fintype.card_piFinset]
  rw [show (∏ i, (if i ∈ S then ({false} : Finset Bool) else univ).card) =
      ∏ i, (if i ∈ S then 1 else 2) from prod_congr rfl fun i _ => by split_ifs <;> simp]
  rw [prod_ite, prod_const_one, one_mul, prod_const, filter_not, card_sdiff_of_subset (filter_subset _ _)]
  simp only [card_univ, Fintype.card_fin, filter_mem_eq_inter, univ_inter]

lemma card_hit (S : Finset (Fin n)) :
    (univ.filter fun c : Fin n → Bool => ∃ i ∈ S, c i = true).card + 2 ^ (n - S.card) = 2 ^ n := by
  rw [← card_false_on S]
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n → Bool)))
    (fun c => ∃ i ∈ S, c i = true)
  have e : (univ.filter fun c : Fin n → Bool => ¬ ∃ i ∈ S, c i = true) =
      univ.filter fun c : Fin n → Bool => ∀ i ∈ S, c i = false := by
    ext c; simp
  rw [e] at h
  rw [h]; simp

/-- Matrices in which every column has a one inside the rows `S`. -/
lemma card_cover (S : Finset (Fin n)) :
    (univ.filter fun M : Fin n → Fin n → Bool => ∀ j, ∃ i ∈ S, M i j = true).card =
      (univ.filter fun c : Fin n → Bool => ∃ i ∈ S, c i = true).card ^ n := by
  set Q := univ.filter fun c : Fin n → Bool => ∃ i ∈ S, c i = true
  have h1 : (univ.filter fun M : Fin n → Fin n → Bool => ∀ j, ∃ i ∈ S, M i j = true).card =
      (univ.filter fun f : Fin n → Fin n → Bool => ∀ j, f j ∈ Q).card := by
    refine card_bij (fun M _ => fun j i => M i j) ?_ ?_ ?_
    · intro M hM; simp only [mem_filter, mem_univ, true_and, Q] at hM ⊢; exact hM
    · intro M _ M' _ h; funext i j; exact congrFun (congrFun h j) i
    · intro f hf; refine ⟨fun i j => f j i, ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and, Q] at hf ⊢; exact hf
  rw [h1]
  have : (univ.filter fun f : Fin n → Fin n → Bool => ∀ j, f j ∈ Q) =
      Fintype.piFinset (fun _ => Q) := by
    ext f; simp [Fintype.mem_piFinset]
  rw [this, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]

end counting

section existence
variable {n : ℕ}

/-- The analytic estimate `2 C(n,m) (1 - 2^{-m})^n < 1` for `m = ⌊log₂ n⌋ / 2`, `n ≥ 2^30`. -/
lemma fns_real (hn : 2 ^ 30 ≤ n) :
    2 * ((n.choose (Nat.log 2 n / 2) : ℝ) * (1 - 1 / (2 : ℝ) ^ (Nat.log 2 n / 2)) ^ n) < 1 := by
  set m := Nat.log 2 n / 2 with hm
  have hlog : 30 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) hn
  have hm15 : 15 ≤ m := by omega
  have h4 : 2 ^ (2 * m) ≤ n :=
    (Nat.pow_le_pow_right (by norm_num) (Nat.mul_div_le _ 2)).trans
      (Nat.pow_log_le_self 2 (by positivity))
  set Z : ℝ := (2 : ℝ) ^ m with hZ
  set N : ℝ := (n : ℝ) with hN
  have hZ15 : (2 : ℝ) ^ 15 ≤ Z := pow_le_pow_right₀ (by norm_num) hm15
  have hZ0 : 0 < Z := by positivity
  have hZZ : Z * Z ≤ N := by
    rw [hZ, ← pow_add, ← two_mul, hN]; exact_mod_cast h4
  set X := N / Z with hX
  have hXZ : Z ≤ X := by rw [hX, le_div_iff₀ hZ0]; exact hZZ
  have hX0 : 0 < X := by linarith
  have hNX : N = X * Z := by rw [hX]; field_simp
  -- the binomial and the power
  have hb : (n.choose m : ℝ) ≤ N ^ m := by rw [hN]; exact_mod_cast Nat.choose_le_pow n m
  have h0 : 0 ≤ 1 - 1 / Z := by rw [sub_nonneg, div_le_one hZ0]; linarith
  have hp : (1 - 1 / Z) ^ n ≤ Real.exp (-X) := by
    have h1 : 1 - 1 / Z ≤ Real.exp (-(1 / Z)) := Real.one_sub_le_exp_neg _
    calc (1 - 1 / Z) ^ n ≤ Real.exp (-(1 / Z)) ^ n := pow_le_pow_left₀ h0 h1 n
      _ = Real.exp (-X) := by
          rw [← Real.exp_nat_mul, hX]; congr 1; rw [hN]; ring
  -- logarithms
  set Y := Real.log X with hY
  have hl2 : (2 : ℝ) / 3 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hl2' : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hlZ : Real.log Z = m * Real.log 2 := by rw [hZ, Real.log_pow]
  have hZY : Real.log Z ≤ Y := Real.log_le_log hZ0 hXZ
  have hY10 : 10 ≤ Y := by
    have : (15 : ℝ) ≤ m := by exact_mod_cast hm15
    nlinarith
  have hlN : Real.log N = Y + Real.log Z := by rw [hNX, Real.log_mul hX0.ne' hZ0.ne']
  have hmY : (m : ℝ) ≤ 3 / 2 * Y := by
    have : (m : ℝ) * Real.log 2 ≤ Y := by rw [← hlZ]; exact hZY
    nlinarith
  have hmlog : (m : ℝ) * Real.log N ≤ 3 * Y ^ 2 := by
    rw [hlN]
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    calc (m : ℝ) * (Y + Real.log Z) ≤ m * (2 * Y) := mul_le_mul_of_nonneg_left (by linarith) hm0
      _ ≤ (3 / 2 * Y) * (2 * Y) := mul_le_mul_of_nonneg_right hmY (by linarith)
      _ = 3 * Y ^ 2 := by ring
  have hexp : 3 * Y ^ 2 + 1 < X := by
    have h := Real.pow_div_factorial_le_exp Y (by linarith) 4
    rw [Real.exp_log hX0] at h
    have h24 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [h24] at h
    have hY2 : 100 ≤ Y ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hY2 (sq_nonneg Y)]
  -- combine
  have hN0 : 0 < N := by nlinarith
  have hNm : N ^ m = Real.exp (m * Real.log N) := by
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  calc 2 * ((n.choose m : ℝ) * (1 - 1 / Z) ^ n) ≤ 2 * (N ^ m * Real.exp (-X)) := by
        have := pow_nonneg h0 n
        gcongr
    _ = Real.exp (Real.log 2 + m * Real.log N - X) := by
        rw [hNm, Real.exp_sub, Real.exp_add, Real.exp_log (by norm_num), Real.exp_neg]; ring
    _ < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
    _ = 1 := Real.exp_zero

/-- A binary matrix in which no `m` rows cover all columns with ones and no `m` columns cover
all rows with zeros, for `m = ⌊log₂ n⌋/2` and `n ≥ 2^30`. -/
theorem good_matrix (hn : 2 ^ 30 ≤ n) :
    ∃ M : Fin n → Fin n → Bool,
      (∀ S : Finset (Fin n), S.card ≤ Nat.log 2 n / 2 → ∃ j, ∀ i ∈ S, M i j = false) ∧
      (∀ T : Finset (Fin n), T.card ≤ Nat.log 2 n / 2 → ∃ i, ∀ j ∈ T, M i j = true) := by
  set m := Nat.log 2 n / 2 with hm
  have hmn : m ≤ n := by
    have := Nat.log_le_self 2 n  -- log ≤ n
    omega
  set Bad1 := univ.filter fun M : Fin n → Fin n → Bool =>
    ∃ S ∈ powersetCard m (univ : Finset (Fin n)), ∀ j, ∃ i ∈ S, M i j = true
  set Bad2 := univ.filter fun M : Fin n → Fin n → Bool =>
    ∃ T ∈ powersetCard m (univ : Finset (Fin n)), ∀ i, ∃ j ∈ T, M i j = false
  set q := (univ.filter fun c : Fin n → Bool => ∃ i ∈ (univ.filter fun i : Fin n => i.val < m),
    c i = true).card
  have hq : ∀ S : Finset (Fin n), S.card = m →
      (univ.filter fun c : Fin n → Bool => ∃ i ∈ S, c i = true).card = 2 ^ n - 2 ^ (n - m) := by
    intro S hS
    have := card_hit S; rw [hS] at this; omega
  have hB1 : Bad1.card ≤ n.choose m * (2 ^ n - 2 ^ (n - m)) ^ n := by
    have hsub : Bad1 ⊆ (powersetCard m (univ : Finset (Fin n))).biUnion
        (fun S => univ.filter fun M : Fin n → Fin n → Bool => ∀ j, ∃ i ∈ S, M i j = true) := by
      intro M hM
      obtain ⟨S, hS, hcov⟩ := (mem_filter.mp hM).2
      exact mem_biUnion.mpr ⟨S, hS, mem_filter.mpr ⟨mem_univ _, hcov⟩⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    rw [show (n.choose m) = (powersetCard m (univ : Finset (Fin n))).card by
      rw [card_powersetCard, card_univ, Fintype.card_fin]]
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun S hS => ?_
    rw [card_cover, hq S (mem_powersetCard.mp hS).2]
  have hB2 : Bad2.card = Bad1.card := by
    refine card_bij (fun M _ => fun i j => !M j i) ?_ ?_ ?_
    · intro M hM
      obtain ⟨T, hT, hcov⟩ := (mem_filter.mp hM).2
      refine mem_filter.mpr ⟨mem_univ _, T, hT, fun j => ?_⟩
      obtain ⟨i, hi, hij⟩ := hcov j
      exact ⟨i, hi, by simp [hij]⟩
    · intro M _ M' _ h; funext i j
      have := congrFun (congrFun h j) i; simpa using this
    · intro N hN
      refine ⟨fun i j => !N j i, ?_, by funext i j; simp⟩
      obtain ⟨S, hS, hcov⟩ := (mem_filter.mp hN).2
      refine mem_filter.mpr ⟨mem_univ _, S, hS, fun i => ?_⟩
      obtain ⟨j, hj, hji⟩ := hcov i
      exact ⟨j, hj, by simp [hji]⟩
  -- the union is not everything
  have hsmall : (Bad1 ∪ Bad2).card < (univ : Finset (Fin n → Fin n → Bool)).card := by
    refine lt_of_le_of_lt (card_union_le _ _) ?_
    rw [hB2, card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    have hr := fns_real hn
    rw [← hm] at hr
    have hcast : ((2 ^ n - 2 ^ (n - m) : ℕ) : ℝ) = 2 ^ n * (1 - 1 / (2 : ℝ) ^ m) := by
      rw [Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le n m))]
      push_cast
      rw [pow_sub₀ _ (by norm_num) hmn]; field_simp
    have key : ((Bad1.card + Bad1.card : ℕ) : ℝ) < ((2 ^ n) ^ n : ℕ) := by
      have h1 : ((Bad1.card : ℕ) : ℝ) ≤ (n.choose m : ℝ) * ((2 ^ n - 2 ^ (n - m) : ℕ) : ℝ) ^ n := by
        exact_mod_cast hB1
      rw [hcast, mul_pow] at h1
      push_cast
      have hpos : (0 : ℝ) < ((2 : ℝ) ^ n) ^ n := by positivity
      calc (Bad1.card : ℝ) + Bad1.card ≤ 2 * ((n.choose m : ℝ) * (((2 : ℝ) ^ n) ^ n *
            (1 - 1 / (2 : ℝ) ^ m) ^ n)) := by linarith
        _ = ((2 : ℝ) ^ n) ^ n * (2 * ((n.choose m : ℝ) * (1 - 1 / (2 : ℝ) ^ m) ^ n)) := by ring
        _ < ((2 : ℝ) ^ n) ^ n * 1 := mul_lt_mul_of_pos_left hr hpos
        _ = ((2 : ℝ) ^ n) ^ n := mul_one _
    have : Bad1.card + Bad1.card < (2 ^ n) ^ n := by exact_mod_cast key
    exact this
  obtain ⟨M, -, hM⟩ := exists_mem_notMem_of_card_lt_card hsmall
  rw [mem_union, not_or] at hM
  refine ⟨M, fun S hS => ?_, fun T hT => ?_⟩
  · obtain ⟨S', hSS', hS'⟩ := exists_superset_card_eq hS (by rw [Fintype.card_fin]; exact hmn)
    by_contra hc; push Not at hc
    apply hM.1
    refine mem_filter.mpr ⟨mem_univ _, S', mem_powersetCard.mpr ⟨subset_univ _, hS'⟩, fun j => ?_⟩
    obtain ⟨i, hi, hij⟩ := hc j
    exact ⟨i, hSS' hi, by simpa using hij⟩
  · obtain ⟨T', hTT', hT'⟩ := exists_superset_card_eq hT (by rw [Fintype.card_fin]; exact hmn)
    by_contra hc; push Not at hc
    apply hM.2
    refine mem_filter.mpr ⟨mem_univ _, T', mem_powersetCard.mpr ⟨subset_univ _, hT'⟩, fun i => ?_⟩
    obtain ⟨j, hj, hij⟩ := hc i
    exact ⟨j, hTT' hj, by simpa using hij⟩

end existence

/-! ## The constant-sum game -/

section game
variable {n : ℕ}

def bit (b : Bool) : ℝ := if b then 1 else 0

lemma support_avg {x : Fin n → ℝ} (hx : x ∈ distSet (Fin n)) {f : Fin n → ℝ} {c : ℝ}
    (hf : ∀ i, 0 < x i → f i = c) : avg x f = c := by
  unfold avg
  calc ∑ i, x i * f i = ∑ i, x i * c := sum_congr rfl fun i _ => by
        rcases (hx.1 i).lt_or_eq with h | h
        · rw [hf i h]
        · rw [← h]; simp
    _ = c := by rw [← sum_mul, hx.2, one_mul]

/-- In the constant-sum game of a matrix without small covers, translated by `γ ≥ 0`, every
relative `ε`-approximate equilibrium has a support larger than `m` on one side, as long as
`1 + 2γ < 2(1 - ε)(1 + γ)`. -/
theorem cover_game {M : Fin n → Fin n → Bool} {m : ℕ}
    (h1 : ∀ S : Finset (Fin n), S.card ≤ m → ∃ j, ∀ i ∈ S, M i j = false)
    (h2 : ∀ T : Finset (Fin n), T.card ≤ m → ∃ i, ∀ j ∈ T, M i j = true)
    {γ ε : ℝ} (hγε : 1 + 2 * γ < 2 * (1 - ε) * (1 + γ)) {x y : Fin n → ℝ}
    (h : RelativeANE ε (fun i j => bit (M i j) + γ) (fun j i => (1 - bit (M i j)) + γ) x y) :
    m < max (suppSize x) (suppSize y) := by
  by_contra hc
  push Not at hc
  have hxm : (univ.filter fun i => 0 < x i).card ≤ m := le_trans (le_max_left _ _) hc
  have hym : (univ.filter fun j => 0 < y j).card ≤ m := le_trans (le_max_right _ _) hc
  obtain ⟨j₀, hj₀⟩ := h1 _ hxm
  obtain ⟨i₀, hi₀⟩ := h2 _ hym
  have hvB : vals (fun j i => (1 - bit (M i j)) + γ) x j₀ = 1 + γ :=
    support_avg h.1 fun i hi => by
      show 1 - bit (M i j₀) + γ = 1 + γ
      rw [hj₀ i (mem_filter.mpr ⟨mem_univ i, hi⟩)]; simp [bit]
  have hvA : vals (fun i j => bit (M i j) + γ) y i₀ = 1 + γ :=
    support_avg h.2.1 fun j hj => by
      show bit (M i₀ j) + γ = 1 + γ
      rw [hi₀ j (mem_filter.mpr ⟨mem_univ j, hj⟩)]; simp [bit]
  have gA := h.2.2.1 i₀
  have gB := h.2.2.2 j₀
  rw [hvA] at gA
  rw [hvB] at gB
  -- the payoffs add up to `1 + 2γ`
  have hsum : avg x (vals (fun i j => bit (M i j) + γ) y) +
      avg y (vals (fun j i => (1 - bit (M i j)) + γ) x) = 1 + 2 * γ := by
    unfold avg vals avg
    simp only [mul_sum]
    rw [sum_comm (f := fun j i => y j * (x i * (1 - bit (M i j) + γ))), ← sum_add_distrib]
    calc ∑ i, (∑ j, x i * (y j * (bit (M i j) + γ)) + ∑ j, y j * (x i * (1 - bit (M i j) + γ)))
        = ∑ i, x i * ((∑ j, y j) * (1 + 2 * γ)) := sum_congr rfl fun i _ => by
          rw [← sum_add_distrib, sum_mul, mul_sum]; exact sum_congr rfl fun j _ => by ring
      _ = 1 + 2 * γ := by rw [h.2.1.2, one_mul, ← sum_mul, h.1.2, one_mul]
  linarith

/-- **Corollary C.3, `1/3 ≤ ε < 1/2` (lower bound).** For `n ≥ 2^30` there is a binary
matrix `M` such that the constant-sum game `(M, 1 - M)` and its translates by any rational
`γ ≥ 0` with `1 + 2γ < 2(1-ε)(1+γ)` force, in every relative `ε`-approximate equilibrium,
support above `⌊log₂ n⌋/2` on one side. Such `γ > 0` exist for every `ε < 1/2`. -/
theorem fns_lower (hn : 2 ^ 30 ≤ n) :
    ∃ M : Fin n → Fin n → Bool, ∀ (γ ε : ℝ), 1 + 2 * γ < 2 * (1 - ε) * (1 + γ) →
      ∀ x y, RelativeANE ε (fun i j => bit (M i j) + γ) (fun j i => (1 - bit (M i j)) + γ) x y →
        Nat.log 2 n / 2 < max (suppSize x) (suppSize y) := by
  obtain ⟨M, h1, h2⟩ := good_matrix hn
  exact ⟨M, fun γ ε hγε x y h => cover_game h1 h2 hγε h⟩

lemma exists_translate {ε : ℝ} (hε : ε < 1 / 2) :
    ∃ γ : ℚ, 0 < γ ∧ 1 + 2 * (γ : ℝ) < 2 * (1 - ε) * (1 + γ) := by
  have hpos : (0 : ℝ) < 1 - 2 * ε := by linarith
  obtain ⟨γ, hγ0, hγ1⟩ := exists_rat_btwn (show (0 : ℝ) < min 1 ((1 - 2 * ε) / 4) by positivity)
  refine ⟨γ, by exact_mod_cast hγ0, ?_⟩
  have h1 : (γ : ℝ) < 1 := hγ1.trans_le (min_le_left _ _)
  have h2 : (γ : ℝ) < (1 - 2 * ε) / 4 := hγ1.trans_le (min_le_right _ _)
  have h0 : (0 : ℝ) < γ := by exact_mod_cast hγ0
  nlinarith

end game

section uniform

lemma one_le_suppSize {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ distSet (Fin n)) : 1 ≤ suppSize x := by
  unfold suppSize
  rw [Nat.one_le_iff_ne_zero, Ne, card_eq_zero, filter_eq_empty_iff]
  intro h
  have : ∑ i, x i = 0 := sum_eq_zero fun i _ => le_antisymm (not_lt.mp (h (mem_univ i))) (hx.1 i)
  rw [hx.2] at this; exact one_ne_zero this

/-- **Corollary C.3, `1/3 ≤ ε < 1/2`, uniform lower bound.** For every `n ≥ 2` there is a
strictly positive rational constant-sum game in which every relative `ε`-approximate
equilibrium has `(1/864) ln(1+nε³)/ε³ ≤ max{|supp x|, |supp y|}`. -/
theorem half_middle_lower {n : ℕ} {ε : ℝ} (hn : 2 ≤ n) (hε0 : 1 / 3 ≤ ε) (hε1 : ε < 1 / 2) :
    ∃ (γ : ℚ) (M : Fin n → Fin n → Bool), 0 < γ ∧
      ∀ x y, RelativeANE ε (fun i j => bit (M i j) + (γ : ℝ))
          (fun j i => (1 - bit (M i j)) + (γ : ℝ)) x y →
        Real.log (1 + n * ε ^ 3) / ε ^ 3 / 864 ≤ max (suppSize x) (suppSize y) := by
  obtain ⟨γ, hγ0, hγ⟩ := exists_translate hε1
  set N := Nat.log 2 n with hN
  have hε3 : (1 / 3 : ℝ) ^ 3 ≤ ε ^ 3 := pow_le_pow_left₀ (by norm_num) hε0 3
  have hε3pos : 0 < ε ^ 3 := lt_of_lt_of_le (by norm_num) hε3
  have hε3le : ε ^ 3 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  -- K(n, ε³) ≤ 27 (N+2)
  have hK : Real.log (1 + n * ε ^ 3) / ε ^ 3 ≤ 27 * (N + 2) := by
    have h2n : (2 * n : ℝ) < 2 ^ (N + 2) := by
      have h0 : n < 2 ^ (N + 1) := by rw [hN]; exact Nat.lt_pow_succ_log_self (by norm_num) n
      have h' : 2 * n < 2 ^ (N + 2) := by rw [pow_succ 2 (N + 1)]; omega
      exact_mod_cast h'
    have hlog : Real.log (1 + n * ε ^ 3) ≤ (N + 2) := by
      calc Real.log (1 + n * ε ^ 3) ≤ Real.log (2 ^ (N + 2)) :=
            Real.log_le_log (by positivity) (by
              have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
              have := mul_le_mul_of_nonneg_left hε3le hn0.le
              linarith)
        _ = (N + 2) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
        _ ≤ (N + 2) * 1 := mul_le_mul_of_nonneg_left
            (by have := Real.log_two_lt_d9; linarith) (by positivity)
        _ = N + 2 := mul_one _
    rw [div_le_iff₀ hε3pos]
    calc Real.log (1 + n * ε ^ 3) ≤ (N + 2) := hlog
      _ = 27 * (N + 2) * (1 / 3) ^ 3 := by ring
      _ ≤ 27 * (N + 2) * ε ^ 3 := mul_le_mul_of_nonneg_left hε3 (by positivity)
  have hfinal : ∀ S : ℕ, (N + 2 : ℝ) ≤ 32 * S →
      Real.log (1 + n * ε ^ 3) / ε ^ 3 / 864 ≤ S := by
    intro S hS
    rw [div_le_iff₀ (by positivity)]
    calc Real.log (1 + n * ε ^ 3) / ε ^ 3 ≤ 27 * (N + 2) := hK
      _ ≤ 27 * (32 * S) := mul_le_mul_of_nonneg_left hS (by positivity)
      _ = S * 864 := by ring
  by_cases hbig : 2 ^ 30 ≤ n
  · obtain ⟨M, hM⟩ := fns_lower hbig
    refine ⟨γ, M, hγ0, fun x y h => ?_⟩
    have hlt := hM γ ε hγ x y h
    apply hfinal
    have : N / 2 + 1 ≤ max (suppSize x) (suppSize y) := hlt
    have h2 : N + 2 ≤ 32 * max (suppSize x) (suppSize y) := by omega
    exact_mod_cast h2
  · push Not at hbig
    refine ⟨γ, fun _ _ => true, hγ0, fun x y h => ?_⟩
    apply hfinal
    have hN29 : N < 30 := by
      rw [hN]
      exact Nat.log_lt_of_lt_pow (by omega) hbig
    have h1 : 1 ≤ max (suppSize x) (suppSize y) := (one_le_suppSize h.1).trans (le_max_left _ _)
    have h2 : N + 2 ≤ 32 * max (suppSize x) (suppSize y) := by omega
    exact_mod_cast h2

end uniform

end Lemmata.RelativeNash.LargeError

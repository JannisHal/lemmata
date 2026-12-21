module

public import Lemmata.RelativeNash.Reduction
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

/-!
# Empirical play with a common denominator (Lemma 3.4, Main Theorem 1)

A list profile of length `T` is a function `ω : Fin T → Pure α`; its column `ω t`
contains the `t`-th entry of every player's list. The empirical strategy of
player `i` is uniform on the entries `ω t i`. Drawing all entries independently
from `x` gives the weight `weight x ω`.

Lemma 3.4 averages the product of empirical distributions over shifted
diagonals: for a shift `σ : ι → Fin T` the `T` terms `F (ω (j + σ i) i)_i`
use disjoint entries, hence are independent. We use cyclic shifts in place of
the uniform permutations of the paper; the argument is otherwise the same.
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace Lemmata.RelativeNash.Multi
open Finset Real

variable {ι : Type} [Fintype ι] [DecidableEq ι] {α : ι → Type}
  [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]

/-- Probability of a pure profile under independent play of `x`. -/
def prob (x : Mixed α) (s : Pure α) : ℝ := ∏ i, x i (s i)

/-- The multilinear extension of `F` evaluated at `y`. -/
def ext (F : Pure α → ℝ) (y : Mixed α) : ℝ := ∑ s, prob y s * F s

/-- Probability of a list profile when all entries are drawn independently from `x`. -/
def weight {T : ℕ} (x : Mixed α) (ω : Fin T → Pure α) : ℝ := ∏ t, prob x (ω t)

/-- The empirical strategies of a list profile. -/
def emp {T : ℕ} (ω : Fin T → Pure α) : Mixed α :=
  fun i c => (1 / (T : ℝ)) * ∑ t, if ω t i = c then 1 else 0

lemma pay_eq_ext (A : ι → Pure α → ℝ) (x : Mixed α) (i : ι) : pay A x i = ext (A i) x := rfl

lemma prob_nonneg {x : Mixed α} (hx : Dist x) (s : Pure α) : 0 ≤ prob x s :=
  prod_nonneg fun i _ => (hx i).1 (s i)

lemma sum_prob {x : Mixed α} (hx : Dist x) : ∑ s, prob x s = 1 := by
  unfold prob
  rw [← Fintype.prod_sum (fun i c => x i c)]
  exact prod_eq_one fun i _ => (hx i).2

lemma weight_nonneg {T : ℕ} {x : Mixed α} (hx : Dist x) (ω : Fin T → Pure α) :
    0 ≤ weight x ω :=
  prod_nonneg fun t _ => prob_nonneg hx (ω t)

/-- Independence of the columns. -/
lemma sum_weight_prod {T : ℕ} (x : Mixed α) (g : Pure α → ℝ) :
    ∑ ω : Fin T → Pure α, weight x ω * ∏ t, g (ω t) = (∑ s, prob x s * g s) ^ T := by
  unfold weight
  simp only [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : Fin T) s => prob x s * g s), prod_const, card_univ,
    Fintype.card_fin]

lemma sum_weight {T : ℕ} {x : Mixed α} (hx : Dist x) :
    ∑ ω : Fin T → Pure α, weight x ω = 1 := by
  have := sum_weight_prod (T := T) x (fun _ => 1)
  simp only [prod_const_one, mul_one] at this
  rw [this, sum_prob hx, one_pow]

lemma emp_dist {T : ℕ} (hT : 0 < T) (ω : Fin T → Pure α) : Dist (emp ω) := by
  intro i
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  refine ⟨fun c => mul_nonneg (by positivity) (sum_nonneg fun t _ => indicator_nonneg _ _), ?_⟩
  unfold emp
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [Finset.sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  field_simp

/-- The extension at the empirical profile averages over all index choices. -/
lemma ext_emp {T : ℕ} (F : Pure α → ℝ) (ω : Fin T → Pure α) :
    ext F (emp ω) = (1 / (T : ℝ)) ^ Fintype.card ι *
      ∑ τ : ι → Fin T, F (fun i => ω (τ i) i) := by
  unfold ext prob emp
  have h1 : ∀ s : Pure α, ∏ i, (1 / (T : ℝ)) * ∑ t, (if ω t i = s i then (1 : ℝ) else 0) =
      (1 / (T : ℝ)) ^ Fintype.card ι *
        ∑ τ : ι → Fin T, if (fun i => ω (τ i) i) = s then (1 : ℝ) else 0 := by
    intro s
    rw [prod_mul_distrib, prod_const, card_univ,
      Fintype.prod_sum (fun i t => if ω t i = s i then (1 : ℝ) else 0)]
    congr 1
    refine sum_congr rfl fun τ _ => ?_
    rw [Fintype.prod_boole]
    simp [funext_iff]
  simp only [h1, mul_assoc, ← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq]

/-- The shift of a list profile by `σ`. -/
def shift {T : ℕ} [NeZero T] (σ : ι → Fin T) (ω : Fin T → Pure α) : Fin T → Pure α :=
  fun t i => ω (t + σ i) i

/-- Averaging the shifted diagonals recovers the empirical extension. -/
lemma ext_emp_shift {T : ℕ} [NeZero T] (F : Pure α → ℝ) (ω : Fin T → Pure α) :
    ext F (emp ω) = (1 / (T : ℝ)) ^ Fintype.card ι *
      ∑ σ : ι → Fin T, (1 / (T : ℝ)) * ∑ j, F (shift σ ω j) := by
  rw [ext_emp]
  congr 1
  have hT : (T : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne T
  have key : ∀ j : Fin T, ∑ σ : ι → Fin T, F (shift σ ω j) =
      ∑ τ : ι → Fin T, F (fun i => ω (τ i) i) := by
    intro j
    let e : (ι → Fin T) ≃ (ι → Fin T) := Equiv.piCongrRight fun _ => Equiv.addLeft j
    exact Fintype.sum_equiv e _ _ fun σ => rfl
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [key, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Shifting preserves the weight of a list profile. -/
lemma weight_shift {T : ℕ} [NeZero T] (x : Mixed α) (σ : ι → Fin T) (ω : Fin T → Pure α) :
    weight x (shift σ ω) = weight x ω := by
  unfold weight prob shift
  rw [Finset.prod_comm]
  conv_rhs => rw [Finset.prod_comm]
  refine prod_congr rfl fun i _ => ?_
  exact Fintype.prod_equiv (Equiv.addRight (σ i)) _ _ fun t => rfl

/-- The shift is a bijection of list profiles. -/
def shiftEquiv {T : ℕ} [NeZero T] (σ : ι → Fin T) : (Fin T → Pure α) ≃ (Fin T → Pure α) where
  toFun := shift σ
  invFun := shift (fun i => -σ i)
  left_inv ω := by funext t i; simp [shift]
  right_inv ω := by funext t i; simp [shift]

lemma sum_weight_shift {T : ℕ} [NeZero T] (x : Mixed α) (σ : ι → Fin T)
    (G : (Fin T → Pure α) → ℝ) :
    ∑ ω, weight x ω * G (shift σ ω) = ∑ ω, weight x ω * G ω := by
  calc ∑ ω, weight x ω * G (shift σ ω) = ∑ ω, weight x (shift σ ω) * G (shift σ ω) := by
        simp only [weight_shift]
    _ = ∑ ω, weight x ω * G ω := Fintype.sum_equiv (shiftEquiv σ) _ _ fun ω => rfl

/-! ## The exponential moment of Lemma 3.4 -/

lemma ext_nonneg {x : Mixed α} (hx : Dist x) {F : Pure α → ℝ} (hF0 : ∀ s, 0 ≤ F s) :
    0 ≤ ext F x :=
  sum_nonneg fun s _ => mul_nonneg (prob_nonneg hx s) (hF0 s)

/-- The moment bound for one observation, from `e^z ≤ 1 + z + z²` on `[-1,1]`. -/
lemma mgf_bound {x : Mixed α} (hx : Dist x) {F : Pure α → ℝ} (hF0 : ∀ s, 0 ≤ F s)
    (hF1 : ∀ s, F s ≤ 1) {l : ℝ} (hl : |l| ≤ 1) :
    ∑ s, prob x s * exp (l * F s) ≤ exp (l * ext F x + l ^ 2 * ext F x) := by
  have hpt : ∀ s, exp (l * F s) ≤ 1 + l * F s + l ^ 2 * F s := by
    intro s
    have h1 : |l * F s| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (hF0 s)]
      nlinarith [abs_nonneg l, hF0 s, hF1 s]
    have h2 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le h1)).2
    have h3 : (l * F s) ^ 2 ≤ l ^ 2 * F s := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (by nlinarith [hF0 s, hF1 s]) (sq_nonneg l)
    linarith
  calc ∑ s, prob x s * exp (l * F s) ≤ ∑ s, prob x s * (1 + l * F s + l ^ 2 * F s) :=
        sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hpt s) (prob_nonneg hx s)
    _ = ∑ s, prob x s + l * ∑ s, prob x s * F s + l ^ 2 * ∑ s, prob x s * F s := by
        rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun s _ => by ring
    _ = 1 + (l * ext F x + l ^ 2 * ext F x) := by rw [sum_prob hx]; unfold ext; ring
    _ ≤ exp (l * ext F x + l ^ 2 * ext F x) := by
        have := Real.add_one_le_exp (l * ext F x + l ^ 2 * ext F x); linarith

/-- Exponential moment of the empirical extension (proof of Lemma 3.4). -/
lemma mgf_emp {T : ℕ} [NeZero T] {x : Mixed α} (hx : Dist x) {F : Pure α → ℝ}
    (hF0 : ∀ s, 0 ≤ F s) (hF1 : ∀ s, F s ≤ 1) {l : ℝ} (hl : |l| ≤ 1) :
    ∑ ω : Fin T → Pure α, weight x ω * exp (l * T * ext F (emp ω)) ≤
      exp (T * (l * ext F x + l ^ 2 * ext F x)) := by
  have hT : (T : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne T
  set w : ℝ := (1 / (T : ℝ)) ^ Fintype.card ι with hw
  have hw0 : 0 ≤ w := by positivity
  have hcard : (Fintype.card (ι → Fin T) : ℝ) * w = 1 := by
    rw [hw, Fintype.card_fun, Fintype.card_fin]
    push_cast
    rw [← mul_pow, mul_one_div_cancel hT, one_pow]
  -- Jensen's inequality over the shifts.
  have hJ : ∀ ω : Fin T → Pure α, exp (l * T * ext F (emp ω)) ≤
      w * ∑ σ : ι → Fin T, exp (l * ∑ j, F (shift σ ω j)) := by
    intro ω
    rw [ext_emp_shift]
    have e1 : l * T * (w * ∑ σ : ι → Fin T, (1 / (T : ℝ)) * ∑ j, F (shift σ ω j)) =
        ∑ σ : ι → Fin T, w • (l * ∑ j, F (shift σ ω j)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine sum_congr rfl fun σ _ => ?_
      rw [smul_eq_mul, show l * T * (w * (1 / (T : ℝ) * ∑ j, F (shift σ ω j))) =
        w * (l * ∑ j, F (shift σ ω j)) * (T * (1 / (T : ℝ))) by ring,
        mul_one_div_cancel hT, mul_one]
    rw [e1]
    have hsum : ∑ _σ : ι → Fin T, w = 1 := by
      rw [sum_const, card_univ, nsmul_eq_mul, hcard]
    calc exp (∑ σ : ι → Fin T, w • (l * ∑ j, F (shift σ ω j)))
        ≤ ∑ σ : ι → Fin T, w • exp (l * ∑ j, F (shift σ ω j)) :=
          convexOn_exp.map_sum_le (fun _ _ => hw0) hsum (fun _ _ => Set.mem_univ _)
      _ = w * ∑ σ : ι → Fin T, exp (l * ∑ j, F (shift σ ω j)) := by
          rw [Finset.mul_sum]; simp only [smul_eq_mul]
  calc ∑ ω : Fin T → Pure α, weight x ω * exp (l * T * ext F (emp ω))
      ≤ ∑ ω : Fin T → Pure α, weight x ω * (w * ∑ σ : ι → Fin T, exp (l * ∑ j, F (shift σ ω j))) :=
        sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hJ ω) (weight_nonneg hx ω)
    _ = w * ∑ σ : ι → Fin T, ∑ ω : Fin T → Pure α,
          weight x ω * exp (l * ∑ j, F (shift σ ω j)) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact sum_congr rfl fun σ _ => sum_congr rfl fun ω _ => by ring
    _ = w * ∑ _σ : ι → Fin T, ∑ ω : Fin T → Pure α, weight x ω * exp (l * ∑ j, F (ω j)) := by
        congr 1
        exact sum_congr rfl fun σ _ =>
          sum_weight_shift x σ (fun ω => exp (l * ∑ j, F (ω j)))
    _ = ∑ ω : Fin T → Pure α, weight x ω * ∏ j, exp (l * F (ω j)) := by
        rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, mul_comm w, hcard, one_mul]
        refine sum_congr rfl fun ω _ => ?_
        rw [Finset.mul_sum, Real.exp_sum]
    _ = (∑ s, prob x s * exp (l * F s)) ^ T :=
        sum_weight_prod (T := T) x (fun s => exp (l * F s))
    _ ≤ exp (l * ext F x + l ^ 2 * ext F x) ^ T :=
        pow_le_pow_left₀ (sum_nonneg fun s _ => mul_nonneg (prob_nonneg hx s) (exp_pos _).le)
          (mgf_bound hx hF0 hF1 hl) T
    _ = exp (T * (l * ext F x + l ^ 2 * ext F x)) := by rw [← Real.exp_nat_mul]

/-- **Lemma 3.4, upper tail.** -/
lemma upper_tail {T : ℕ} [NeZero T] {x : Mixed α} (hx : Dist x) {F : Pure α → ℝ}
    (hF0 : ∀ s, 0 ≤ F s) (hF1 : ∀ s, F s ≤ 1) {W a : ℝ} (_hW : 0 < W) (hμ : ext F x ≤ W)
    (ha0 : 0 < a) (ha1 : a ≤ 1) :
    ∑ ω : Fin T → Pure α, weight x ω * (if ext F x + a * W < ext F (emp ω) then 1 else 0) ≤
      exp (-(T * a ^ 2 * W / 4)) := by
  set μ := ext F x
  set l := a / 2 with hldef
  have hl : |l| ≤ 1 := by rw [hldef, abs_of_pos (by positivity)]; linarith
  have hμ0 : 0 ≤ μ := ext_nonneg hx hF0
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hpt : ∀ ω : Fin T → Pure α, (if μ + a * W < ext F (emp ω) then (1 : ℝ) else 0) ≤
      exp (l * T * ext F (emp ω)) * exp (-(l * T * (μ + a * W))) := by
    intro ω
    rw [← Real.exp_add]
    split_ifs with h
    · apply Real.one_le_exp
      have : 0 ≤ l * T * (ext F (emp ω) - (μ + a * W)) :=
        mul_nonneg (mul_nonneg (by positivity) hT0) (by linarith)
      linarith
    · exact (exp_pos _).le
  calc ∑ ω, weight x ω * (if μ + a * W < ext F (emp ω) then 1 else 0)
      ≤ ∑ ω, weight x ω * (exp (l * T * ext F (emp ω)) * exp (-(l * T * (μ + a * W)))) :=
        sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) (weight_nonneg hx ω)
    _ = (∑ ω, weight x ω * exp (l * T * ext F (emp ω))) * exp (-(l * T * (μ + a * W))) := by
        rw [Finset.sum_mul]; exact sum_congr rfl fun ω _ => by ring
    _ ≤ exp (T * (l * μ + l ^ 2 * μ)) * exp (-(l * T * (μ + a * W))) :=
        mul_le_mul_of_nonneg_right (mgf_emp hx hF0 hF1 hl) (exp_pos _).le
    _ ≤ exp (-(T * a ^ 2 * W / 4)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have : T * (l ^ 2 * μ) ≤ T * (l ^ 2 * W) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hμ (sq_nonneg l)) hT0
        simp only [l] at this ⊢
        nlinarith

/-- **Lemma 3.4, lower tail.** -/
lemma lower_tail {T : ℕ} [NeZero T] {x : Mixed α} (hx : Dist x) {F : Pure α → ℝ}
    (hF0 : ∀ s, 0 ≤ F s) (hF1 : ∀ s, F s ≤ 1) {W a : ℝ} (_hW : 0 < W) (hμ : ext F x ≤ W)
    (ha0 : 0 < a) (ha1 : a ≤ 1) :
    ∑ ω : Fin T → Pure α, weight x ω * (if ext F (emp ω) < ext F x - a * W then 1 else 0) ≤
      exp (-(T * a ^ 2 * W / 4)) := by
  set μ := ext F x
  set l := -(a / 2) with hldef
  have hl : |l| ≤ 1 := by rw [hldef, abs_neg, abs_of_pos (by positivity)]; linarith
  have hμ0 : 0 ≤ μ := ext_nonneg hx hF0
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hpt : ∀ ω : Fin T → Pure α, (if ext F (emp ω) < μ - a * W then (1 : ℝ) else 0) ≤
      exp (l * T * ext F (emp ω)) * exp (-(l * T * (μ - a * W))) := by
    intro ω
    rw [← Real.exp_add]
    split_ifs with h
    · apply Real.one_le_exp
      have : 0 ≤ (a / 2) * T * ((μ - a * W) - ext F (emp ω)) :=
        mul_nonneg (mul_nonneg (by positivity) hT0) (by linarith)
      simp only [l]
      linarith
    · exact (exp_pos _).le
  calc ∑ ω, weight x ω * (if ext F (emp ω) < μ - a * W then 1 else 0)
      ≤ ∑ ω, weight x ω * (exp (l * T * ext F (emp ω)) * exp (-(l * T * (μ - a * W)))) :=
        sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) (weight_nonneg hx ω)
    _ = (∑ ω, weight x ω * exp (l * T * ext F (emp ω))) * exp (-(l * T * (μ - a * W))) := by
        rw [Finset.sum_mul]; exact sum_congr rfl fun ω _ => by ring
    _ ≤ exp (T * (l * μ + l ^ 2 * μ)) * exp (-(l * T * (μ - a * W))) :=
        mul_le_mul_of_nonneg_right (mgf_emp hx hF0 hF1 hl) (exp_pos _).le
    _ ≤ exp (-(T * a ^ 2 * W / 4)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have : T * (l ^ 2 * μ) ≤ T * (l ^ 2 * W) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hμ (sq_nonneg l)) hT0
        simp only [l] at this ⊢
        nlinarith

/-! ## Deviation payoffs as extensions -/

/-- The involution exchanging the values `a` and `c` of player `i`. -/
def swapAt (i : ι) (a c : α i) (s : Pure α) : Pure α :=
  Function.update s i (Equiv.swap a c (s i))

lemma swapAt_involutive (i : ι) (a c : α i) : Function.Involutive (swapAt i a c) := by
  intro s
  funext j
  by_cases h : j = i
  · subst h; simp [swapAt]
  · simp [swapAt, Function.update_of_ne h]

/-- A deviation payoff is the extension of the function that ignores player `i`. -/
lemma ext_update (A : ι → Pure α → ℝ) {y : Mixed α} (hy : Dist y) (i : ι) (a : α i) :
    ext (fun s => A i (Function.update s i a)) y = dev A y i a := by
  let A' : ι → Pure α → ℝ := fun _ s => A i (Function.update s i a)
  have h1 : ext (fun s => A i (Function.update s i a)) y = devPay A' y i (y i) := by
    unfold ext devPay prob
    refine sum_congr rfl fun s _ => ?_
    rw [← Finset.mul_prod_erase univ (fun j => y j (s j)) (mem_univ i)]
    rfl
  have h2 : ∀ c, dev A' y i c = dev A y i a := by
    intro c
    let e := (swapAt_involutive i a c).toPerm
    unfold dev devPay
    rw [← Equiv.sum_comp e]
    refine sum_congr rfl fun s _ => ?_
    have hsi : e s i = Equiv.swap a c (s i) := by simp [e, swapAt]
    have hoth : others y i (e s) = others y i s := by
      unfold others
      refine prod_congr rfl fun j hj => ?_
      simp [e, swapAt, Function.update_of_ne (ne_of_mem_erase hj)]
    have hA' : A' i (e s) = A i (Function.update s i a) := by
      simp [A', e, swapAt]
    rw [hsi, hoth, hA']
    by_cases hs : s i = a
    · have : Function.update s i a = s := by rw [← hs]; simp
      simp [hs, this]
    · have hne : Equiv.swap a c (s i) ≠ c := by
        intro h
        apply hs
        have := congrArg (Equiv.swap a c) h
        simpa using this
      simp [hs, hne]
  rw [h1, devPay_eq_sum]
  simp only [h2]
  rw [← Finset.sum_mul, (hy i).2, one_mul]

/-! ## Positive scaling of each payoff function -/

lemma dev_scale (A : ι → Pure α → ℝ) (c : ι → ℝ) (x : Mixed α) (i : ι) (a : α i) :
    dev (fun j s => A j s / c j) x i a = dev A x i a / c i := by
  unfold dev devPay
  rw [Finset.sum_div]
  exact sum_congr rfl fun s _ => by ring

lemma pay_scale (A : ι → Pure α → ℝ) (c : ι → ℝ) (x : Mixed α) (i : ι) :
    pay (fun j s => A j s / c j) x i = pay A x i / c i := by
  unfold pay
  rw [Finset.sum_div]
  exact sum_congr rfl fun s _ => by ring

/-- The relative condition is invariant under positive scaling of each player's payoffs. -/
lemma relANE_of_scale {A : ι → Pure α → ℝ} {c : ι → ℝ} (hc : ∀ i, 0 < c i) {ε : ℝ}
    {x : Mixed α} (h : RelANE ε (fun j s => A j s / c j) x) : RelANE ε A x := by
  refine ⟨h.1, fun i a => ?_⟩
  have := h.2 i a
  rw [dev_scale, pay_scale] at this
  have hci := hc i
  rw [mul_div_assoc'] at this
  exact (div_le_div_iff_of_pos_right hci).mp this

/-! ## Main Theorem 1 -/

lemma ind_eq_zero_of_lt_one {P : Prop} [Decidable P] (h : (if P then (1 : ℝ) else 0) < 1) :
    ¬ P := by
  intro hp; simp [hp] at h

/-- **Main Theorem 1 (existence).** Let `k ≥ 2` players have nonnegative payoffs, and
let `N = ∑ᵢ (|αᵢ| + 1)`, which is at most `k (n+1)`. If
`64 ln(4N) ≤ T ε² v` with `v = (ε/(2(k-1)))^(k-1)`, then there are lists of common
length `T` whose uniform strategies form a relative `ε`-approximate Nash
equilibrium. Repetitions in the lists are allowed. -/
theorem empirical_ane [∀ i, Nonempty (α i)] {A : ι → Pure α → ℝ} (hA : ∀ i s, 0 ≤ A i s)
    (hk : 2 ≤ Fintype.card ι) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {T : ℕ} (hT0 : 0 < T)
    (hT : 64 * Real.log (4 * ∑ i, ((Fintype.card (α i) : ℝ) + 1)) ≤
      T * ε ^ 2 * (ε / (2 * ((Fintype.card ι : ℝ) - 1))) ^ (Fintype.card ι - 1)) :
    ∃ ω : Fin T → Pure α, RelANE ε A (emp ω) := by
  have : NeZero T := ⟨hT0.ne'⟩
  classical
  -- Normalization at a maximizing outcome of each player.
  have hmax : ∀ i, ∃ s, ∀ r, A i r ≤ A i s := fun i => by
    obtain ⟨s, -, hs⟩ := Finset.exists_max_image univ (A i) univ_nonempty
    exact ⟨s, fun r => hs r (mem_univ r)⟩
  choose a ha using hmax
  let c : ι → ℝ := fun i => if A i (a i) = 0 then 1 else A i (a i)
  have hc : ∀ i, 0 < c i := fun i => by
    by_cases h : A i (a i) = 0
    · simp [c, h]
    · simp only [c, h, ite_false]; exact lt_of_le_of_ne (hA i (a i)) (Ne.symm h)
  let B : ι → Pure α → ℝ := fun j s => A j s / c j
  have hB0 : ∀ i s, 0 ≤ B i s := fun i s => div_nonneg (hA i s) (hc i).le
  have hB1 : ∀ i s, B i s ≤ 1 := fun i s => by
    simp only [B]
    rw [div_le_one (hc i)]
    by_cases h : A i (a i) = 0
    · have := ha i s; simp only [c, h, ite_true]; linarith
    · simp only [c, h, ite_false]; exact ha i s
  have hnorm : Normalized B a := fun i => by
    by_cases h : A i (a i) = 0
    · left; intro s
      have h1 := ha i s; have h2 := hA i s
      simp only [B, c, h, ite_true, div_one]; linarith
    · right; simp only [B, c, h, ite_false]; rw [div_self h]
  suffices hB : ∃ ω : Fin T → Pure α, RelANE ε B (emp ω) by
    obtain ⟨ω, h⟩ := hB
    exact ⟨ω, relANE_of_scale hc h⟩
  -- Reservation with t = ε/2 and the reserves of (3.3).
  set t := ε / 2 with htdef
  obtain ⟨p, hp, -, hx⟩ := reserve hB0 (anchorRes_dist a hk) (t := t) (by positivity)
    (by linarith)
  set x := mixP t p (anchorRes a)
  have hxd : Dist x := hx.1
  have hres : ∀ j d, t * anchorRes a j d ≤ x j d := fun j d =>
    mix_lower (by linarith) (hp j) (anchorRes a j) d
  set k := Fintype.card ι
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  set v := (ε / (2 * ((k : ℝ) - 1))) ^ (k - 1) with hvdef
  have hvt : (t / ((k : ℝ) - 1)) ^ (k - 1) = v := by
    rw [hvdef, htdef]; congr 1; field_simp
  have hvpos : 0 < v := by positivity
  -- The scales W i.
  let M : ι → ℝ := fun i => univ.sup' univ_nonempty (dev B x i)
  let W : ι → ℝ := fun i => max (M i) v
  have hWpos : ∀ i, 0 < W i := fun i => lt_of_lt_of_le hvpos (le_max_right _ _)
  have hdevM : ∀ i d, dev B x i d ≤ M i := fun i d => le_sup' (dev B x i) (mem_univ d)
  have hdevW : ∀ i d, dev B x i d ≤ W i := fun i d => (hdevM i d).trans (le_max_left _ _)
  have hpayW : ∀ i, pay B x i ≤ W i := fun i => by
    rw [pay_eq_avg]; exact avg_le_max (hxd i) (hdevW i)
  -- The functions of the union bound.
  set e := ε / 4 with hedef
  let Fd : ∀ i, α i → Pure α → ℝ := fun i d s => B i (Function.update s i d)
  let up : (Pure α → ℝ) → ℝ → (Fin T → Pure α) → ℝ :=
    fun F w ω => if ext F x + e * w < ext F (emp ω) then 1 else 0
  let lo : (Pure α → ℝ) → ℝ → (Fin T → Pure α) → ℝ :=
    fun F w ω => if ext F (emp ω) < ext F x - e * w then 1 else 0
  let S : (Fin T → Pure α) → ℝ := fun ω =>
    ∑ i, ((∑ d, (up (Fd i d) (W i) ω + lo (Fd i d) (W i) ω)) + (up (B i) (W i) ω + lo (B i) (W i) ω))
  set E := exp (-(T * ε ^ 2 * v / 64)) with hEdef
  have hbound : ∀ i (F : Pure α → ℝ), (∀ s, 0 ≤ F s) → (∀ s, F s ≤ 1) → ext F x ≤ W i →
      ∑ ω, weight x ω * (up F (W i) ω + lo F (W i) ω) ≤ 2 * E := by
    intro i F h0 h1 hμ
    have hu := upper_tail (T := T) hxd h0 h1 (hWpos i) hμ (a := e) (by positivity) (by linarith)
    have hl := lower_tail (T := T) hxd h0 h1 (hWpos i) hμ (a := e) (by positivity) (by linarith)
    have hmono : exp (-(T * e ^ 2 * W i / 4)) ≤ E := by
      apply exp_le_exp.mpr
      have hT' : (0 : ℝ) ≤ T * ε ^ 2 := by positivity
      have : T * ε ^ 2 * v ≤ T * ε ^ 2 * W i :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) hT'
      rw [hedef]; nlinarith
    simp only [mul_add, sum_add_distrib]
    exact (add_le_add hu hl).trans (by linarith)
  set N := ∑ i, ((Fintype.card (α i) : ℝ) + 1) with hNdef
  have hES : ∑ ω, weight x ω * S ω ≤ 2 * E * N := by
    simp only [S, Finset.mul_sum, mul_add]
    rw [Finset.sum_comm, hNdef, Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [Finset.sum_add_distrib]
    have hdev : ∀ d, ∑ ω, weight x ω * (up (Fd i d) (W i) ω + lo (Fd i d) (W i) ω) ≤ 2 * E :=
      fun d => hbound i (Fd i d) (fun s => hB0 i _) (fun s => hB1 i _)
        (by rw [ext_update B hxd]; exact hdevW i d)
    have hpay := hbound i (B i) (hB0 i) (hB1 i) (hpayW i)
    have h1 : ∑ ω, ∑ d, (weight x ω * up (Fd i d) (W i) ω + weight x ω * lo (Fd i d) (W i) ω) ≤
        (Fintype.card (α i) : ℝ) * (2 * E) := by
      rw [Finset.sum_comm]
      calc ∑ d, ∑ ω, (weight x ω * up (Fd i d) (W i) ω + weight x ω * lo (Fd i d) (W i) ω)
          ≤ ∑ _d : α i, 2 * E := sum_le_sum fun d _ => by
            simpa [mul_add, sum_add_distrib] using hdev d
        _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
    have h2 : ∑ ω, (weight x ω * up (B i) (W i) ω + weight x ω * lo (B i) (W i) ω) ≤ 2 * E := by
      simpa [mul_add, sum_add_distrib] using hpay
    linarith
  -- The union bound is below one half.
  have hN1 : 1 ≤ N := by
    obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    calc (1 : ℝ) ≤ (Fintype.card (α i) : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (α i))]
      _ ≤ N := Finset.single_le_sum (f := fun i => (Fintype.card (α i) : ℝ) + 1)
          (fun j _ => by positivity) (mem_univ i)
  have hElog : E ≤ 1 / (4 * N) := by
    rw [hEdef]
    have : Real.log (4 * N) ≤ T * ε ^ 2 * v / 64 := by
      rw [hvdef]; linarith
    calc exp (-(T * ε ^ 2 * v / 64)) ≤ exp (-Real.log (4 * N)) := exp_le_exp.mpr (by linarith)
      _ = 1 / (4 * N) := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
  have hES' : ∑ ω, weight x ω * S ω < 1 := by
    have : 2 * E * N ≤ 1 / 2 := by
      calc 2 * E * N ≤ 2 * (1 / (4 * N)) * N := by
            apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
        _ = 1 / 2 := by field_simp; ring
    linarith
  -- Some list profile avoids every bad event.
  have hS : ∃ ω, S ω < 1 := by
    by_contra hne
    push Not at hne
    have : (1 : ℝ) ≤ ∑ ω, weight x ω * S ω :=
      calc (1 : ℝ) = ∑ ω, weight x ω := (sum_weight hxd).symm
        _ ≤ ∑ ω, weight x ω * S ω :=
          sum_le_sum fun ω _ => le_mul_of_one_le_right (weight_nonneg hxd ω) (hne ω)
    linarith
  obtain ⟨ω, hω⟩ := hS
  have hind : ∀ {P : Prop} [Decidable P], 0 ≤ (if P then (1 : ℝ) else 0) := fun {P} _ => by
    split <;> norm_num
  have hupnn : ∀ F w, 0 ≤ up F w ω := fun F w => hind
  have hlonn : ∀ F w, 0 ≤ lo F w ω := fun F w => hind
  have hterm : ∀ i, (∑ d, (up (Fd i d) (W i) ω + lo (Fd i d) (W i) ω)) +
      (up (B i) (W i) ω + lo (B i) (W i) ω) < 1 := fun i =>
    lt_of_le_of_lt (Finset.single_le_sum (f := fun i => (∑ d, (up (Fd i d) (W i) ω +
      lo (Fd i d) (W i) ω)) + (up (B i) (W i) ω + lo (B i) (W i) ω))
      (fun j _ => add_nonneg (sum_nonneg fun d _ => add_nonneg (hupnn _ _) (hlonn _ _))
        (add_nonneg (hupnn _ _) (hlonn _ _))) (mem_univ i)) hω
  have hdsum : ∀ i d, up (Fd i d) (W i) ω < 1 := fun i d => by
    have h1 := hterm i
    have h2 : up (Fd i d) (W i) ω ≤ ∑ d, (up (Fd i d) (W i) ω + lo (Fd i d) (W i) ω) :=
      (le_add_of_nonneg_right (hlonn _ _)).trans (Finset.single_le_sum
        (f := fun d => up (Fd i d) (W i) ω + lo (Fd i d) (W i) ω)
        (fun d _ => add_nonneg (hupnn _ _) (hlonn _ _)) (mem_univ d))
    have h3 := add_nonneg (hupnn (B i) (W i)) (hlonn (B i) (W i))
    linarith
  have hlpay : ∀ i, lo (B i) (W i) ω < 1 := fun i => by
    have h1 := hterm i
    have h2 := sum_nonneg fun d (_ : d ∈ univ) => add_nonneg (hupnn (Fd i d) (W i)) (hlonn (Fd i d) (W i))
    have h3 := hupnn (B i) (W i)
    linarith
  -- The deterministic conclusion.
  have hy : Dist (emp ω) := emp_dist hT0 ω
  refine ⟨ω, hy, fun i d => ?_⟩
  rcases hnorm i with hz | hone
  · rw [dev_zero hz, mul_zero, pay_eq_avg]
    exact avg_nonneg (hy i) fun c => le_of_eq (dev_zero hz _ c).symm
  have hfloor := floor_of_reserve hB0 a hk (by positivity : (0 : ℝ) ≤ t) hxd hres i
  rw [hvt] at hfloor
  have hMv : v ≤ M i :=
    calc v ≤ v * B i (a i) := le_mul_of_one_le_right hvpos.le hone
      _ ≤ dev B x i (a i i) := hfloor
      _ ≤ M i := hdevM i _
  have hWM : W i = M i := max_eq_left hMv
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup' univ_nonempty (dev B x i)
  have hpayx : (1 - t) * M i ≤ pay B x i := by
    have := hx.2 i m
    rw [← hm] at this
    exact this
  have hup := ind_eq_zero_of_lt_one (hdsum i d)
  have hlo := ind_eq_zero_of_lt_one (hlpay i)
  push Not at hup hlo
  rw [ext_update B hxd, ext_update B hy] at hup
  change ext (B i) x - e * W i ≤ pay B (emp ω) i at hlo
  rw [← pay_eq_ext] at hlo
  rw [hWM] at hup hlo
  have hdx := hdevM i d
  have hM0 : 0 ≤ M i := hvpos.le.trans hMv
  have : (1 - ε) * dev B (emp ω) i d ≤ (1 - ε) * (M i + e * M i) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have key : (1 - ε) * (M i + e * M i) ≤ (1 - t) * M i - e * M i := by
    rw [htdef, hedef]
    nlinarith [mul_nonneg (sq_nonneg ε) hM0]
  linarith

/-- **Main Theorem 1, explicit length.** With at most `n` actions per player, lists of
any common length `T ≥ 64 ln(4k(n+1)) / (ε² v)`, `v = (ε/(2(k-1)))^(k-1)`, suffice. -/
theorem empirical_ane_length [∀ i, Nonempty (α i)] {A : ι → Pure α → ℝ}
    (hA : ∀ i s, 0 ≤ A i s) (hk : 2 ≤ Fintype.card ι) {n : ℕ}
    (hn : ∀ i, Fintype.card (α i) ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {T : ℕ}
    (hT0 : 0 < T)
    (hT : 64 * Real.log (4 * (Fintype.card ι * (n + 1))) ≤
      T * ε ^ 2 * (ε / (2 * ((Fintype.card ι : ℝ) - 1))) ^ (Fintype.card ι - 1)) :
    ∃ ω : Fin T → Pure α, RelANE ε A (emp ω) := by
  refine empirical_ane hA hk hε0 hε1 hT0 (le_trans ?_ hT)
  have hN : ∑ i, ((Fintype.card (α i) : ℝ) + 1) ≤ Fintype.card ι * (n + 1) := by
    calc ∑ i, ((Fintype.card (α i) : ℝ) + 1) ≤ ∑ _i : ι, ((n : ℝ) + 1) :=
          sum_le_sum fun i _ => by have := hn i; exact_mod_cast (by omega : Fintype.card (α i) + 1 ≤ n + 1)
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  have hpos : 0 < ∑ i, ((Fintype.card (α i) : ℝ) + 1) := by
    obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum
      (f := fun i => (Fintype.card (α i) : ℝ) + 1) (fun j _ => by positivity) (mem_univ i))
  have := Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hN (by norm_num : (0:ℝ) ≤ 4))
  linarith

/-- The enumeration in Main Theorem 1 inspects at most `n^(kT)` list profiles. -/
lemma card_lists_le {n : ℕ} (hn : ∀ i, Fintype.card (α i) ≤ n) (T : ℕ) :
    Fintype.card (Fin T → Pure α) ≤ n ^ (Fintype.card ι * T) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_pi, pow_mul]
  refine Nat.pow_le_pow_left ?_ T
  calc ∏ i, Fintype.card (α i) ≤ ∏ _i : ι, n := Finset.prod_le_prod fun i _ => hn i
    _ = n ^ Fintype.card ι := by rw [prod_const, card_univ]

end Lemmata.RelativeNash.Multi

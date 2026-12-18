module

public import Lemmata.BoundedIndependence.LPPCP.Rank
public import Mathlib

/-!
# The necessary precision profile (Proposition 7.1 of the companion paper)

A strong local gap reduction `S = P ∘ (F(E) - c) + R` with `F - c ≥ g` yields, for every `k`, an
excess `D = P ∘ D₀` with `D ≤ g⁻¹ e^{-2kg²} S`, where `Z = E(J/k - c)₊` and `D₀ = E(c - J/k)₊` for a
binomial count `J ~ Bin(k, F)`; both are sums of `k+1` row scalings of products `F^j (1-F)^(k-j)`.
The tail bound is Hoeffding's, through Hoeffding's lemma for one Bernoulli variable.
-/

@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence
open Finset Real MeasureTheory ProbabilityTheory

namespace Paper.Profile

/-- **Hoeffding's lemma for a Bernoulli variable.** -/
lemma hoeffding_bernoulli {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (t : ℝ) :
    (1 - q) * exp (-(t * q)) + q * exp (t * (1 - q)) ≤ exp (t^2 / 8) := by
  set qq : NNReal := ⟨q, hq0⟩
  have hqq : qq ≤ 1 := hq1
  set μ := (PMF.bernoulli qq hqq).toMeasure
  let X : Bool → ℝ := fun b => if b then 1 else 0
  have hm : AEMeasurable X μ := (measurable_of_finite X).aemeasurable
  have hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (0:ℝ) 1 :=
    Filter.Eventually.of_forall fun b => by cases b <;> simp [X]
  have hs := hasSubgaussianMGF_of_mem_Icc hm hb
  have hmgf := hs.mgf_le t
  have hpt (b : Bool) : ((PMF.bernoulli qq hqq) b).toReal = if b then q else 1 - q := by
    rw [PMF.bernoulli_apply]
    cases b
    · simp only [cond_false, Bool.false_eq_true, if_false, ENNReal.coe_toReal]
      rw [NNReal.coe_sub hqq]; simp only [NNReal.coe_one, qq]; rfl
    · simp only [cond_true, if_true, ENNReal.coe_toReal, qq]; rfl
  have hint : μ[X] = q := by
    simp only [μ]; rw [PMF.integral_eq_sum, Fintype.sum_bool]; simp [hpt, X]
  have hlhs : mgf (fun ω => X ω - μ[X]) μ t =
      (1 - q) * exp (-(t * q)) + q * exp (t * (1 - q)) := by
    simp only [mgf, hint, μ]
    rw [PMF.integral_eq_sum, Fintype.sum_bool]
    simp [hpt, X]; ring_nf
  have hrhs : ((‖(1:ℝ) - 0‖₊ / 2) ^ 2 : NNReal) * t^2 / 2 = t^2 / 8 := by
    simp; ring
  rw [hlhs] at hmgf
  calc _ ≤ exp (((‖(1:ℝ) - 0‖₊ / 2) ^ 2 : NNReal) * t^2 / 2) := hmgf
    _ = exp (t^2 / 8) := by rw [hrhs]

/-- The binomial weights. -/
def bern (k j : ℕ) (q : ℝ) : ℝ := (k.choose j) * q^j * (1 - q)^(k - j)

lemma bern_nn {k j : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : 0 ≤ bern k j q := by
  unfold bern; have : 0 ≤ 1 - q := by linarith
  positivity

lemma bern_sum (k : ℕ) (q : ℝ) : ∑ j ∈ range (k+1), bern k j q = 1 := by
  have h := congrArg (Polynomial.eval q) (bernsteinPolynomial.sum ℝ k)
  simpa [Polynomial.eval_finsetSum, bernsteinPolynomial, bern, mul_comm, mul_assoc,
    mul_left_comm] using h

lemma bern_mean (k : ℕ) (q : ℝ) : ∑ j ∈ range (k+1), (j:ℝ) * bern k j q = k * q := by
  have h := congrArg (Polynomial.eval q) (bernsteinPolynomial.sum_smul ℝ k)
  simpa [Polynomial.eval_finsetSum, bernsteinPolynomial, bern, nsmul_eq_mul, mul_comm,
    mul_assoc, mul_left_comm] using h

/-- **Hoeffding's lower tail** for a binomial count. -/
lemma binom_tail {q g : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hg : 0 < g) (k : ℕ) :
    ∑ j ∈ range (k+1), (if (j:ℝ) ≤ k * (q - g) then bern k j q else 0) ≤ exp (-(2 * k * g^2)) := by
  set lam := 4 * g
  have hlam : 0 ≤ lam := by positivity
  have hterm (j : ℕ) : (if (j:ℝ) ≤ k * (q - g) then bern k j q else 0) ≤
      bern k j q * exp (lam * (k * (q - g) - j)) := by
    split_ifs with h
    · have : 1 ≤ exp (lam * (k * (q - g) - j)) := one_le_exp (mul_nonneg hlam (by linarith))
      nlinarith [bern_nn (k := k) (j := j) hq0 hq1]
    · exact mul_nonneg (bern_nn hq0 hq1) (exp_pos _).le
  have hsum : ∑ j ∈ range (k+1), bern k j q * exp (lam * (k * (q - g) - j)) =
      exp (lam * (k * (q - g))) * (q * exp (-lam) + (1 - q))^k := by
    rw [add_pow, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    simp only [bern]
    rw [mul_pow, ← exp_nat_mul, show lam * (k * (q - g) - j) = lam * (k * (q - g)) + j * (-lam)
      by ring, exp_add]
    ring
  have hhoef : q * exp (-lam) + (1 - q) ≤ exp (-(lam * q) + lam^2 / 8) := by
    have h := hoeffding_bernoulli hq0 hq1 (-lam)
    have e1 : exp (-(lam * q)) * ((1 - q) * exp (-(-lam * q))) = 1 - q := by
      rw [mul_left_comm, ← exp_add]; simp
    have e2 : exp (-(lam * q)) * (q * exp (-lam * (1 - q))) = q * exp (-lam) := by
      rw [mul_left_comm, ← exp_add]; congr 2; ring
    have he : q * exp (-lam) + (1 - q) =
        exp (-(lam * q)) * ((1 - q) * exp (-(-lam * q)) + q * exp (-lam * (1 - q))) := by
      rw [mul_add, e1, e2]; ring
    rw [he, exp_add]
    rw [neg_sq] at h
    exact mul_le_mul_of_nonneg_left h (exp_pos _).le
  calc _ ≤ ∑ j ∈ range (k+1), bern k j q * exp (lam * (k * (q - g) - j)) := sum_le_sum fun j _ => hterm j
    _ = exp (lam * (k * (q - g))) * (q * exp (-lam) + (1 - q))^k := hsum
    _ ≤ exp (lam * (k * (q - g))) * (exp (-(lam * q) + lam^2 / 8))^k := by
        gcongr
    _ = exp (-(2 * k * g^2)) := by
        rw [← exp_nat_mul, ← exp_add]; congr 1; simp only [lam]; ring

/-- Powers of a matrix of bounded nonnegative rank. -/
lemma rank_pow {X Y : Type} {G : X → Y → ℝ} {p : ℕ} (hp : LPPCP.RankLE G p) (j : ℕ) :
    LPPCP.RankLE (fun x y => G x y ^ j) (p^j) := by
  induction j with
  | zero => simpa using LPPCP.RankLE.const (X := X) (Y := Y) (zero_le_one : (0:ℝ) ≤ 1)
  | succ j ih => simpa [pow_succ] using ih.mul hp

/-- **Proposition 7.1 of the companion paper (necessary precision profile).** Let
`S = P ∘ (G - c) + R` with `0 ≤ G ≤ 1`, `c ≤ 1`, `G - c ≥ g > 0`, `rank₊ P ≤ a`, `rank₊ R ≤ b`, and
let `p` bound both `rank₊ G` and `rank₊ (1 - G)`. For each integer `k ≥ 1` there is `D ≥ 0` with
`D ≤ g⁻¹ e^{-2kg²} S` and `rank₊(S + D), rank₊ D ≤ b + a (k+1) p^k`. -/
theorem precision_profile {X Y : Type} {S P R G : X → Y → ℝ} {c : X → ℝ} {g : ℝ} (hg : 0 < g)
    (hG : ∀ x y, 0 ≤ G x y ∧ G x y ≤ 1) (hc : ∀ x, c x ≤ 1) (hgap : ∀ x y, g ≤ G x y - c x)
    (hid : ∀ x y, S x y = P x y * (G x y - c x) + R x y) {a b p : ℕ}
    (hP : LPPCP.RankLE P a) (hR : LPPCP.RankLE R b) (hp : LPPCP.RankLE G p)
    (hp' : LPPCP.RankLE (fun x y => 1 - G x y) p) {k : ℕ} (hk : 1 ≤ k) :
    ∃ D : X → Y → ℝ, (∀ x y, 0 ≤ D x y ∧ D x y ≤ g⁻¹ * exp (-(2 * k * g^2)) * S x y) ∧
      LPPCP.RankLE (fun x y => S x y + D x y) (b + a * ((k+1) * p^k)) ∧
      LPPCP.RankLE D (b + a * ((k+1) * p^k)) := by
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk
  have nn {T : X → Y → ℝ} {r : ℕ} (ht : LPPCP.RankLE T r) (x y) : 0 ≤ T x y := by
    obtain ⟨I, _, _, ⟨F⟩⟩ := ht; rw [F.expand]
    exact sum_nonneg fun i _ => mul_nonneg (F.left_nn i x) (F.right_nn i y)
  let Z : X → Y → ℝ := fun x y =>
    ∑ j ∈ range (k+1), max ((j:ℝ)/k - c x) 0 * bern k j (G x y)
  let D₀ : X → Y → ℝ := fun x y =>
    ∑ j ∈ range (k+1), max (c x - (j:ℝ)/k) 0 * bern k j (G x y)
  -- the ranks of the two expectations
  have hterm (f : X → ℕ → ℝ) (hf : ∀ x j, 0 ≤ f x j) :
      LPPCP.RankLE (fun x y => ∑ j ∈ range (k+1), f x j * bern k j (G x y)) ((k+1) * p^k) := by
    have h := LPPCP.RankLE.sum (range (k+1)) (fun j x y => f x j * bern k j (G x y))
      (fun _ => p^k) (fun j hj => by
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
        have hb : LPPCP.RankLE (fun x y => bern k j (G x y)) (p^k) := by
          have h1 := ((rank_pow hp j).mul (rank_pow hp' (k - j))).scale
            (Nat.cast_nonneg (k.choose j) : (0:ℝ) ≤ (k.choose j : ℝ))
          rw [← pow_add, Nat.add_sub_cancel' hjk] at h1
          simpa [bern, mul_assoc] using h1
        simpa using (LPPCP.RankLE.one (fun x => f x j) (fun _ : Y => (1:ℝ)) (fun x => hf x j)
          (fun _ => zero_le_one)).mul hb)
    simpa [sum_const, card_range] using h
  have hZ := hterm (fun x j => max ((j:ℝ)/k - c x) 0) (fun x j => le_max_right _ _)
  have hD₀ := hterm (fun x j => max (c x - (j:ℝ)/k) 0) (fun x j => le_max_right _ _)
  -- `Z - D₀ = G - c`
  have hdiff (x : X) (y : Y) : Z x y - D₀ x y = G x y - c x := by
    simp only [Z, D₀, ← sum_sub_distrib, ← sub_mul]
    have h1 (j : ℕ) : max ((j:ℝ)/k - c x) 0 - max (c x - (j:ℝ)/k) 0 = (j:ℝ)/k - c x := by
      rcases le_total ((j:ℝ)/k) (c x) with h | h
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    simp only [h1, sub_mul, sum_sub_distrib, ← sum_mul, bern_sum, div_mul_eq_mul_div, ← sum_div,
      bern_mean]
    field_simp
    rw [← Finset.mul_sum, bern_sum, mul_one]
  refine ⟨fun x y => P x y * D₀ x y, fun x y => ⟨?_, ?_⟩, ?_, ?_⟩
  · exact mul_nonneg (nn hP x y) (sum_nonneg fun j _ =>
      mul_nonneg (le_max_right _ _) (bern_nn (hG x y).1 (hG x y).2))
  · -- the excess is exponentially small
    have hD : D₀ x y ≤ exp (-(2 * k * g^2)) := by
      refine le_trans ?_ (binom_tail (hG x y).1 (hG x y).2 hg k)
      refine sum_le_sum fun j _ => ?_
      have hb0 := bern_nn (k := k) (j := j) (hG x y).1 (hG x y).2
      split_ifs with h
      · have : max (c x - (j:ℝ)/k) 0 ≤ 1 := by
          apply max_le _ zero_le_one
          have : (0:ℝ) ≤ (j:ℝ)/k := by positivity
          linarith [hc x]
        nlinarith
      · have hlt : c x < (j:ℝ)/k := by
          rw [lt_div_iff₀ (by linarith)]
          push_neg at h
          nlinarith [hgap x y]
        rw [max_eq_right (by linarith)]; simp
    have hgP : g * P x y ≤ S x y := by
      rw [hid]; nlinarith [nn hP x y, nn hR x y, hgap x y]
    have hP0 := nn hP x y
    calc P x y * D₀ x y ≤ P x y * exp (-(2 * k * g^2)) := mul_le_mul_of_nonneg_left hD hP0
      _ ≤ (S x y / g) * exp (-(2 * k * g^2)) := by
          gcongr; rw [le_div_iff₀ hg]; linarith
      _ = g⁻¹ * exp (-(2 * k * g^2)) * S x y := by ring
  · -- `S + D = P ∘ Z + R`
    have he : (fun x y => S x y + P x y * D₀ x y) = (fun x y => P x y * Z x y + R x y) := by
      funext x y; rw [hid, ← sub_eq_iff_eq_add.mpr (hdiff x y).symm]; ring
    rw [he]
    exact ((hP.mul hZ).add hR).mono (by rw [add_comm])
  · exact (hP.mul hD₀).mono (Nat.le_add_left _ _)

/-- **Proposition 7.1, polynomial case.** If the ranks of `P`, `R`, `G` and `1 - G` are at most
`n^e`, `n ≥ 2`, then for every `0 < ε ≤ 1` there is `0 ≤ D ≤ ε S` with both ranks at most
`n^(c (1 + log(1/ε)))`, where `c` depends only on `e` and `g`. -/
theorem precision_polynomial {X Y : Type} {S P R G : X → Y → ℝ} {c : X → ℝ} {g : ℝ} (hg : 0 < g)
    (hG : ∀ x y, 0 ≤ G x y ∧ G x y ≤ 1) (hc : ∀ x, c x ≤ 1) (hgap : ∀ x y, g ≤ G x y - c x)
    (hid : ∀ x y, S x y = P x y * (G x y - c x) + R x y) {n e : ℕ} (hn : 2 ≤ n)
    (hP : LPPCP.RankLE P (n^e)) (hR : LPPCP.RankLE R (n^e)) (hp : LPPCP.RankLE G (n^e))
    (hp' : LPPCP.RankLE (fun x y => 1 - G x y) (n^e)) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let C := ((e:ℝ) + 1) * (3 + |log g| / (2 * g^2) + 1 / (2 * g^2))
    ∃ D : X → Y → ℝ, (∀ x y, 0 ≤ D x y ∧ D x y ≤ ε * S x y) ∧
      LPPCP.RankLE (fun x y => S x y + D x y) ⌊(n:ℝ)^(C * (1 + log (1/ε)))⌋₊ ∧
      LPPCP.RankLE D ⌊(n:ℝ)^(C * (1 + log (1/ε)))⌋₊ := by
  intro C
  set L := log (1/ε) with hL
  have hL0 : 0 ≤ L := log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  set x := log (1/(g*ε)) / (2 * g^2) with hx
  set k := max 1 ⌈x⌉₊ with hk
  have hk1 : 1 ≤ k := le_max_left _ _
  obtain ⟨D, hD, hSD, hDr⟩ := precision_profile hg hG hc hgap hid hP hR hp hp' hk1
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  -- the excess
  have hsmall : g⁻¹ * exp (-(2 * k * g^2)) ≤ ε := by
    have hkx : x ≤ k := (Nat.le_ceil x).trans (by exact_mod_cast le_max_right 1 ⌈x⌉₊)
    have h1 : log (1/(g*ε)) ≤ 2 * k * g^2 := by
      have := mul_le_mul_of_nonneg_left hkx (by positivity : (0:ℝ) ≤ 2 * g^2)
      rw [hx, mul_div_cancel₀ _ (by positivity)] at this; linarith
    have h2 : exp (-(2 * k * g^2)) ≤ g * ε := by
      calc exp (-(2 * k * g^2)) ≤ exp (-log (1/(g*ε))) := exp_le_exp.mpr (by linarith)
        _ = g * ε := by rw [exp_neg, exp_log (by positivity)]; field_simp
    rw [inv_mul_le_iff₀ hg]; linarith
  -- the rank budget
  have hbudget : ((n^e + n^e * ((k+1) * (n^e)^k) : ℕ) : ℝ) ≤ (n:ℝ)^(C * (1 + L)) := by
    have hk2 : k + 1 ≤ n^k := by
      calc k + 1 ≤ 2^k := Nat.lt_two_pow_self
        _ ≤ n^k := Nat.pow_le_pow_left hn k
    have hnat : n^e + n^e * ((k+1) * (n^e)^k) ≤ n^((e+1)*(k+1)) := by
      have h1 : n^e * ((k+1) * (n^e)^k) ≤ n^e * (n^k * (n^e)^k) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hk2)
      have h2 : n^e * (n^k * (n^e)^k) = n^(e + k + e*k) := by ring
      have h3 : n^e ≤ n^(e + k + e*k) := Nat.pow_le_pow_right (by omega) (by omega)
      have h4 : 2 * n^(e + k + e*k) ≤ n^((e+1)*(k+1)) := by
        rw [show (e+1)*(k+1) = (e + k + e*k) + 1 by ring, pow_succ]
        have := Nat.mul_le_mul_left (n^(e + k + e*k)) hn
        linarith
      omega
    have hexp : (((e+1)*(k+1) : ℕ) : ℝ) ≤ C * (1 + L) := by
      have hkb : (k:ℝ) ≤ max x 0 + 1 := by
        rcases le_or_gt (k:ℝ) 1 with h | h
        · linarith [le_max_right x 0]
        · have hk' : k = ⌈x⌉₊ := by
            rcases le_total 1 ⌈x⌉₊ with h' | h'
            · simp [hk, max_eq_right h']
            · exfalso; have : k = 1 := by simp [hk, max_eq_left h']
              rw [this] at h; norm_num at h
          rw [hk']
          rcases le_or_gt x 0 with hx0 | hx0
          · have : ⌈x⌉₊ = 0 := Nat.ceil_eq_zero.mpr hx0
            rw [this]; simp only [Nat.cast_zero]; linarith [le_max_right x 0]
          · have := Nat.ceil_lt_add_one hx0.le; linarith [le_max_left x 0]
      have hxb : max x 0 ≤ |log g| / (2 * g^2) + L / (2 * g^2) := by
        apply max_le _ (by positivity)
        rw [hx, one_div, log_inv, log_mul hg.ne' hε.ne', neg_add, add_div]
        have hLe : -log ε = L := by rw [hL, one_div, log_inv]
        rw [hLe]
        have hg2' : 0 < 2 * g^2 := by positivity
        have : -log g / (2 * g^2) ≤ |log g| / (2 * g^2) :=
          div_le_div_of_nonneg_right (neg_le_abs (log g)) hg2'.le
        linarith
      have hg2 : 0 < 2 * g^2 := by positivity
      push_cast
      have hC : C * (1 + L) = ((e:ℝ) + 1) * ((3 + |log g| / (2 * g^2) + 1 / (2 * g^2)) * (1 + L)) := by
        simp only [C]; ring
      rw [hC]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h1 : (k:ℝ) + 1 ≤ 2 + |log g| / (2 * g^2) + L / (2 * g^2) := by linarith
      have h2 : L / (2 * g^2) ≤ (1 / (2 * g^2)) * (1 + L) := by
        rw [div_eq_mul_one_div, mul_comm]; gcongr; linarith
      have h3 : (2:ℝ) + |log g| / (2 * g^2) ≤ (3 + |log g| / (2 * g^2)) * (1 + L) := by
        nlinarith [abs_nonneg (log g), div_nonneg (abs_nonneg (log g)) hg2.le]
      nlinarith
    calc ((n^e + n^e * ((k+1) * (n^e)^k) : ℕ) : ℝ) ≤ ((n^((e+1)*(k+1)) : ℕ) : ℝ) := by
          exact_mod_cast hnat
      _ = (n:ℝ)^((((e+1)*(k+1) : ℕ)) : ℝ) := by rw [rpow_natCast]; push_cast; ring
      _ ≤ (n:ℝ)^(C * (1 + L)) := rpow_le_rpow_of_exponent_le (by linarith) hexp
  have hfl : n^e + n^e * ((k+1) * (n^e)^k) ≤ ⌊(n:ℝ)^(C * (1 + L))⌋₊ :=
    Nat.le_floor hbudget
  refine ⟨D, fun x y => ⟨(hD x y).1, ?_⟩, hSD.mono hfl, hDr.mono hfl⟩
  have hS : 0 ≤ S x y := by
    have := (hD x y).2; have h0 := (hD x y).1
    by_contra hneg; push_neg at hneg
    have : g⁻¹ * exp (-(2 * k * g^2)) * S x y < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hneg
    linarith
  calc D x y ≤ g⁻¹ * exp (-(2 * k * g^2)) * S x y := (hD x y).2
    _ ≤ ε * S x y := mul_le_mul_of_nonneg_right hsmall hS

end Paper.Profile

end Lemmata.BoundedIndependence

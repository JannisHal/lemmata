module

public import Lemmata.BoundedIndependence.Paper.Affine
public import Mathlib

/-!
# Two separations on the full Boolean cube (Theorems 7.4 and 7.5 of the companion paper)
-/

@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence
open Finset Real Filter Topology

namespace Paper.Separations
open Precision

/-- A lower bound `L ≤ log(1 + 2r)` for every nonnegative factorization with `r` terms bounds the
nonnegative rank from below by `(e^L - 1)/2`. -/
lemma rank_ge {X Y : Type} (M : X → Y → ℝ) (L : ℝ)
    (h : ∀ (ι : Type) [Fintype ι] (A : ι → X → ℝ) (B : ι → Y → ℝ), (∀ l x, 0 ≤ A l x) →
      (∀ l y, 0 ≤ B l y) → (∀ x y, M x y = ∑ l, A l x * B l y) →
      L ≤ log (1 + 2 * Fintype.card ι)) :
    (⌈(exp L - 1)/2⌉₊ : ℕ∞) ≤ Lemmata.ExtendedFormulations.nonnegRank (M : Matrix X Y ℝ) := by
  apply Lemmata.ExtendedFormulations.enat_le_of_forall_nat
  intro r hr
  obtain ⟨I, _, hI, ⟨F⟩⟩ := LemmataBridge.rankLE_iff.mpr hr
  have hL := h I F.left F.right F.left_nn F.right_nn F.expand
  have hI' : (Fintype.card I : ℝ) ≤ r := by exact_mod_cast hI
  have h1 : exp L ≤ 1 + 2 * r := by
    have := (exp_le_exp.mpr hL).trans_eq (exp_log (by positivity))
    linarith
  exact_mod_cast Nat.ceil_le.mpr (by linarith)

/-- `log` of a shifted natural number is negligible against any positive power. -/
lemma log_small (a b c r : ℝ) (hc : 0 < c) (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, a + b * log ((n:ℝ) + 1) < c * (n:ℝ)^r := by
  have hlo := (isLittleO_log_rpow_atTop hr).comp_tendsto
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1:ℝ))))
  set ε := c / (4 * 2^r * (|b| + 1)) with hε
  have hεpos : 0 < ε := by positivity
  have hbound := hlo.bound hεpos
  have hpow : Tendsto (fun n : ℕ => (n:ℝ)^r) atTop atTop :=
    (tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop
  filter_upwards [hbound, hpow.eventually_gt_atTop (4 * |a| / c), eventually_ge_atTop 1]
    with n hn hna hn1
  have hn1' : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hlog0 : (0:ℝ) ≤ log ((n:ℝ) + 1) := log_nonneg (by linarith)
  simp only [Function.comp, Real.norm_eq_abs] at hn
  rw [abs_of_nonneg hlog0, abs_of_nonneg (by positivity)] at hn
  have h2 : ((n:ℝ) + 1)^r ≤ 2^r * (n:ℝ)^r := by
    rw [← mul_rpow (by norm_num) (by positivity)]
    exact rpow_le_rpow (by positivity) (by linarith) hr.le
  have hp : 0 < (n:ℝ)^r := rpow_pos_of_pos (by linarith) r
  have h3 : b * log ((n:ℝ) + 1) ≤ (|b| + 1) * log ((n:ℝ) + 1) :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self b]) hlog0
  have h4 : (|b| + 1) * log ((n:ℝ) + 1) ≤ c/4 * (n:ℝ)^r := by
    calc (|b| + 1) * log ((n:ℝ) + 1) ≤ (|b| + 1) * (ε * ((n:ℝ) + 1)^r) :=
          mul_le_mul_of_nonneg_left hn (by positivity)
      _ ≤ (|b| + 1) * (ε * (2^r * (n:ℝ)^r)) := by gcongr
      _ = c/4 * (n:ℝ)^r := by rw [hε]; field_simp
  have h5 : a < c/2 * (n:ℝ)^r := by
    have h6 : 4 * |a| < c * (n:ℝ)^r := by rw [div_lt_iff₀ hc] at hna; linarith
    nlinarith [le_abs_self a, abs_nonneg a]
  have hcp : 0 < c * (n:ℝ)^r := mul_pos hc hp
  linarith

/-- Polynomials with natural coefficients grow polynomially. -/
lemma poly_bound (B : Polynomial ℕ) : ∃ K e : ℕ, ∀ n : ℕ, B.eval n ≤ K * (n+1)^e := by
  refine ⟨B.eval 1, B.natDegree, fun n => ?_⟩
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [one_pow, mul_one]
  apply Nat.mul_le_mul_left
  calc n^i ≤ (n+1)^i := Nat.pow_le_pow_left (by omega) i
    _ ≤ (n+1)^B.natDegree := Nat.pow_le_pow_right (by omega) (by simpa [Nat.lt_succ_iff] using hi)

/-- The logarithm of a polynomial budget. -/
lemma log_budget (B : Polynomial ℕ) : ∃ a b : ℝ, 0 ≤ b ∧ ∀ n : ℕ,
    log (1 + 2 * (2 * ((B.eval n : ℕ) : ℝ)) * (2 * ((B.eval n : ℕ) : ℝ) + 2)) ≤ a + b * log ((n:ℝ) + 1) := by
  obtain ⟨K, e, hK⟩ := poly_bound B
  refine ⟨log (9 * ((K:ℝ) + 1)^2), 2 * e, by positivity, fun n => ?_⟩
  have hb : ((B.eval n : ℕ) : ℝ) ≤ K * ((n:ℝ) + 1)^e := by exact_mod_cast hK n
  have hb0 : (0:ℝ) ≤ B.eval n := by positivity
  have hn : (1:ℝ) ≤ (n:ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hpe : (1:ℝ) ≤ ((n:ℝ) + 1)^e := one_le_pow₀ hn
  have h1 : 1 + 2 * (2 * ((B.eval n : ℕ) : ℝ)) * (2 * ((B.eval n : ℕ) : ℝ) + 2) ≤
      9 * ((K:ℝ) + 1)^2 * ((n:ℝ) + 1)^(2*e) := by
    have hb' : ((B.eval n : ℕ) : ℝ) + 1 ≤ ((K:ℝ) + 1) * ((n:ℝ) + 1)^e := by nlinarith
    have : 1 + 2 * (2 * ((B.eval n : ℕ) : ℝ)) * (2 * ((B.eval n : ℕ) : ℝ) + 2) ≤ 9 * (((B.eval n : ℕ) : ℝ) + 1)^2 := by
      nlinarith
    calc _ ≤ 9 * (((B.eval n : ℕ) : ℝ) + 1)^2 := this
      _ ≤ 9 * (((K:ℝ) + 1) * ((n:ℝ) + 1)^e)^2 := by gcongr
      _ = 9 * ((K:ℝ) + 1)^2 * ((n:ℝ) + 1)^(2*e) := by ring
  calc log (1 + 2 * (2 * ((B.eval n : ℕ) : ℝ)) * (2 * ((B.eval n : ℕ) : ℝ) + 2))
      ≤ log (9 * ((K:ℝ) + 1)^2 * ((n:ℝ) + 1)^(2*e)) := log_le_log (by positivity) h1
    _ = log (9 * ((K:ℝ) + 1)^2) + (2 * e : ℕ) * log ((n:ℝ) + 1) := by
        rw [log_mul (by positivity) (by positivity), log_pow]
    _ = _ := by push_cast; ring

/-! ### Theorem 7.4: fixed relative accuracy does not suffice -/

/-- The constant `C = ⌈n^(1/4)⌉` of Theorem 7.4. -/
def C4 (n : ℕ) : ℕ := ⌈(n:ℝ)^(1/4:ℝ)⌉₊

lemma C4_facts {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ C4 n ∧ (n:ℝ)^(1/4:ℝ) ≤ C4 n ∧ ((C4 n : ℕ) : ℝ) + 1 ≤ 3 * (n:ℝ)^(1/4:ℝ) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (1:ℝ) ≤ (n:ℝ)^(1/4:ℝ) := one_le_rpow hn' (by norm_num)
  have hc : (n:ℝ)^(1/4:ℝ) ≤ C4 n := Nat.le_ceil _
  have hc' : ((C4 n : ℕ) : ℝ) < (n:ℝ)^(1/4:ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨?_, hc, by linarith⟩
  have : (1:ℝ) ≤ C4 n := h1.trans hc
  exact_mod_cast this

lemma quarter_split {n : ℕ} (hn : 1 ≤ n) :
    (n:ℝ) = (n:ℝ)^(1/4:ℝ) * (n:ℝ)^(3/4:ℝ) := by
  rw [← rpow_add (by exact_mod_cast hn)]; norm_num

/-- `n / (C+1) ≥ n^(3/4) / 3` for `C = ⌈n^(1/4)⌉`. -/
lemma C4_ratio {n : ℕ} (hn : 1 ≤ n) :
    (n:ℝ)^(3/4:ℝ) / 3 ≤ (n:ℝ) / (((C4 n : ℕ) : ℝ) + 1) := by
  obtain ⟨-, -, h3⟩ := C4_facts hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ)^(1/4:ℝ) := rpow_pos_of_pos hn0 _
  have hp3 : 0 < (n:ℝ)^(3/4:ℝ) := rpow_pos_of_pos hn0 _
  have hsplit := quarter_split hn
  calc (n:ℝ)^(3/4:ℝ) / 3 = ((n:ℝ)^(1/4:ℝ) * (n:ℝ)^(3/4:ℝ)) / (3 * (n:ℝ)^(1/4:ℝ)) := by
        field_simp
    _ = (n:ℝ) / (3 * (n:ℝ)^(1/4:ℝ)) := by rw [← hsplit]
    _ ≤ (n:ℝ) / (((C4 n : ℕ) : ℝ) + 1) :=
        div_le_div_of_nonneg_left hn0.le (by positivity) h3

/-- **Theorem 7.4 of the companion paper.** For `C = ⌈n^(1/4)⌉`, the matrix
`S = C + (1 - ⟨x, y⟩)²` on the full cube has, at every fixed relative error `ε > 0`, approximations
`S ≤ Z ≤ (1+ε) S` of nonnegative rank at most `1 + n²` for all large `n`; yet every approximation
at relative error `1/(4C)` has nonnegative rank at least `exp(c n^(3/4))`, and `S` admits no
polynomial strong local gap reduction, in any of the four versions. -/
theorem coarse_separation :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∃ Z : (Fin n → Bool) → (Fin n → Bool) → ℝ,
      (∀ x y, smat n (C4 n) x y ≤ Z x y ∧ Z x y ≤ (1 + ε) * smat n (C4 n) x y) ∧
      Lemmata.ExtendedFormulations.nonnegRank (Z : Matrix _ _ ℝ) ≤ 1 + n^2) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ Z : (Fin n → Bool) → (Fin n → Bool) → ℝ,
      (∀ x y, smat n (C4 n) x y ≤ Z x y ∧ Z x y ≤ (1 + 1/(4 * C4 n)) * smat n (C4 n) x y) →
      (⌈exp (c * (n:ℝ)^(3/4:ℝ))⌉₊ : ℕ∞) ≤ Lemmata.ExtendedFormulations.nonnegRank (Z : Matrix _ _ ℝ)) ∧
    (∀ fixed scalar : Bool,
      ¬ LPPCP.Frontier.Admits (fun n => smat n (C4 n)) fixed scalar) := by
  have hq : Tendsto (fun n : ℕ => (n:ℝ)^(1/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  refine ⟨fun ε hε => ?_, ⟨1/7680, by norm_num, ?_⟩, fun fixed scalar => ?_⟩
  · -- the coarse approximation `Z = C + 1 + t²`
    filter_upwards [hq.eventually_ge_atTop (4/ε^2 + 4/ε + 1), eventually_ge_atTop 1] with n hn hn1
    obtain ⟨hC1, hC, -⟩ := C4_facts hn1
    set C := C4 n
    have hCR : 4/ε^2 + 4/ε + 1 ≤ (C:ℝ) := hn.trans hC
    have hCpos : (0:ℝ) < C := by
      have : (0:ℝ) < 4/ε^2 + 4/ε + 1 := by positivity
      linarith
    have herr : 1/sqrt C + 2/C ≤ ε := by
      have h1 : 1/sqrt C ≤ ε/2 := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr hCpos)]
        have h4 : 4/ε^2 ≤ (C:ℝ) := by
          linarith [div_nonneg (by norm_num : (0:ℝ) ≤ 4) hε.le]
        have : (2/ε)^2 ≤ (C:ℝ) := by rw [div_pow]; norm_num; linarith
        have := Real.le_sqrt_of_sq_le this
        rw [div_le_iff₀ hε] at this; nlinarith [Real.sqrt_nonneg C]
      have h2 : 2/(C:ℝ) ≤ ε/2 := by
        rw [div_le_iff₀ hCpos]
        have : 4/ε ≤ (C:ℝ) := by linarith [div_nonneg (by norm_num : (0:ℝ) ≤ 4) (sq_nonneg ε)]
        rw [div_le_iff₀ hε] at this; nlinarith
      linarith
    refine ⟨fun x y => (C:ℝ) + 1 + (common x y : ℝ)^2, fun x y => ⟨?_, ?_⟩, rank_coarse C⟩
    · show smat n C x y ≤ (C:ℝ) + 1 + (common x y : ℝ)^2
      rw [← smat_coarse]; linarith [(Nat.cast_nonneg (common x y) : (0:ℝ) ≤ _)]
    · show (C:ℝ) + 1 + (common x y : ℝ)^2 ≤ (1 + ε) * smat n C x y
      rw [← smat_coarse]
      have h := coarse_error (by exact_mod_cast hC1 : 0 < C) x y
      have hs := (smat_pos (by exact_mod_cast hC1 : 0 < C) x y).le
      nlinarith [mul_le_mul_of_nonneg_right herr hs]
  · -- the approximate rank at relative error `1/(4C)`
    have hX := hq.eventually_ge_atTop 1
    have h3 : Tendsto (fun n : ℕ => (n:ℝ)^(3/4:ℝ) / 7680) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).atTop_div_const
        (by norm_num)
    filter_upwards [h3.eventually_ge_atTop (log 3), eventually_ge_atTop 1] with n hX3 hn1 Z hZ
    obtain ⟨hC1, -, -⟩ := C4_facts hn1
    set X := (n:ℝ)^(3/4:ℝ) / 7680
    set L := (n:ℝ) / (1280 * (((C4 n : ℕ) : ℝ) + 1))
    have hL : 2 * X ≤ L := by
      have := C4_ratio hn1
      simp only [X, L]
      rw [show (n:ℝ) / (1280 * (((C4 n : ℕ) : ℝ) + 1)) = (n / (((C4 n : ℕ) : ℝ) + 1)) / 1280 by
        field_simp]
      linarith
    have hrank := rank_ge Z L (fun ι _ A B hA hB he => by
      exact approx_lower (by exact_mod_cast hC1) A B hA hB
        (fun x y => (he x y) ▸ (hZ x y).1) (fun x y => (he x y) ▸ (hZ x y).2))
    refine le_trans ?_ hrank
    apply ENat.natCast_le_natCast.mpr
    apply Nat.ceil_mono
    have he3 : 3 ≤ exp X := by
      rw [← exp_log (by norm_num : (0:ℝ) < 3)]; exact exp_le_exp.mpr hX3
    have : exp (2 * X) = exp X * exp X := by rw [← exp_add]; ring_nf
    have hmono : exp (2 * X) ≤ exp L := exp_le_exp.mpr hL
    show exp (1/7680 * (n:ℝ)^(3/4:ℝ)) ≤ (exp L - 1)/2
    have hx : 1/7680 * (n:ℝ)^(3/4:ℝ) = X := by simp only [X]; ring
    rw [hx]; nlinarith
  · -- no polynomial strong local gap reduction
    rintro ⟨B, q, g, hq0, hg, H⟩
    obtain ⟨a₀, b₀, -, hbud⟩ := log_budget B
    have hev := log_small a₀ b₀ (g/480) (3/4) (by positivity) (by norm_num)
    obtain ⟨n, hn, hn1⟩ := (hev.and (eventually_ge_atTop 1)).exists
    have hs := Precision.strong_lower hg (H n)
    have hrat := C4_ratio hn1
    have hb := hbud n
    have : g/480 * (n:ℝ)^(3/4:ℝ) ≤ n * g / (160 * (((C4 n : ℕ) : ℝ) + 1)) := by
      rw [show (n:ℝ) * g / (160 * (((C4 n : ℕ) : ℝ) + 1)) =
        g / 160 * (n / (((C4 n : ℕ) : ℝ) + 1)) by field_simp]
      nlinarith
    linarith

/-! ### Theorem 7.5: even the general precision profile does not suffice -/

/-- The constant `C = ⌈n / h²⌉` for `n = 2^h`. -/
def C5 (h : ℕ) : ℕ := ⌈(2^h : ℝ) / (h:ℝ)^2⌉₊

lemma sq_le_two_pow {h : ℕ} (hh : 4 ≤ h) : h^2 ≤ 2^h := by
  induction h, hh using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have : (k+1)^2 ≤ 2 * k^2 := by nlinarith
    calc (k+1)^2 ≤ 2 * k^2 := this
      _ ≤ 2 * 2^k := by omega
      _ = 2^(k+1) := by ring

lemma C5_facts {h : ℕ} (hh : 4 ≤ h) :
    1 ≤ C5 h ∧ (2^h : ℝ) ≤ C5 h * (h:ℝ)^2 ∧ ((C5 h : ℕ) : ℝ) + 1 ≤ 3 * 2^h / (h:ℝ)^2 := by
  have hh' : (0:ℝ) < (h:ℝ)^2 := by positivity
  have hsq : ((h:ℝ))^2 ≤ 2^h := by exact_mod_cast sq_le_two_pow hh
  have hge : (2^h : ℝ) / (h:ℝ)^2 ≤ C5 h := Nat.le_ceil _
  have hlt : ((C5 h : ℕ) : ℝ) < (2^h : ℝ) / (h:ℝ)^2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have h1 : (1:ℝ) ≤ (2^h : ℝ) / (h:ℝ)^2 := by rw [le_div_iff₀ hh']; linarith
  refine ⟨by exact_mod_cast h1.trans hge, by rwa [div_le_iff₀ hh'] at hge, ?_⟩
  have : (2^h : ℝ) / (h:ℝ)^2 + 2 ≤ 3 * 2^h / (h:ℝ)^2 := by
    rw [show (3 * 2^h : ℝ) / (h:ℝ)^2 = (2^h : ℝ) / (h:ℝ)^2 + 2 * ((2^h : ℝ) / (h:ℝ)^2) by ring]
    linarith
  linarith

lemma C5_ratio {h : ℕ} (hh : 4 ≤ h) :
    (h:ℝ)^2 / 3 ≤ (2^h : ℝ) / (((C5 h : ℕ) : ℝ) + 1) := by
  obtain ⟨-, -, h3⟩ := C5_facts hh
  have hh' : (0:ℝ) < (h:ℝ)^2 := by positivity
  calc (h:ℝ)^2 / 3 = (2^h : ℝ) / (3 * 2^h / (h:ℝ)^2) := by field_simp
    _ ≤ (2^h : ℝ) / (((C5 h : ℕ) : ℝ) + 1) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) h3

/-- The exact nonnegative rank is at most `2^(h² + 2h)`, by the affine factorization over the
field with `2^h` elements. -/
lemma rank_upper {h : ℕ} (hh : 4 ≤ h) :
    Lemmata.ExtendedFormulations.nonnegRank
      (smat (2^h) (C5 h) : Matrix (Fin (2^h) → Bool) (Fin (2^h) → Bool) ℝ) ≤ 2^(h^2 + 2*h) := by
  classical
  letI : Fintype (GaloisField 2 h) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 h) = 2^h := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 h (by omega)]
  let e : Fin (2^h) ≃ GaloisField 2 h := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard])
  obtain ⟨-, hC, -⟩ := C5_facts hh
  have hs2 : 2 ≤ h^2 := by nlinarith
  have hb := Affine.rank_affine (n := 2^h) (s := h^2) (C := C5 h) e hs2 (sq_le_two_pow hh)
    (by push_cast; exact hC)
  refine hb.trans ?_
  have : 2^h * (2^h - 1) * 2^(h^2) ≤ 2^(h^2 + 2*h) := by
    calc 2^h * (2^h - 1) * 2^(h^2) ≤ 2^h * 2^h * 2^(h^2) := by gcongr; omega
      _ = 2^(h^2 + 2*h) := by ring
  exact_mod_cast this

/-- **Theorem 7.5 of the companion paper.** For `n = 2^h` and `C = ⌈n/h²⌉`, the matrix
`S = C + (1 - ⟨x, y⟩)²` satisfies the general precision profile: for every `0 < ε ≤ 1` there is
`0 ≤ D ≤ ε S` with `rank₊(S + D), rank₊ D ≤ n^(c₀ (1 + log(1/ε)))`. Nevertheless it admits no
polynomial strong local gap reduction, and `rank₊ S = exp(Θ(log² n))`. -/
theorem profile_separation :
    (∃ c₀ : ℝ, 0 < c₀ ∧ ∀ h : ℕ, 1 ≤ h → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ D : (Fin (2^h) → Bool) → (Fin (2^h) → Bool) → ℝ,
        (∀ x y, 0 ≤ D x y ∧ D x y ≤ ε * smat (2^h) (C5 h) x y) ∧
        Lemmata.ExtendedFormulations.nonnegRank
          ((fun x y => smat (2^h) (C5 h) x y + D x y) : Matrix _ _ ℝ) ≤
          ⌈(2^h : ℝ)^(c₀ * (1 + log (1/ε)))⌉₊ ∧
        Lemmata.ExtendedFormulations.nonnegRank (D : Matrix _ _ ℝ) ≤
          ⌈(2^h : ℝ)^(c₀ * (1 + log (1/ε)))⌉₊) ∧
    (∀ fixed scalar : Bool, ¬ ∃ (B : Polynomial ℕ) (q : ℕ) (g : ℝ), 0 < q ∧ 0 < g ∧
      ∀ h : ℕ, LPPCP.Frontier.LocalCosts (smat (2^h) (C5 h)) fixed scalar q (B.eval (2^h)) g) ∧
    (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ᶠ h : ℕ in atTop,
      (⌈exp (c₁ * (h:ℝ)^2)⌉₊ : ℕ∞) ≤
        Lemmata.ExtendedFormulations.nonnegRank
          (smat (2^h) (C5 h) : Matrix (Fin (2^h) → Bool) (Fin (2^h) → Bool) ℝ) ∧
      Lemmata.ExtendedFormulations.nonnegRank
          (smat (2^h) (C5 h) : Matrix (Fin (2^h) → Bool) (Fin (2^h) → Bool) ℝ) ≤
        ⌊exp (c₂ * (h:ℝ)^2)⌋₊) := by
  refine ⟨⟨402, by norm_num, fun h hh1 ε hε hε1 => ?_⟩, ?_, ?_⟩
  · -- the general precision profile
    set L := log (1/ε) with hLdef
    have hL0 : 0 ≤ L := log_nonneg (by rw [le_div_iff₀ hε]; linarith)
    set E := (2^h : ℝ)^((402:ℝ) * (1 + L)) with hE
    have hh1' : (1:ℝ) ≤ h := by exact_mod_cast hh1
    -- powers of two below `E`
    have hpow (k : ℕ) (hk : (k:ℝ) ≤ h * (402 * (1 + L))) : ((2^k : ℕ) : ℝ) ≤ E := by
      rw [hE, show (2^h : ℝ) = (2:ℝ)^(h:ℝ) by rw [rpow_natCast], ← rpow_mul (by norm_num)]
      push_cast
      rw [← rpow_natCast]
      exact rpow_le_rpow_of_exponent_le (by norm_num) hk
    have hceil (k : ℕ) (hk : (k:ℝ) ≤ h * (402 * (1 + L))) :
        ((2^k : ℕ) : ℕ∞) ≤ (⌈E⌉₊ : ℕ∞) :=
      ENat.natCast_le_natCast.mpr (Nat.cast_le.mp ((hpow k hk).trans (Nat.le_ceil E)))
    have hC1 : 1 ≤ C5 h := Nat.one_le_iff_ne_zero.mpr (by
      unfold C5; rw [Ne, Nat.ceil_eq_zero, not_le]; positivity)
    have hCR : (1:ℝ) ≤ C5 h := by exact_mod_cast hC1
    by_cases hcase : 1/sqrt (C5 h) + 2/(C5 h) ≤ ε
    · -- the coarse approximation
      refine ⟨fun x y => 2 * (common x y : ℝ), fun x y => ⟨by positivity, ?_⟩, ?_, ?_⟩
      · have := coarse_error (n := 2^h) hC1 x y
        have hs := (smat_pos (n := 2^h) hC1 x y).le
        nlinarith [mul_le_mul_of_nonneg_right hcase hs]
      · have he : ((fun x y => smat (2^h) (C5 h) x y + 2 * (common x y : ℝ)) : Matrix _ _ ℝ) =
            (fun x y : Fin (2^h) → Bool => ((C5 h : ℕ) : ℝ) + 1 + (common x y : ℝ)^2) := by
          funext x y; exact smat_coarse _ x y
        rw [he]
        refine (rank_coarse (C5 h)).trans ?_
        have h3 : ((1 + (2^h)^2 : ℕ) : ℕ∞) ≤ ((2^(3*h) : ℕ) : ℕ∞) := by
          apply ENat.natCast_le_natCast.mpr
          have h2 : 2 ≤ 2^h := by
            calc 2 = 2^1 := rfl
              _ ≤ 2^h := Nat.pow_le_pow_right (by norm_num) hh1
          have : 1 + (2^h)^2 ≤ 2^h * (2^h)^2 := by
            have h4 := Nat.mul_le_mul_right ((2^h)^2) h2
            have h5 : 1 ≤ (2^h)^2 := Nat.one_le_pow _ _ (by omega)
            omega
          calc 1 + (2^h)^2 ≤ 2^h * (2^h)^2 := this
            _ = 2^(3*h) := by ring
        exact_mod_cast h3.trans (hceil (3*h) (by push_cast; nlinarith))
      · refine (rank_twice).trans ?_
        have h3 : (((2^h : ℕ)) : ℕ∞) ≤ ((2^(3*h) : ℕ) : ℕ∞) :=
          ENat.natCast_le_natCast.mpr (Nat.pow_le_pow_right (by norm_num) (by omega))
        exact_mod_cast h3.trans (hceil (3*h) (by push_cast; nlinarith))
    · -- the exact factorization
      refine ⟨fun _ _ => 0, fun x y => ⟨le_rfl, ?_⟩, ?_, ?_⟩
      · exact mul_nonneg hε.le (smat_pos (n := 2^h) hC1 x y).le
      · have he : ((fun x y => smat (2^h) (C5 h) x y + 0) : Matrix _ _ ℝ) =
            (smat (2^h) (C5 h) : Matrix _ _ ℝ) := by funext x y; simp
        rw [he]
        by_cases hh4 : 4 ≤ h
        · refine (rank_upper hh4).trans (hceil _ ?_)
          push_cast
          suffices h + 2 ≤ (402:ℝ) * (1 + L) by nlinarith
          by_cases hbig : (h:ℝ) ≤ 400
          · nlinarith
          · -- a small `ε` gives a large `log (1/ε)`
            push_neg at hbig
            obtain ⟨-, hCh, -⟩ := C5_facts hh4
            have hsC := Real.sqrt_pos.mpr (by linarith : (0:ℝ) < C5 h)
            have hle : sqrt (C5 h) ≤ C5 h := by
              rw [Real.sqrt_le_left (by linarith)]; nlinarith
            have hε3 : ε < 3 / sqrt (C5 h) := by
              push_neg at hcase
              have : 2/((C5 h : ℕ) : ℝ) ≤ 2/sqrt (C5 h) :=
                div_le_div_of_nonneg_left (by norm_num) hsC hle
              calc ε < 1/sqrt (C5 h) + 2/(C5 h) := hcase
                _ ≤ 1/sqrt (C5 h) + 2/sqrt (C5 h) := by linarith
                _ = 3/sqrt (C5 h) := by ring
            have hLb : log (sqrt (C5 h) / 3) ≤ L := by
              rw [hLdef]
              apply log_le_log (by positivity)
              rw [one_div, le_inv_comm₀ (by positivity) hε, inv_div]; exact hε3.le
            have hCl : (h:ℝ) * log 2 - 2 * log h ≤ log (C5 h) := by
              have h2 : (2^h : ℝ) / (h:ℝ)^2 ≤ C5 h := by
                rw [div_le_iff₀ (by positivity)]; exact hCh
              have := log_le_log (by positivity) h2
              rw [log_div (by positivity) (by positivity), log_pow, log_pow] at this
              push_cast at this; linarith
            have hsl : log (sqrt (C5 h) / 3) = log (C5 h) / 2 - log 3 := by
              rw [log_div (by positivity) (by norm_num), Real.log_sqrt (by linarith)]
            have hlog3 : log 3 + log h ≤ 2 * sqrt (3 * h) := by
              rw [← log_mul (by norm_num) (by positivity)]
              have := Real.log_le_rpow_div (x := 3 * h) (by positivity) (by norm_num : (0:ℝ) < 1/2)
              rw [Real.sqrt_eq_rpow]; linarith
            have hsq : 2 * sqrt (3 * h) ≤ (h:ℝ) / 5 := by
              rw [show (h:ℝ) / 5 = 2 * ((h:ℝ) / 10) by ring]
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              rw [Real.sqrt_le_left (by positivity)]
              nlinarith
            have hl2 := Real.log_two_gt_d9
            have : (h:ℝ) / 8 ≤ L := by nlinarith
            nlinarith
        · -- small dimensions: the number of rows
          have hrows := Lemmata.ExtendedFormulations.Proof.nonnegRank_le_card_rows
            (smat (2^h) (C5 h) : Matrix (Fin (2^h) → Bool) (Fin (2^h) → Bool) ℝ)
            (fun x y => (smat_pos hC1 x y).le)
          refine hrows.trans ?_
          rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
          refine hceil (2^h) ?_
          push_neg at hh4
          have : (2^h : ℝ) ≤ 8 := by
            have : 2^h ≤ 2^3 := Nat.pow_le_pow_right (by norm_num) (by omega)
            exact_mod_cast this
          push_cast; nlinarith
      · have hz : LPPCP.RankLE (fun (_ : Fin (2^h) → Bool) (_ : Fin (2^h) → Bool) => (0:ℝ)) 0 :=
          ⟨Empty, inferInstance, by simp, ⟨⟨fun i => i.elim, fun i => i.elim, fun i => i.elim,
            fun i => i.elim, fun x y => by simp⟩⟩⟩
        refine (LemmataBridge.rankLE_iff.mp hz).trans ?_
        exact_mod_cast Nat.zero_le _
  · -- no polynomial strong local gap reduction
    rintro fixed scalar ⟨B, q, g, hq0, hg, H⟩
    obtain ⟨a₀, b₀, hb₀, hbud⟩ := log_budget B
    obtain ⟨N, hN⟩ := exists_nat_ge (480 * (|a₀| + 2 * b₀ + 2) / g)
    set h := max N 4 with hhdef
    have hh4 : 4 ≤ h := le_max_right _ _
    have hNh : (N:ℝ) ≤ h := by exact_mod_cast le_max_left N 4
    have hs := Precision.strong_lower hg (H h)
    have hrat := C5_ratio hh4
    have hb := hbud (2^h)
    have hlog : log (((2^h : ℕ) : ℝ) + 1) ≤ h + 1 := by
      have h1 : ((2^h : ℕ) : ℝ) + 1 ≤ 2^(h+1) := by push_cast; rw [pow_succ]; nlinarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := h)]
      calc log (((2^h : ℕ) : ℝ) + 1) ≤ log (2^(h+1)) := log_le_log (by positivity) h1
        _ = (h+1) * log 2 := by rw [log_pow]; push_cast; ring
        _ ≤ (h+1) * 1 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have := Real.log_two_lt_d9; linarith
        _ = h + 1 := by ring
    have hlhs : g/480 * (h:ℝ)^2 ≤ ((2^h : ℕ) : ℝ) * g / (160 * (((C5 h : ℕ) : ℝ) + 1)) := by
      rw [show ((2^h : ℕ) : ℝ) * g / (160 * (((C5 h : ℕ) : ℝ) + 1)) =
        g / 160 * ((2^h : ℝ) / (((C5 h : ℕ) : ℝ) + 1)) by push_cast; field_simp]
      nlinarith
    have hbig : |a₀| + 2 * b₀ * h + h < g/480 * (h:ℝ)^2 := by
      have hh1 : (1:ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
      have h1 : 480 * (|a₀| + 2 * b₀ + 2) / g ≤ h := (hN.trans hNh)
      rw [div_le_iff₀ hg] at h1
      have h2 : (|a₀| + 2 * b₀ + 2) * h ≤ g/480 * (h:ℝ)^2 := by
        nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ h)]
      nlinarith [abs_nonneg a₀, mul_le_mul_of_nonneg_left hh1 (abs_nonneg a₀)]
    have hh1 : (1:ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
    have : a₀ + b₀ * log (((2^h : ℕ) : ℝ) + 1) ≤ |a₀| + 2 * b₀ * h + h := by
      nlinarith [le_abs_self a₀, mul_le_mul_of_nonneg_left hlog hb₀]
    linarith
  · -- `rank₊ S = exp(Θ(h²))`
    refine ⟨1/960, 3, by norm_num, by norm_num, ?_⟩
    have h2 : Tendsto (fun h : ℕ => (h:ℝ)^2 / 960) atTop atTop :=
      (tendsto_pow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop |>.atTop_div_const
        (by norm_num)
    filter_upwards [h2.eventually_ge_atTop (log 3), eventually_ge_atTop 4] with h hX3 hh4
    constructor
    · set X := (h:ℝ)^2 / 960
      set L := ((2^h : ℕ) : ℝ) / (160 * (((C5 h : ℕ) : ℝ) + 1))
      have hL : 2 * X ≤ L := by
        have := C5_ratio hh4
        simp only [X, L]
        rw [show ((2^h : ℕ) : ℝ) / (160 * (((C5 h : ℕ) : ℝ) + 1)) =
          ((2^h : ℝ) / (((C5 h : ℕ) : ℝ) + 1)) / 160 by push_cast; field_simp]
        linarith
      have hrank := rank_ge (smat (2^h) (C5 h)) L (fun ι _ A B hA hB he => by
        exact Precision.exact_lower A B hA hB he)
      refine le_trans ?_ hrank
      apply ENat.natCast_le_natCast.mpr
      apply Nat.ceil_mono
      have he3 : 3 ≤ exp X := by
        rw [← exp_log (by norm_num : (0:ℝ) < 3)]; exact exp_le_exp.mpr hX3
      have : exp (2 * X) = exp X * exp X := by rw [← exp_add]; ring_nf
      have hmono : exp (2 * X) ≤ exp L := exp_le_exp.mpr hL
      show exp (1/960 * (h:ℝ)^2) ≤ (exp L - 1)/2
      have hx : 1/960 * (h:ℝ)^2 = X := by simp only [X]; ring
      rw [hx]; nlinarith
    · refine (rank_upper hh4).trans ?_
      apply ENat.natCast_le_natCast.mpr
      apply Nat.le_floor
      have hh1 : (1:ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
      calc ((2^(h^2 + 2*h) : ℕ) : ℝ) = (2:ℝ)^(((h^2 + 2*h : ℕ)) : ℝ) := by
            rw [rpow_natCast]; push_cast; ring
        _ = exp (log 2 * ((h^2 + 2*h : ℕ) : ℝ)) := by rw [rpow_def_of_pos (by norm_num)]
        _ ≤ exp (3 * (h:ℝ)^2) := by
            apply exp_le_exp.mpr
            have hl := Real.log_two_lt_d9
            have hl0 : 0 < log 2 := log_pos (by norm_num)
            push_cast
            nlinarith

end Paper.Separations

end Lemmata.BoundedIndependence

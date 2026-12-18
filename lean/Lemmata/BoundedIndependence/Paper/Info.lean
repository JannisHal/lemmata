module

public import Mathlib

/-!
# Finite information inequalities

Entropy, Kullback–Leibler divergence and mutual information for finitely supported vectors,
with the three facts used by the information obstruction: subadditivity of entropy on the
Boolean cube, the bound of mutual information by the logarithm of the alphabet, and the bound of
the squared Hellinger distance by the information of a fair bit.
-/

@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence
open Finset Real

namespace Paper.Info

variable {n : ℕ} {T : Type} [Fintype T]

/-- The mass of `f` on the inputs whose bit `i` is `b`. -/
def marg (f : (Fin n → Bool) → ℝ) (i : Fin n) (b : Bool) : ℝ :=
  ∑ v, if v i = b then f v else 0

lemma marg_nn {f : (Fin n → Bool) → ℝ} (hf : ∀ v, 0 ≤ f v) (i : Fin n) (b : Bool) :
    0 ≤ marg f i b :=
  sum_nonneg fun v _ => by split_ifs <;> simp [hf v]

lemma marg_sum (f : (Fin n → Bool) → ℝ) (i : Fin n) : ∑ b, marg f i b = ∑ v, f v := by
  unfold marg; rw [sum_comm]; refine sum_congr rfl fun v _ => ?_
  cases h : v i <;> simp

lemma le_marg {f : (Fin n → Bool) → ℝ} (hf : ∀ v, 0 ≤ f v) (v : Fin n → Bool) (i : Fin n) :
    f v ≤ marg f i (v i) := by
  unfold marg
  calc f v = if v i = v i then f v else 0 := by simp
    _ ≤ _ := single_le_sum (f := fun w => if w i = v i then f w else 0)
        (fun w _ => by split_ifs <;> simp [hf w]) (mem_univ v)

/-- Grouping by one bit. -/
lemma sum_group (f : (Fin n → Bool) → ℝ) (g : Fin n → Bool → ℝ) (i : Fin n) :
    ∑ v, f v * g i (v i) = ∑ b, marg f i b * g i b := by
  unfold marg
  have h : ∀ b, (∑ v, if v i = b then f v else 0) * g i b =
      ∑ v, (if v i = b then f v * g i b else 0) := by
    intro b; rw [Finset.sum_mul]; refine sum_congr rfl fun v _ => ?_; split_ifs <;> simp
  simp_rw [h]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun v _ => ?_
  cases hv : v i <;> simp [hv]

/-- **Subadditivity of entropy on the Boolean cube**, for an unnormalized mass `f`:
`Σ_i Σ_b m_i(b) log(m_i(b)/F) ≤ Σ_v f(v) log(f(v)/F)` with `F = Σ_v f(v)` and the marginal masses
`m_i`. -/
theorem subadd (f : (Fin n → Bool) → ℝ) (hf : ∀ v, 0 ≤ f v) :
    ∑ i, ∑ b, marg f i b * log (marg f i b / ∑ v, f v) ≤ ∑ v, f v * log (f v / ∑ v, f v) := by
  set F := ∑ v, f v with hF
  have hF0 : 0 ≤ F := sum_nonneg fun v _ => hf v
  rcases hF0.eq_or_lt with hz | hpos
  · have hzero : ∀ v, f v = 0 := fun v =>
      (sum_eq_zero_iff_of_nonneg (fun w _ => hf w)).mp hz.symm v (mem_univ v)
    have hm : ∀ i b, marg f i b = 0 := fun i b => by simp [marg, hzero]
    simp [hm, hzero]
  -- the regrouped left side
  have hleft : ∑ i, ∑ b, marg f i b * log (marg f i b / F) =
      ∑ v, f v * ∑ i, log (marg f i (v i) / F) := by
    symm
    calc ∑ v, f v * ∑ i, log (marg f i (v i) / F)
        = ∑ v, ∑ i, f v * log (marg f i (v i) / F) := by simp only [Finset.mul_sum]
      _ = ∑ i, ∑ v, f v * log (marg f i (v i) / F) := Finset.sum_comm
      _ = ∑ i, ∑ b, marg f i b * log (marg f i b / F) :=
          Finset.sum_congr rfl fun i _ => sum_group f (fun i b => log (marg f i b / F)) i
  rw [hleft, ← sub_nonneg, ← sum_sub_distrib]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    rw [Fintype.sum_unique]
    rw [Fintype.sum_unique] at hF
    simp [← hF, div_self hpos.ne']
  -- termwise: `f v log u ≥ f v - Π m / F^(n-1)` for `u = f v F^(n-1) / Π m`
  have hterm (v : Fin n → Bool) :
      f v - (∏ i, marg f i (v i)) / F^(n-1) ≤
        f v * log (f v / F) - f v * ∑ i, log (marg f i (v i) / F) := by
    rcases (hf v).eq_or_lt with h0 | hv
    · rw [← h0]; simp only [zero_mul, sub_zero, zero_sub, neg_nonpos]
      exact div_nonneg (prod_nonneg fun i _ => marg_nn hf i (v i)) (by positivity)
    have hm (i : Fin n) : 0 < marg f i (v i) := hv.trans_le (le_marg hf v i)
    have hP : 0 < ∏ i, marg f i (v i) := prod_pos fun i _ => hm i
    have hsum : ∑ i, log (marg f i (v i) / F) = log (∏ i, marg f i (v i)) - n * log F := by
      rw [log_prod (fun i _ => (hm i).ne')]
      simp only [log_div (hm _).ne' hpos.ne', sum_sub_distrib, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    set u := f v * F^(n-1) / ∏ i, marg f i (v i) with hu
    have hupos : 0 < u := by positivity
    have hlog : log u = log (f v / F) - ∑ i, log (marg f i (v i) / F) := by
      rw [hsum, hu, log_div (by positivity) hP.ne', log_mul hv.ne' (by positivity),
        log_div hv.ne' hpos.ne', log_pow]
      have : ((n-1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub hn]; simp
      rw [this]; ring
    have hb := one_sub_inv_le_log_of_pos hupos
    have hinv : f v * u⁻¹ = (∏ i, marg f i (v i)) / F^(n-1) := by
      rw [hu]; field_simp
    calc f v - (∏ i, marg f i (v i)) / F^(n-1) = f v * (1 - u⁻¹) := by rw [mul_sub, hinv]; ring
      _ ≤ f v * log u := mul_le_mul_of_nonneg_left hb hv.le
      _ = _ := by rw [hlog]; ring
  calc (0:ℝ) = F - (∏ i, ∑ b, marg f i b) / F^(n-1) := by
        simp only [marg_sum, prod_const, card_univ, Fintype.card_fin, ← hF]
        rw [show F^n = F * F^(n-1) by rw [← pow_succ']; congr 1; omega]
        field_simp; ring
    _ = ∑ v, (f v - (∏ i, marg f i (v i)) / F^(n-1)) := by
        rw [sum_sub_distrib, ← hF, ← sum_div, prod_univ_sum, Fintype.piFinset_univ]
    _ ≤ _ := sum_le_sum fun v _ => hterm v

/-- The law of the output: the average over the cube. -/
def law (κ : (Fin n → Bool) → T → ℝ) (t : T) : ℝ := (∑ v, κ v t) / 2^n

/-- The law of the output given that bit `i` is `b`. -/
def cond (κ : (Fin n → Bool) → T → ℝ) (i : Fin n) (b : Bool) (t : T) : ℝ :=
  2 * marg (fun v => κ v t) i b / 2^n

/-- Kullback–Leibler divergence of finite vectors. -/
def kl (P Q : T → ℝ) : ℝ := ∑ t, P t * log (P t / Q t)

lemma mul_log_split {a c F : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hF : 0 < a → 0 < F) :
    a * log (c * a / F) = a * log c + a * log (a / F) := by
  rcases ha.eq_or_lt with h | h
  · rw [← h]; simp
  · have hF' := hF h
    rw [mul_div_assoc, log_mul hc.ne' (by positivity)]; ring

/-- The information of all bits is at most the logarithm of the alphabet. -/
lemma info_total (κ : (Fin n → Bool) → T → ℝ) (hκ : ∀ v t, 0 ≤ κ v t)
    (hκ1 : ∀ v, ∑ t, κ v t = 1) :
    (∑ v, ∑ t, κ v t * log (κ v t / law κ t)) / 2^n ≤ log (Fintype.card T) := by
  have hpow : (0:ℝ) < 2^n := by positivity
  have hle (v : Fin n → Bool) (t : T) : κ v t ≤ 1 := by
    rw [← hκ1 v]; exact single_le_sum (fun s _ => hκ v s) (mem_univ t)
  have hlaw (t : T) : 0 ≤ law κ t := div_nonneg (sum_nonneg fun v _ => hκ v t) hpow.le
  have hlaw1 : ∑ t, law κ t = 1 := by
    unfold law; rw [← sum_div, sum_comm]; simp [hκ1]
  have hpos (v : Fin n → Bool) (t : T) (h : 0 < κ v t) : 0 < law κ t := by
    unfold law; apply div_pos _ hpow
    exact h.trans_le (single_le_sum (fun w _ => hκ w t) (mem_univ v))
  -- split the logarithm
  have hsplit (v : Fin n → Bool) (t : T) :
      κ v t * log (κ v t / law κ t) = κ v t * log (κ v t) - κ v t * log (law κ t) := by
    rcases (hκ v t).eq_or_lt with h | h
    · rw [← h]; simp
    · rw [log_div h.ne' (hpos v t h).ne']; ring
  have hneg (v : Fin n → Bool) (t : T) : κ v t * log (κ v t) ≤ 0 :=
    mul_log_nonpos (hκ v t) (hle v t)
  have hsum : (∑ v, ∑ t, κ v t * log (κ v t / law κ t)) / 2^n ≤
      -∑ t, law κ t * log (law κ t) := by
    simp only [hsplit, sum_sub_distrib]
    rw [sub_div, sum_comm (f := fun v t => κ v t * log (law κ t))]
    have h1 : (∑ v, ∑ t, κ v t * log (κ v t)) / 2^n ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sum_nonpos fun v _ => sum_nonpos fun t _ => hneg v t)
        hpow.le
    have h2 : (∑ t, ∑ v, κ v t * log (law κ t)) / 2^n = ∑ t, law κ t * log (law κ t) := by
      rw [sum_div]; refine sum_congr rfl fun t _ => ?_
      rw [← sum_mul, law]; ring
    linarith
  -- entropy at most the logarithm of the alphabet
  have hent : -∑ t, law κ t * log (law κ t) ≤ log (Fintype.card T) := by
    have hN : 0 < (Fintype.card T : ℝ) := by
      have : Nonempty T := by
        by_contra h; rw [not_nonempty_iff] at h; simp at hlaw1
      exact_mod_cast Fintype.card_pos
    have hg (t : T) : -(law κ t * log (law κ t)) - law κ t * log (Fintype.card T) ≤
        (Fintype.card T : ℝ)⁻¹ - law κ t := by
      rcases (hlaw t).eq_or_lt with h | h
      · rw [← h]; simp
      · have hl := log_le_sub_one_of_pos (by positivity : 0 < (law κ t * Fintype.card T)⁻¹)
        rw [log_inv, log_mul h.ne' hN.ne'] at hl
        have := mul_le_mul_of_nonneg_left hl h.le
        rw [mul_sub, mul_one] at this
        have he : law κ t * (law κ t * (Fintype.card T:ℝ))⁻¹ = (Fintype.card T : ℝ)⁻¹ := by
          field_simp
        linarith
    have := sum_le_sum fun t (_ : t ∈ univ) => hg t
    rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, hlaw1, sum_const, card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ hN.ne', sum_neg_distrib] at this
    linarith
  exact hsum.trans hent

/-- **The information of the single bits is at most the logarithm of the alphabet**:
`Σ_i I(T; V_i) ≤ I(T; V) ≤ log |T|` for uniform independent bits `V`. -/
theorem info_bits (κ : (Fin n → Bool) → T → ℝ) (hκ : ∀ v t, 0 ≤ κ v t)
    (hκ1 : ∀ v, ∑ t, κ v t = 1) :
    ∑ i, (kl (cond κ i false) (law κ) + kl (cond κ i true) (law κ)) / 2 ≤
      log (Fintype.card T) := by
  refine le_trans ?_ (info_total κ hκ hκ1)
  have hpow : (0:ℝ) < 2^n := by positivity
  -- one output symbol at a time
  have hsym (t : T) :
      ∑ i, (cond κ i false t * log (cond κ i false t / law κ t) +
        cond κ i true t * log (cond κ i true t / law κ t)) / 2 ≤
      (∑ v, κ v t * log (κ v t / law κ t)) / 2^n := by
    set f : (Fin n → Bool) → ℝ := fun v => κ v t
    have hf : ∀ v, 0 ≤ f v := fun v => hκ v t
    set F := ∑ v, f v with hF
    have hmF (i : Fin n) (b : Bool) : 0 < marg f i b → 0 < F := by
      intro h
      have hle : marg f i b ≤ F := by
        rw [hF, ← marg_sum f i]
        exact single_le_sum (fun c _ => marg_nn hf i c) (mem_univ b)
      linarith
    have hvF (v : Fin n → Bool) : 0 < f v → 0 < F := by
      intro h
      have hle : f v ≤ F := single_le_sum (fun w _ => hf w) (mem_univ v)
      linarith
    -- rewrite both sides through the unnormalized masses
    have hc (i : Fin n) (b : Bool) : cond κ i b t * log (cond κ i b t / law κ t) =
        (2 * marg f i b / 2^n) * (log 2 + log (marg f i b / F)) := by
      have he : cond κ i b t / law κ t = 2 * marg f i b / F := by
        simp only [cond, law]
        rw [div_div_div_cancel_right₀ (ne_of_gt hpow)]
      rw [he, show cond κ i b t = 2 * marg f i b / 2^n from rfl]
      rcases (marg_nn hf i b).eq_or_lt with h | h
      · rw [← h]; simp
      · have hF' := hmF i b h
        rw [show 2 * marg f i b / F = 2 * (marg f i b / F) by ring,
          log_mul (by norm_num) (by positivity)]
    have hv (v : Fin n → Bool) : κ v t * log (κ v t / law κ t) =
        f v * (n * log 2 + log (f v / F)) := by
      have he : κ v t / law κ t = 2^n * f v / F := by
        simp only [law]
        rw [div_div_eq_mul_div, mul_comm]
      rw [he, mul_log_split (hf v) hpow (hvF v), log_pow]; ring
    simp only [hc, hv]
    have hsub := subadd f hf
    have hm2 (i : Fin n) : marg f i false + marg f i true = F := by
      rw [hF, ← marg_sum f i]; simp [add_comm]
    have hL : ∑ i, ((2 * marg f i false / 2^n) * (log 2 + log (marg f i false / F)) +
        (2 * marg f i true / 2^n) * (log 2 + log (marg f i true / F))) / 2 =
        (n * F * log 2 + ∑ i, ∑ b, marg f i b * log (marg f i b / F)) / 2^n := by
      rw [← hF] at hsub
      simp only [Fintype.sum_bool]
      rw [add_div, sum_div]
      have : (n:ℝ) * F * log 2 / 2^n = ∑ i : Fin n, F * log 2 / 2^n := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      rw [this, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← hm2 i]; ring
    have hR : (∑ v, f v * (n * log 2 + log (f v / F))) / 2^n =
        (n * F * log 2 + ∑ v, f v * log (f v / F)) / 2^n := by
      congr 1
      rw [hF]; simp only [mul_add, sum_add_distrib, ← sum_mul]; ring
    rw [hL, hR]
    exact div_le_div_of_nonneg_right (by linarith [hsub]) hpow.le
  calc ∑ i, (kl (cond κ i false) (law κ) + kl (cond κ i true) (law κ)) / 2
      = ∑ t, ∑ i, (cond κ i false t * log (cond κ i false t / law κ t) +
          cond κ i true t * log (cond κ i true t / law κ t)) / 2 := by
        unfold kl; rw [sum_comm]; refine sum_congr rfl fun i _ => ?_
        rw [← sum_add_distrib, sum_div]
    _ ≤ ∑ t, (∑ v, κ v t * log (κ v t / law κ t)) / 2^n := sum_le_sum fun t _ => hsym t
    _ = (∑ v, ∑ t, κ v t * log (κ v t / law κ t)) / 2^n := by rw [← sum_div, sum_comm]

lemma hell_point {R M : ℝ} (hR : 0 ≤ R) (hM : R/2 ≤ M) :
    2*R - 2*(sqrt R * sqrt M) ≤ R * log (R / M) := by
  rcases hR.eq_or_lt with h | h
  · rw [← h]; simp
  have hMp : 0 < M := by linarith
  have hsR := Real.sqrt_pos.mpr h
  have hsM := Real.sqrt_pos.mpr hMp
  set s := sqrt M / sqrt R with hs
  have hspos : 0 < s := div_pos hsM hsR
  have hl := log_le_sub_one_of_pos hspos
  have hRM : R / M = (s^2)⁻¹ := by
    rw [hs, div_pow, Real.sq_sqrt hMp.le, Real.sq_sqrt h.le, inv_div]
  have hlog : log (R / M) = -2 * log s := by
    rw [hRM, log_inv, log_pow]; push_cast; ring
  have hRs : R * s = sqrt R * sqrt M := by
    rw [hs, mul_div_assoc', div_eq_iff hsR.ne']
    rw [show R * sqrt M = (sqrt R * sqrt R) * sqrt M by rw [Real.mul_self_sqrt h.le]]; ring
  rw [hlog, ← hRs]
  nlinarith [mul_le_mul_of_nonneg_left hl h.le]

/-- **Squared Hellinger distance and the information of a fair bit.** For probability vectors
`P, Q` with mixture `M = (P+Q)/2`, `Σ (√P - √Q)² / 4 ≤ (KL(P‖M) + KL(Q‖M)) / 2`. -/
theorem hellinger_le (P Q : T → ℝ) (hP : ∀ t, 0 ≤ P t) (hQ : ∀ t, 0 ≤ Q t)
    (hP1 : ∑ t, P t = 1) (hQ1 : ∑ t, Q t = 1) :
    (∑ t, (sqrt (P t) - sqrt (Q t))^2) / 4 ≤
      (kl P (fun t => (P t + Q t)/2) + kl Q (fun t => (P t + Q t)/2)) / 2 := by
  set M : T → ℝ := fun t => (P t + Q t)/2 with hMdef
  have hM : ∀ t, 0 ≤ M t := fun t => by simp only [hMdef]; linarith [hP t, hQ t]
  have hM1 : ∑ t, M t = 1 := by
    simp only [hMdef, ← sum_div, sum_add_distrib, hP1, hQ1]; norm_num
  have hone (R : T → ℝ) (hR : ∀ t, 0 ≤ R t) (hR1 : ∑ t, R t = 1) (hRM : ∀ t, R t / 2 ≤ M t) :
      ∑ t, (sqrt (R t) - sqrt (M t))^2 ≤ kl R M := by
    have he : ∑ t, (sqrt (R t) - sqrt (M t))^2 = ∑ t, (2*R t - 2*(sqrt (R t) * sqrt (M t))) := by
      have hx (t : T) : (sqrt (R t) - sqrt (M t))^2 =
          R t + M t - 2*(sqrt (R t) * sqrt (M t)) := by
        rw [sub_sq, Real.sq_sqrt (hR t), Real.sq_sqrt (hM t)]; ring
      simp only [hx, sum_sub_distrib, sum_add_distrib, hR1, hM1, ← mul_sum]
      ring
    rw [he]
    exact sum_le_sum fun t _ => hell_point (hR t) (hRM t)
  have h1 := hone P hP hP1 (fun t => by simp only [hMdef]; linarith [hQ t])
  have h2 := hone Q hQ hQ1 (fun t => by simp only [hMdef]; linarith [hP t])
  have hpt (t : T) : (sqrt (P t) - sqrt (Q t))^2 ≤
      2 * ((sqrt (P t) - sqrt (M t))^2 + (sqrt (Q t) - sqrt (M t))^2) := by
    nlinarith [sq_nonneg (sqrt (P t) + sqrt (Q t) - 2 * sqrt (M t))]
  have hs := sum_le_sum fun t (_ : t ∈ univ) => hpt t
  rw [← mul_sum, sum_add_distrib] at hs
  linarith

end Paper.Info

end Lemmata.BoundedIndependence

module

public import Lemmata.RelativeNash.MultiUpper

@[expose] public section

/-!
# Empirical play with a payoff floor and with additive slack (Section 4)

The sampling proof of Main Theorem 1 for payoffs in `[f,1]` uses the improved scale
`max{f, (ε/(2(k-1)))^(k-1)}`. Through the lift of Section 4 this gives lists of length
`O_k(ln(2n)/u_k)` for the hybrid condition (4.1).
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace Lemmata.RelativeNash.Multi
open Finset Real

variable {ι : Type} [Fintype ι] [DecidableEq ι] {α : ι → Type}
  [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]

theorem empirical_floor [∀ i, Nonempty (α i)] {A : ι → Pure α → ℝ} {f : ℝ} (hf : 0 ≤ f)
    (hfA : ∀ i s, f ≤ A i s) (hA1 : ∀ i s, A i s ≤ 1)
    (hk : 2 ≤ Fintype.card ι) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {T : ℕ} (hT0 : 0 < T)
    (hT : 64 * Real.log (4 * ∑ i, ((Fintype.card (α i) : ℝ) + 1)) ≤
      T * ε ^ 2 * max f ((ε / (2 * ((Fintype.card ι : ℝ) - 1))) ^ (Fintype.card ι - 1))) :
    ∃ ω : Fin T → Pure α, RelANE ε A (emp ω) := by
  have hA : ∀ i s, 0 ≤ A i s := fun i s => hf.trans (hfA i s)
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
  have hc1 : ∀ i, c i ≤ 1 := fun i => by
    by_cases h : A i (a i) = 0
    · simp [c, h]
    · simp only [c, h, ite_false]; exact hA1 i (a i)
  have hBf : ∀ i s, f ≤ B i s := fun i s => by
    simp only [B]
    rw [le_div_iff₀ (hc i)]
    nlinarith [hfA i s, hc1 i, hc i]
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
  set v0 := (ε / (2 * ((k : ℝ) - 1))) ^ (k - 1) with hv0def
  set v := max f v0 with hvdef
  have hvt : (t / ((k : ℝ) - 1)) ^ (k - 1) = v0 := by
    rw [hv0def, htdef]; congr 1; field_simp
  have hv0pos : 0 < v0 := by positivity
  have hvpos : 0 < v := lt_of_lt_of_le hv0pos (le_max_right _ _)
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
  have hMv0 : v0 ≤ M i :=
    calc v0 ≤ v0 * B i (a i) := le_mul_of_one_le_right hv0pos.le hone
      _ ≤ dev B x i (a i i) := hfloor
      _ ≤ M i := hdevM i _
  have hMf : f ≤ M i := (dev_ge_floor hBf hxd i (a i i)).trans (hdevM i _)
  have hMv : v ≤ M i := max_le hMf hMv0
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


/-- **Section 4, empirical strategies with additive slack.** For payoffs in `[0,1]`,
`0 ≤ ε, δ` with `0 < ε + δ ≤ 1`, lists of any common length `T` with
`64 ln(4 ∑ (|α_i|+1)) ≤ T ρ'² max{δ/(ε+2δ), (ρ'/(k-1))^(k-1)}`, `ρ' = (ε+δ)/2`, give a
hybrid `(ε,δ)`-approximate equilibrium in which every player plays the empirical
distribution of its list. -/
theorem empirical_hybrid [∀ i, Nonempty (α i)] {A : ι → Pure α → ℝ} (hA0 : ∀ i s, 0 ≤ A i s)
    (hA1 : ∀ i s, A i s ≤ 1) (hk : 2 ≤ Fintype.card ι) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hρ : 0 < ε + δ) (hρ1 : ε + δ ≤ 1) {T : ℕ} (hT0 : 0 < T)
    (hT : 64 * Real.log (4 * ∑ i, ((Fintype.card (α i) : ℝ) + 1)) ≤
      T * ((ε + δ) / 2) ^ 2 * max (δ / (ε + δ + δ))
        (((ε + δ) / 2 / (2 * ((Fintype.card ι : ℝ) - 1))) ^ (Fintype.card ι - 1))) :
    ∃ ω : Fin T → Pure α, HybANE ε δ A (emp ω) := by
  set f' := δ / (ε + δ + δ) with hf'
  have hs : 0 < ε + δ + δ := by linarith
  have hf0 : 0 ≤ f' := by positivity
  have hf1 : f' ≤ 1 := (div_le_one hs).mpr (by linarith)
  have hA'f : ∀ i s, f' ≤ f' + (1 - f') * A i s := fun i s => by
    have := mul_nonneg (sub_nonneg.mpr hf1) (hA0 i s); linarith
  have hA'1 : ∀ i s, f' + (1 - f') * A i s ≤ 1 := fun i s => by
    have := mul_le_mul_of_nonneg_left (hA1 i s) (sub_nonneg.mpr hf1); linarith
  obtain ⟨ω, hω⟩ := empirical_floor (A := fun j s => f' + (1 - f') * A j s) hf0 hA'f hA'1 hk
    (ε := (ε + δ) / 2) (by positivity) (by linarith) hT0 hT
  exact ⟨ω, hybrid_of_lift hA0 hA1 hε hδ hρ hω⟩

end Lemmata.RelativeNash.Multi

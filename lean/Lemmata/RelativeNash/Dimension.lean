module

public import Lemmata.RelativeNash.Family

@[expose] public section

/-!
Quantitative rounding for the binary lower bound. Keep a little extra slack
for the additive tolerance, allowing a strictly positive rational shift
depending only on the common dimension n.
-/

noncomputable section
namespace Lemmata.RelativeNash.Binary
open Real Scaling

variable {n L h k : ℕ} {u r ε δ : ℝ}

lemma choose_groups (hn : 64 ≤ n) (hr : 0 < r)
    (hu : r^3 ≤ u) (hu' : 64*u ≤ r^2) :
    ∃ L : ℕ, 2 ≤ L ∧ 32*L ≤ n ∧ r*L ≤ 1/32 ∧ 32*L*u ≤ r^2 ∧
      (n ≤ 64*L ∨ r^2 ≤ 48*L*u) := by
  have hn' : 64 ≤ (n:ℝ) := by exact_mod_cast hn
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu
  let x := r^2/(32*u)
  let L := ⌊min (n/32 : ℝ) x⌋₊
  have hx : 2 ≤ x := (le_div_iff₀ (by positivity : 0 < 32*u)).mpr (by linarith)
  have hlo : (2:ℝ) ≤ min (n/32 : ℝ) x := le_min (by linarith) hx
  have hl : (L:ℝ) ≤ min (n/32 : ℝ) x := Nat.floor_le (by linarith)
  have hl' : min (n/32 : ℝ) x < (L:ℝ) + 1 := Nat.lt_floor_add_one _
  obtain ⟨hl1,hl2⟩ := le_min_iff.mp hl
  have hL : 2 ≤ L := Nat.le_floor (by exact_mod_cast hlo)
  have hL' : 2 ≤ (L:ℝ) := by exact_mod_cast hL
  have hh : (L:ℝ)*(32*u) ≤ r^2 := (le_div_iff₀ (by positivity)).mp hl2
  refine ⟨L, hL, ?_, ?_, by linarith only [hh], ?_⟩
  · have hh' : 32 * (L:ℝ) ≤ n := by linarith only [hl1]
    exact_mod_cast hh'
  · apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr)
    linarith only [hh,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) L)]
  · rcases min_lt_iff.mp hl' with h | h
    · left
      have hh' : (n:ℝ) ≤ 64 * L := by linarith only [h, hL']
      exact_mod_cast hh'
    · right
      have hh' : r^2 ≤ ((L:ℝ)+1)*(32*u) :=
        (div_le_iff₀ (by positivity)).mp h.le
      linarith only [hh',mul_le_mul_of_nonneg_right hL' hu0.le]

lemma choose_inner (hL : 1 ≤ L) (hn : 2*L ≤ n) :
    ∃ h : ℕ, 1 ≤ h ∧ 2*L*h ≤ n ∧ n ≤ 4*L*h := by
  have hL' : 0 < (L:ℝ) := Nat.cast_pos.mpr (by omega)
  have hn' : 2*(L:ℝ) ≤ n := by exact_mod_cast hn
  let x := (n:ℝ)/(2*L)
  have hx : 1 ≤ x := (one_le_div (by positivity)).mpr hn'
  let h := ⌊x⌋₊
  have hh : (h:ℝ) ≤ x := Nat.floor_le (by linarith)
  have hh' : x < h + (1:ℝ) := Nat.lt_floor_add_one _
  refine ⟨h, Nat.floor_pos.mpr hx, ?_, ?_⟩
  · have hl := (le_div_iff₀ (show 0 < 2*(L:ℝ) by positivity)).mp hh
    have hl' : 2*(L:ℝ)*h ≤ n := by linarith only [hl]
    exact_mod_cast hl'
  · have h1 : 1 ≤ (h:ℝ) := by exact_mod_cast (show 1 ≤ h from Nat.floor_pos.mpr hx)
    have hl : (n:ℝ) ≤ (h:ℝ)*2*(2*L) :=
      (div_le_iff₀ (by positivity)).mp (by linarith only [hh',h1])
    have hl' : (n:ℝ) ≤ 4*(L:ℝ)*h := by linarith only [hl]
    exact_mod_cast hl'

lemma error_slack (hn : 32*L ≤ n) (hr : 0 < r) (hδ : 0 ≤ δ)
    (he : r = ε+δ) (hu : r*δ ≤ u) (hl : 32*L*u ≤ r^2) {γ : ℝ} (hγ : γ ≤ r/n) :
    ε + (δ+γ)*L ≤ 17/16*r := by
  have h₁ : δ*L ≤ r/32 := by
    apply le_of_mul_le_mul_left _ hr
    linarith only [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) L),hl]
  have h₂ : γ*L ≤ r/32 := by
    have hL : 32*(L:ℝ) ≤ n := by exact_mod_cast hn
    have hh := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ r/n)
    have hh' : r/n*n ≤ r := by
      rcases (Nat.cast_nonneg (α := ℝ) n).eq_or_lt with h | h
      · rw [← h, mul_zero]; exact hr.le
      · exact (div_mul_cancel₀ _ h.ne').le
    linarith only [hh,hh',mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg (α := ℝ) L)]
  linarith only [h₁,h₂,he,hδ]

/-- At larger errors one constant-sum game suffices. -/
lemma choose_bias (hn : 64 ≤ n) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hr : 0 < r) (he : r = ε+δ) {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ r/n)
    (hsmall : 3*ε+4*(δ+γ) < 1) :
    ∃ b : ℝ, 2*r ≤ b ∧ b ≤ 5*r ∧ b < 1 ∧ 2*ε + 4*(δ+γ) < (1-ε)*b := by
  have h1 : 0 < 1-ε := by linarith
  have hn' : 64 ≤ (n:ℝ) := by exact_mod_cast hn
  have h2 : γ ≤ r/64 :=
    hγ'.trans (div_le_div_of_nonneg_left hr.le (by norm_num) hn')
  have h3 : 5*r ≤ 2 := by linarith
  let x := (2*ε+4*(δ+γ))/(1-ε)
  have hx : 2*r ≤ x := by
    apply (le_div_iff₀ h1).mpr
    linarith only [he,hδ,hγ,mul_nonneg hr.le hε]
  have hu : x < min (5*r) 1 := by
    apply lt_min
    · apply (div_lt_iff₀ h1).mpr
      linarith only [he,h2,hr,mul_le_mul_of_nonneg_right h3 hε]
    · apply (div_lt_iff₀ h1).mpr
      linarith
  obtain ⟨b,hb,hb'⟩ := exists_between hu
  exact ⟨b,hx.trans hb.le,(lt_min_iff.mp hb').1.le,(lt_min_iff.mp hb').2,
    by rw [mul_comm (1-ε)]; exact (div_lt_iff₀ h1).mp hb⟩

lemma small_dimension (hu : 0 < u) (hn : n ≤ 64*L) (k : ℕ) :
    log (1+n*u) ≤ 307200 * L * ((k:ℝ)+1) * u := by
  have hn' : (n:ℝ) ≤ 64 * L := by exact_mod_cast hn
  have hh := log_le_sub_one_of_pos (by positivity : 0 < 1+(n:ℝ)*u)
  linarith only [hh,mul_le_mul_of_nonneg_right hn' hu.le,
    show 0 ≤ (L:ℝ)*u by positivity, show 0 ≤ (L:ℝ)*k*u by positivity]

lemma comparison {b : ℝ} (hb : 0 < b) (hu : 0 < u)
    (hn : n ≤ 4*L*h) (hl : 4*L*u ≤ b^2)
    (ha : n ≤ 64*L ∨ b^2 ≤ 4800*L*u) (hk : threshold h b ≤ (k:ℝ)+1) :
    log (1+n*u) ≤ 307200 * L * ((k:ℝ)+1) * u := by
  rcases ha with ha | ha
  · exact small_dimension hu ha _
  have hn' : (n:ℝ) ≤ 4*(L:ℝ)*h := by exact_mod_cast hn
  have hlog : log (1+n*u) ≤ log (1+h*b^2) := by
    apply log_le_log (by positivity)
    linarith only [mul_le_mul_of_nonneg_right hn' hu.le,
      mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) h)]
  rw [threshold, div_le_iff₀ (by positivity)] at hk
  linarith only [hlog,hk, mul_le_mul_of_nonneg_left ha (show 0 ≤ (k:ℝ)+1 by positivity)]

end Lemmata.RelativeNash.Binary

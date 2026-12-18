module

public import Lemmata.BoundedIndependence.LPPCP.Estimates
public import Lemmata.BoundedIndependence.LPPCP.Witness
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Theorem 1 of the draft, with the dimension and both finite support types
universally quantified *after* the constants. The shift may also vary. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Real Filter
namespace LPPCP
variable {X Y : Type} [Fintype X] [Fintype Y] {m t : ℕ} {u : X → Cube m} {v : Y → Cube m}
  {μ : Law X} {ν : Law Y} {η b : ℝ}

omit [Fintype X] [Fintype Y] in
lemma RankLB.weaken {M : X → Y → ℝ} {a b : ℝ} (h : RankLB M a) (hle : b ≤ a) : RankLB M b :=
  fun r hr => hle.trans (h r hr)

/-- A free-parameter version. Taking `b ≈ (t η^11)^(1/7)` makes both exponents visible. -/
theorem separated_explicit (hu : UniformTo μ u t) (hv : UniformTo ν v t) (hm : 0 < m)
    (hη : 0 < η) (hη' : η ≤ 1) (hb : 512 ≤ b) (h : b^7 ≤ t * η^11) :
    RankLB (slack u v η) (η/8 * exp (b/4096)) := by
  have ht : 4 ≤ t := by
    have hl := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 512) hb 7
    have hu' := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) t) (pow_le_one₀ hη.le hη' (n := 11))
    have he : (4:ℝ) ≤ t := by linarith only [hl,h,hu']
    exact_mod_cast he
  let D := t/4
  let l := ⌊b/(128*η)⌋₊
  have hD : 1 ≤ D := by unfold D; omega
  have hD' : 4*D ≤ t := by unfold D; omega
  have hD'' : (t:ℝ) ≤ 8*D := by exact_mod_cast (show t ≤ 8*D by unfold D; omega)
  have hl : 4 ≤ l := Nat.le_floor ((le_div_iff₀ (by positivity)).mpr (by push_cast; linarith))
  have hl' : (l:ℝ)*(128*η) ≤ b := (le_div_iff₀ (by positivity)).mp
    (Nat.floor_le (div_nonneg (by linarith) (by positivity)))
  have he : 2^45*(l:ℝ)^7 ≤ D*η^4 := by
    have h₁ := (pow_le_pow_left₀ (by positivity) hl' 7).trans h
    have h₂ := h₁.trans (mul_le_mul_of_nonneg_right hD'' (by positivity))
    apply le_of_mul_le_mul_right _ (pow_pos hη 7)
    linarith only [h₂,show (0:ℝ) ≤ D*η^11 by positivity]
  have hp := square_for_shift m hη hη' hl he
  have hr := separated hu hv hD' hD hm hη hη' (sq_sqrt (sub_nonneg.mpr hη')) (by positivity) hp
  apply hr.weaken
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_monotone
  have hlt : b < ((l:ℝ)+1)*(128*η) := (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  linarith

lemma exponential_budget {α γ a : ℝ} (hα : 0 < α) (hγ : 0 < γ) (_ha : 0 ≤ a) (ha' : a < 1/11) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ (t : ℕ) (η : ℝ),
      α*n ≤ t → γ*(n:ℝ)^(-a) ≤ η →
      ∃ b : ℝ, 512 ≤ b ∧ b^7 ≤ t*η^11 ∧
        exp (c*(n:ℝ)^((1-11*a)/7)) ≤ η/8 * exp (b/4096) := by
  let r := (1-11*a)/7
  have hr : 0 < r := by unfold r; linarith
  let d := min 1 (α*γ^11)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d^7 ≤ α*γ^11 := by
    apply le_trans _ (show d ≤ α*γ^11 from min_le_right _ _)
    simpa using pow_le_pow_of_le_one hd.le (show d ≤ 1 from min_le_left _ _) (by decide : 1 ≤ 7)
  refine ⟨d/8192, by positivity, ?_⟩
  have ht : Tendsto (fun n : ℕ => d*(n:ℝ)^r) atTop atTop :=
    Tendsto.const_mul_atTop hd ((tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop)
  have hl := (isLittleO_log_rpow_atTop hr).bound (show 0 < d/16384 by positivity)
  filter_upwards [eventually_ge_atTop (1:ℕ), ht.eventually (eventually_ge_atTop 512),
    ht.eventually (eventually_ge_atTop (16384*(log 8-log γ))),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hl] with n hn hb hγ' hlog
  intro t η ht' hη
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith
  have hp : 0 < η := lt_of_lt_of_le (by positivity) hη
  refine ⟨d*(n:ℝ)^r,hb,?_,?_⟩
  · rw [mul_pow, ← rpow_mul_natCast hn₀.le]
    calc
      _ ≤ (α*γ^11)*(n:ℝ)^(r*(↑(7:ℕ):ℝ)) := mul_le_mul_of_nonneg_right hd' (by positivity)
      _ = (α*n)*(γ*(n:ℝ)^(-a))^11 := by
        rw [mul_pow γ, ← rpow_mul_natCast hn₀.le]
        rw [show r*(↑(7:ℕ):ℝ) = -a*(↑(11:ℕ):ℝ)+1 by unfold r; push_cast; ring,
          rpow_add_one hn₀.ne']; ring
      _ ≤ _ := by gcongr
  · have he := log_le_log (by positivity) hη
    rw [log_mul hγ.ne' (by positivity), log_rpow hn₀] at he
    simp only [Real.norm_eq_abs, abs_of_nonneg (log_nonneg hn'), abs_of_nonneg (rpow_nonneg hn₀.le r)] at hlog
    have hadd : d/8192*(n:ℝ)^r ≤ log (η/8) + d*(n:ℝ)^r/4096 := by
      rw [log_div hp.ne' (by norm_num)]
      linarith only [he,hlog,hγ', mul_le_mul_of_nonneg_right (show a ≤ 1 by linarith) (log_nonneg hn')]
    have h := exp_monotone hadd
    rw [exp_add, exp_log (by positivity : 0 < η/8)] at h
    exact h

/-- Uniform asymptotic statement for both constant and vanishing shifts. -/
theorem separated_power {α γ a : ℝ} (hα : 0 < α) (hγ : 0 < γ) (ha : 0 ≤ a) (ha' : a < 1/11) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ {m t : ℕ} {η : ℝ},
      0 < m → α*n ≤ t → γ*(n:ℝ)^(-a) ≤ η → η ≤ 1 →
      ∀ {X Y : Type} [Fintype X] [Fintype Y] {μ : Law X} {ν : Law Y} {u : X → Cube m} {v : Y → Cube m},
        UniformTo μ u t → UniformTo ν v t →
        RankLB (slack u v η) (exp (c*(n:ℝ)^((1-11*a)/7))) := by
  obtain ⟨c,hc,h⟩ := exponential_budget hα hγ ha ha'
  refine ⟨c,hc,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with n hn hn'
  intro m t η hm ht hη he X Y _ _ μ ν u v hu hv
  obtain ⟨b,hb,hb',hle⟩ := hn t η ht hη
  have hp : 0 < η := lt_of_lt_of_le (by have : 0 < n := hn'; positivity) hη
  exact (separated_explicit hu hv hm hp he hb hb').weaken hle

/-- Theorem 1. Separation is needed for nonnegativity, not for excluding small
factorizations. The separated, nonnegative case is stated explicitly here. -/
theorem separated_supports (hη : 0 < η) (hη' : η < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℕ in atTop, ∀ {m : ℕ}, t ≤ m →
      ∀ {X Y : Type} [Fintype X] [Fintype Y] {μ : Law X} {ν : Law Y} {u : X → Cube m} {v : Y → Cube m},
        UniformTo μ u t → UniformTo ν v t → (∀ x y, η ≤ dist (u x) (v y) / m) →
        (∀ x y, 0 ≤ slack u v η x y) ∧ RankLB (slack u v η) (exp (c*(t:ℝ)^(1/7:ℝ))) := by
  obtain ⟨c,hc,h⟩ := separated_power (α := 1) (a := 0) one_pos hη le_rfl (by norm_num)
  refine ⟨c,hc,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with t ht ht'
  intro m hm X Y _ _ μ ν u v hu hv hs
  refine ⟨fun x y => sub_nonneg.mpr (hs x y), ?_⟩
  simpa using ht (η := η) (by omega : 0 < m) (by simp) (by simp) (by linarith) hu hv
end LPPCP

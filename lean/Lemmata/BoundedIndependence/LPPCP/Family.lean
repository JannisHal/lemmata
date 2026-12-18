module

public import Lemmata.BoundedIndependence.LPPCP.Theorem
public import Lemmata.BoundedIndependence.LPPCP.Distant

/-! Corollaries 2 and 3 together. `n` indexes multiples of three: the number of
variables is `3*n`, the number of equations is `n*L`. Both cosets use exactly the
same equations. Constants in all exponents are independent of n. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Filter Real
namespace LPPCP
variable {n m t : ℕ} {a α γ δ η ρ : ℝ} {A : System n m} {b : Cube m}

def raw (A : System n m) (b : Cube m) (s : ℝ) (x y : Cube n) := wt (rhs A b (xor x y)) - s

def nearDistance (a : ℝ) (m : ℕ) := ⌊(m:ℝ)^(1-a)⌋₊

lemma coset_power (hα : 0 < α) (hγ : 0 < γ) (ha : 0 ≤ a) (ha' : a < 1/11) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop, ∀ {n t : ℕ} {A : System n m} (b : Cube m) {η : ℝ},
      DualDistance A t → α*m ≤ t → γ*(m:ℝ)^(-a) ≤ η → η ≤ 1 →
      RankLB (cosetSlack A b η) (exp (c*(m:ℝ)^((1-11*a)/7))) := by
  obtain ⟨c,hc,h⟩ := separated_power hα hγ ha ha'
  refine ⟨c,hc,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with m h hp
  intro n t A b η hd ht hη he
  have hr := h hp ht hη he (hd.translate b) hd.uniform
  have heq : cosetSlack A b η = slack (rhs A b) (eval A) η := by
    funext x y; simp [cosetSlack,slack,dist_coset]
  rw [heq]; exact hr

lemma near_bounds (ha : 0 < a) (ha' : a < 1/11) (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, (1:ℝ) ≤ nearDistance a m ∧
      (m:ℝ)^(-a)/2 ≤ (nearDistance a m : ℝ)/m ∧ (nearDistance a m:ℝ) < δ*m := by
  have h₁ := (tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h₂ := (tendsto_rpow_atTop (show 0 < 1-a by linarith)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (1:ℕ), h₁.eventually (eventually_gt_atTop (1/δ)),
    h₂.eventually (eventually_ge_atTop 2)] with m hm h₁ h₂
  change 1/δ < (m:ℝ)^a at h₁
  change 2 ≤ (m:ℝ)^(1-a) at h₂
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have hl : (m:ℝ)^(1-a) < (nearDistance a m:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨by linarith, (le_div_iff₀ hp).mpr ?_, (Nat.floor_le (by positivity)).trans_lt ?_⟩
  · have he : (m:ℝ)^(-a) * m = (m:ℝ)^(1-a) := by rw [← rpow_add_one hp.ne']; congr 1; ring
    linarith only [he,hl,h₂]
  · rw [rpow_sub hp, rpow_one, div_lt_iff₀ (by positivity)]
    nlinarith only [mul_lt_mul_of_pos_right ((div_lt_iff₀ hδ).mp h₁) hp]

lemma hosts (hδ : 0 < δ) (hδ' : δ < 1/2) :
    ∃ (L : ℕ) (α : ℝ), 1 ≤ L ∧ 0 < α ∧ ∀ᶠ n : ℕ in atTop,
      ∃ (A : System (3*n) (n*L)) (t : ℕ) (b : Cube (n*L)) (d : ℝ),
      Regular3Xor A L ∧ DualDistance A t ∧ α*(n*L:ℕ) ≤ t ∧ Minimum A b d ∧ δ*(n*L:ℕ) ≤ d := by
  have hp : 0 < 1/2-δ := by linarith
  obtain ⟨L,hL⟩ := exists_nat_gt (3/(1/2-δ)^2)
  have hL' : 1 ≤ L := by
    have hl := lt_trans (by positivity) hL
    exact_mod_cast (show (0:ℝ) < L from hl)
  have hf := Host.fraction_pos L
  refine ⟨L,Host.fraction L/(2*L),hL',by positivity,?_⟩
  have ht := Tendsto.const_mul_atTop hf (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop 2)] with n hn
  let t := ⌊Host.fraction L * n⌋₊
  have h₂ : 2 ≤ t := Nat.le_floor (by simpa using hn)
  obtain ⟨A,hA,hdual⟩ := Host.regular_host hL' (Nat.floor_le (by positivity : 0 ≤ Host.fraction L*n)) h₂
  obtain ⟨b,d,hd,hd'⟩ := distant_coset hδ hδ' ((div_lt_iff₀ (by positivity)).mp hL).le A
  refine ⟨A,t,b,d,hA,hdual,?_,hd,hd'⟩
  rw [Nat.cast_mul, show Host.fraction L/(2*L)*(n*L:ℝ) = Host.fraction L*n/2 by field_simp]
  have he : Host.fraction L*n < (t:ℝ)+1 := Nat.lt_floor_add_one _
  linarith

lemma Minimum.le {d : ℝ} (hd : Minimum A b d) : d ≤ m := by
  apply le_trans (hd.1 (zeroWord n))
  exact dist_le _ _

/-- The two hard slacks on one host. The far slack is also hard with shift `ρ*d`.
Here and below rank lower bounds quantify over all finite nonnegative factorizations. -/
structure HardPair (A : System n m) (b b' : Cube m) (d η δ ρ a R R' : ℝ) : Prop where
  far : Minimum A b d
  distant : δ*m ≤ d
  near : Minimum A b' (nearDistance a m)
  different : (nearDistance a m:ℝ) < d
  normalized : RankLB (cosetSlack A b η) R
  relative : RankLB (raw A b (ρ*d)) R
  vanishing : RankLB (raw A b' (ρ*nearDistance a m)) R'

/-- Corollaries 2 and 3. No host-existence, dual-distance, or analytic premise. -/
theorem single_coset (hη : 0 < η) (hηδ : η < δ) (hδ : δ < 1/2)
    (hρ : 0 < ρ) (hρ' : ρ < 1) (ha : 0 < a) (ha' : a < 1/11) :
    ∃ (L : ℕ) (c c' : ℝ), 1 ≤ L ∧ 0 < c ∧ 0 < c' ∧ ∀ᶠ n : ℕ in atTop,
      ∃ (A : System (3*n) (n*L)) (b b' : Cube (n*L)) (d : ℝ), Regular3Xor A L ∧
        HardPair A b b' d η δ ρ a (exp (c*((n*L:ℕ):ℝ)^(1/7:ℝ)))
          (exp (c'*((n*L:ℕ):ℝ)^((1-11*a)/7))) := by
  have hδ' := hη.trans hηδ
  obtain ⟨L,α,hL,hα,hh⟩ := hosts hδ' hδ
  obtain ⟨c,hc,h⟩ := coset_power (a := 0) hα (show 0 < min η (ρ*δ) by positivity) le_rfl (by norm_num)
  obtain ⟨c',hc',h'⟩ := coset_power hα (show 0 < ρ/2 by positivity) ha.le ha'
  refine ⟨L,c,c',hL,hc,hc',?_⟩
  have ht : Tendsto (fun n : ℕ => n*L) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right n hL) tendsto_id
  filter_upwards [hh,ht.eventually h,ht.eventually h',ht.eventually (near_bounds ha ha' hδ'),
    ht.eventually (eventually_ge_atTop 1)] with n hh h h' hk hm
  obtain ⟨A,t,b,d,hA,hT,ht',hd,hfar⟩ := hh
  have hn : (0:ℝ) < (n*L:ℕ) := by exact_mod_cast (show 0 < n*L from hm)
  have hdiff := hk.2.2.trans_le hfar
  obtain ⟨b',hb',_⟩ := hd.trim _ hdiff.le
  refine ⟨A,b,b',d,hA,hd,hfar,hb',hdiff,?_,?_,?_⟩
  · simpa using h b (η := η) hT ht' (by simp) (by linarith)
  · apply raw_rank hm
    have he : min η (ρ*δ) ≤ ρ*d/(n*L:ℕ) := by
      apply le_trans (min_le_right _ _); rw [le_div_iff₀ hn,mul_assoc]
      exact mul_le_mul_of_nonneg_left hfar hρ.le
    have he' : ρ*d/(n*L:ℕ) ≤ 1 := (div_le_one hn).mpr (by nlinarith [hd.le])
    simpa using h b hT ht' (by simpa using he) he'
  · apply raw_rank hm
    apply h' b' hT ht'
    · have hsmall := mul_le_mul_of_nonneg_left hk.2.1 hρ.le
      rw [mul_div_assoc] ; linarith only [hsmall]
    · rw [div_le_one hn]; nlinarith [hb'.le, hk.1]

/-- In particular, the exponent at `a = 1/22` is `1/14`. -/
theorem one_fourteenth (hη : 0 < η) (hηδ : η < δ) (hδ : δ < 1/2) (hρ : 0 < ρ) (hρ' : ρ < 1) :
    ∃ (L : ℕ) (c c' : ℝ), 1 ≤ L ∧ 0 < c ∧ 0 < c' ∧ ∀ᶠ n : ℕ in atTop,
      ∃ (A : System (3*n) (n*L)) (b b' : Cube (n*L)) (d : ℝ), Regular3Xor A L ∧
        HardPair A b b' d η δ ρ (1/22) (exp (c*((n*L:ℕ):ℝ)^(1/7:ℝ)))
          (exp (c'*((n*L:ℕ):ℝ)^(1/14:ℝ))) := by
  simpa only [show (1-11*(1/22:ℝ))/7 = 1/14 by norm_num] using
    single_coset (a := 1/22) hη hηδ hδ hρ hρ' (by norm_num) (by norm_num)
end LPPCP

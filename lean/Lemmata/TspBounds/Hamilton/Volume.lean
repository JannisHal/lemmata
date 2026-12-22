module

public import Lemmata.TspBounds.Hamilton.Stack
public import Lemmata.TspBounds.Common.Volume

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! A volume estimate with an explicit reserve for selecting the layout.
We count 10^7 independent layers and add eight closing layers later. -/
noncomputable section
namespace Hamilton
open Finset TspCount Row Filter
open FixedHost.Rank (Cube)
open scoped BigOperators

def steps : ℕ := 10000000
def target : ℕ := 3805400
def tails : ℕ := 8

lemma volume_scale (n : ℕ) :
    (2:ℝ)^(200*n) * (lam^n)^steps ≤ t^(target*n) := by
  have hl := lam_pos
  have h := pow_le_pow_left₀ (by positivity) volume.le (200*n)
  rw [mul_pow,← pow_mul,← pow_mul] at h
  rw [← pow_mul,mul_comm n steps,show steps*n = 50000*(200*n) by unfold steps; omega,
    show target*n = 19027*(200*n) by unfold target; omega]
  exact h

theorem rare :
    ∀ᶠ n : ℕ in atTop,
    4 * (2:ℝ)^(3*n) * estimate steps n < t^(target*n) := by
  filter_upwards [absorb_poly 3 (by norm_num) (3*steps) (show (1:ℝ) < 2 by norm_num),
    eventually_ge_atTop (1:ℕ)] with n hn hn'
  have hl := lam_pos
  have he : (Fintype.card (Lane n) : ℝ) = 3*n := by simp [Lane,mul_comm]
  unfold estimate loss
  rw [he,mul_pow,← pow_mul]
  calc
    _ = (2:ℝ)^(2+3*n+6*n) * (3*n+1)^(3*steps) * (lam^n)^steps := by
      rw [pow_add,pow_add]; ring
    _ ≤ 2^(2+3*n+6*n) * 2^n * (lam^n)^steps := by gcongr
    _ < 2^(200*n) * (lam^n)^steps := by
      rw [← pow_add]
      exact mul_lt_mul_of_pos_right (pow_lt_pow_right₀ (by norm_num) (by omega)) (by positivity)
    _ ≤ _ := volume_scale n

variable {l n : ℕ}
/-- Arbitrary toggles indexed by seed. The two fixed bits a,s of a
row stay unchanged when b is translated. -/
def sound (ω : Stack l n) (r : Label l n) (w : Word n → Cube (Site l n)) : Prop :=
  ∀ v x, target*n < score ω (translated (w v) r) x

lemma sound_of_small (ω : Stack l n) (r : Label l n) (w : Word n → Cube (Site l n))
    (h : (∑ v, Z ω (translated (w v) r)) < t^(target*n)) : sound ω r w := by
  intro v x
  have hv := single_le_sum (s := univ) (f := fun z => Z ω (translated (w z) r))
    (fun z _ => nonneg _ _) (mem_univ v)
  have ht := t_pos
  have hx := single_le_sum (s := univ) (f := fun y => t ^ score ω (translated (w v) r) y)
    (fun _ _ => by positivity) (mem_univ x)
  by_contra! hh
  exact (h.not_ge ((pow_le_pow_of_le_one ht.le t_lt.le hh).trans (hx.trans hv)))

def fraction (ω : Stack l n) (w : Word n → Cube (Site l n)) :=
  (𝔼 r, ∑ v, Z ω (translated (w v) r)) / t^(target*n)

lemma fraction_nn (ω : Stack l n) (w : Word n → Cube (Site l n)) :
    0 ≤ fraction ω w :=
  div_nonneg (expect_nonneg fun _ _ => sum_nonneg fun _ _ => nonneg _ _) (pow_nonneg t_pos.le _)

lemma choose_label (ω : Stack l n) (w : Word n → Cube (Site l n))
    (h : fraction ω w < 1) : ∃ r, sound ω r w := by
  rw [fraction,div_lt_iff₀ (pow_pos t_pos _),one_mul] at h
  obtain ⟨r,hr⟩ := have_small h
  exact ⟨r,sound_of_small ω r w hr⟩

theorem expected_fraction :
    ∀ᶠ n : ℕ in atTop, ∀ w : Stack steps n → Word n → Cube (Site steps n),
      (𝔼 ω, fraction ω (w ω)) < 1/4 := by
  filter_upwards [rare] with n hn w
  have hh := union_estimate w
  have he : (Fintype.card (Word n):ℝ) = 2^(3*n) := by simp [Word,Cube,Lane,mul_comm]
  rw [he] at hh
  simp only [fraction,div_eq_mul_inv,← expect_mul]
  rw [← div_eq_mul_inv,div_lt_iff₀ (pow_pos t_pos _)]
  linarith

end Hamilton

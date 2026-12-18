module

public import Lemmata.BoundedIndependence.FixedHost.Analysis.Block
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank
open Finset
open scoped BigOperators symmDiff

variable {I : Type} [DecidableEq I] [Fintype I]

open Real (exp)

namespace Split

/-!
Choose the pointwise allowance exp(2n/p) τ/v, where n is the
remaining depth and v the remaining time. It covers the whole
input when v ≤ τ, and absorbs the lost duration in the child calls.
-/

def price (p τ v : ℝ) (n : ℕ) := exp (2*n/p) * τ / v

variable {p τ v k : ℝ} {n i : ℕ} {W : Field I}

lemma price_pos (hτ : 0 < τ) (hv : 0 < v) (p : ℝ) (n : ℕ) :
    0 < price p τ v n := by unfold price; positivity

lemma price_stop (hp : 0 < p) (hv : 0 < v) (ht : v ≤ τ) (n : ℕ) :
    1 ≤ price p τ v n := by
  rw [price,le_div_iff₀ hv,one_mul]
  exact ht.trans (le_mul_of_one_le_left (hv.le.trans ht)
    (Real.one_le_exp_iff.mpr (by positivity)))

lemma price_child (hp : 0 < p) (hv : 0 < v) (ht : 0 < τ) (hi : span i ≤ p) (n : ℕ) :
    price p τ (v-time p v i) n ≤ price p τ v n * (1+span i/p) := by
  have hh : 0 < v-time p v i := by linarith [time_le hp hv hi]
  have hx : v ≤ (v-time p v i)*(1+span i/p) := by
    unfold time
    field_simp
    nlinarith [mul_nonneg (span_pos i).le (sub_nonneg.mpr hi)]
  have he : exp (2*n/p) * τ ≤ (exp (2*n/p) * τ / v) * ((v-time p v i)*(1+span i/p)) := by
    calc
      _ = exp (2*n/p) * τ / v * v := (div_mul_cancel₀ _ hv.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hx (by positivity)
  rw [price,price,div_le_iff₀ hh]
  linarith

lemma price_parent (_hp : 0 < p) (hv : 0 < v) (ht : 0 < τ) (n : ℕ) :
    price p τ v n * (1+2/p) ≤ price p τ v (n+1) := by
  have he : price p τ v (n+1) = price p τ v n * exp (2/p) := by
    unfold price
    push_cast
    rw [show (2:ℝ)*(n+1)/p = 2*n/p + 2/p by ring,Real.exp_add]
    ring
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (price_pos ht hv p n).le
  linarith [Real.add_one_le_exp (2/p)]

lemma block_price (hp : 0 < p) (hv : 0 < v) (ht : 0 < τ) (n i : ℕ)
    {x z : ℝ} (hz : 0 ≤ z) (hx : x ≤ z) :
    price p τ v n * (x + (1+spent i)/p*z) ≤ price p τ v (n+1) * z := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (price_parent hp hv ht n) hz)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (price_pos ht hv p n).le
  have h : (1 + spent i)/p ≤ 2/p := by
    exact div_le_div_of_nonneg_right (by linarith [spent_le i]) hp.le
  linarith [mul_le_mul_of_nonneg_right h hz]

lemma tree (i : ℕ) (hτ : 0 < τ) (n : ℕ) {v : ℝ} (hv : 0 < v)
    {W : Field I} (hw : ∀ x, 0 ≤ W x) :
    Fits (τ/4) (65536 * span i) n (heat v W)
      (fun x => price (span i) τ v n * heat v W x) (decay n * len W) := by
  have hp := span_pos i
  induction n generalizing v W with
  | zero =>
    refine Fits.empty (heat_nn hv.le hw) (heat v W) (heat_nn hv.le hw) ?_ ?_
    · simpa [decay] using len_heat hv.le W
    · intro x
      exact le_add_of_nonneg_left (mul_nonneg (price_pos hτ hv _ _).le (heat_nn hv.le hw x))
  | succ n ih =>
    by_cases hstop : v ≤ τ
    · refine Fits.empty (heat_nn hv.le hw) (fun _ => 0) (fun _ => le_rfl) ?_ ?_
      · rw [len_zero]
        exact mul_nonneg (decay_pos _).le (len_nn W)
      · intro x
        rw [add_zero]
        exact le_mul_of_one_le_left (heat_nn hv.le hw x) (price_stop hp hv hstop _)
    have hc : Children I (τ/4) (65536 * span i) n (span i) v
        (price (span i) τ v n) := by
      intro j hj E he
      have hh : 0 < v - time (span i) v j := by linarith [time_le hp hv hj]
      exact (ih hh he).relax (fun x => mul_le_mul_of_nonneg_right
        (price_child hp hv hτ hj n) (heat_nn hh.le he x)) le_rfl
    obtain ⟨F,hs,hm,hf⟩ := block hp hv (price_pos hτ hv _ _).le hw hc (i := i) le_rfl
    have he : time (span i) v i = v/2 := by
      rw [time]
      field_simp
    rw [he] at hs hm hf
    let A := F.dampen (rho (v-v/2))
    have ht : 0 ≤ v-v/2 := by linarith
    have hA : Smooth A (τ/4) (65536 * span i) (heat v W) := by
      have hh := hs.later (by linarith) ht
      rw [heat_relay] at hh
      exact hh.widen (heat_nn hv.le hw) (by linarith) (by linarith) (limit_le i)
        (fun _ => le_rfl)
    have hu (x) : A.mass x + rest v (v/2) W F x = heat v W x := by
      rw [show A.mass = heat (v-v/2) F.mass from F.mass_dampen _ (rho_sq ht)]
      unfold rest
      ring
    refine ((hf.done (by linarith) hA hu)).relax ?_ ?_
    · intro x
      exact block_price hp hv hτ n i (heat_nn hv.le hw x) (by linarith [hu x,A.mass_nn x])
    · have hdec : decay (n+1) = decay n * (1/2) := pow_succ _ _
      rw [hdec]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [spent_le i])
        (decay_pos n).le) (len_nn W)

lemma decay_bound (n : ℕ) : decay n ≤ exp (-(n:ℝ)/2) := by
  have he : (1/2:ℝ) ≤ exp (-1/2) := by linarith [Real.add_one_le_exp (-1/2)]
  rw [show -(n:ℝ)/2 = (n:ℝ)*(-1/2) by ring,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) he n

lemma start (i : ℕ) (hv : 0 < v) (hw : ∀ x, 0 ≤ W x) :
    ∃ (F : Frame I) (γ : Field I), (∀ x, 0 ≤ γ x) ∧
      len γ ≤ exp (-64*span i)*len W ∧
      Smooth F (v*exp (-300)/4) (65536*span i)
        (fun x => 128*span i*heat v W x) ∧
      (∀ x, F.mass x ≤ heat v W x) ∧
      ∀ x, heat v W x - F.mass x ≤ exp (-2)/4 * heat v W x + γ x := by
  let d : ℕ := 128*2^i
  have hd : (d:ℝ) = 128*span i := by simp [d,span]
  have hp := span_pos i
  have ht : 0 < v*exp (-300) := by positivity
  obtain ⟨F,γ,hγ,hl,hs,hm,he⟩ := tree i ht d hv hw
  rw [hd] at hs
  refine ⟨F,γ,hγ,hl.trans ?_,hs,hm,?_⟩
  · have hh := decay_bound d
    rw [hd,show -(128 * span i) / 2 = -64 * span i by ring] at hh
    exact mul_le_mul_of_nonneg_right hh (len_nn W)
  · have hh : price (span i) (v * exp (-300)) v d ≤ exp (-2)/4 := by
      rw [price,hd,show 2*(128*span i)/span i = 256 by field_simp; ring,
        show exp 256 * (v * exp (-300)) / v = exp 256 * exp (-300) by field_simp,
        ← Real.exp_add,le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
      have heq : exp (-2) = exp (256 + -300) * exp 42 := by rw [← Real.exp_add]; norm_num
      rw [heq]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 42]) (Real.exp_pos _).le
    exact fun x => (he x).trans
      (add_le_add (mul_le_mul_of_nonneg_right hh (heat_nn hv.le hw x)) le_rfl)

end Split
end FixedHost.Rank

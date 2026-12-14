module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Stock

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! All assignments on a random block, including adaptively chosen
ones. The expected absolute Fourier sum is small at a small mean. -/
namespace ThreeLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer FiveLog
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

open BranchingLists BranchingMoment
variable {R : Type} [Fintype R] [DecidableEq R] {q : ℕ} {τ : ℝ}
  {I Y : Finset V} {f : Finset V → ℝ}

def spectrum (F I : Finset V) (f : Finset V → ℝ) :=
  ∑ J ∈ I.powerset, |fourier F f J|

lemma spectrum_nn (F I : Finset V) (f : Finset V → ℝ) : 0 ≤ spectrum F I f :=
  sum_nonneg (fun _ _ => abs_nonneg _)

lemma below_spectrum (F I Y : Finset V) (f : Finset V → ℝ) :
    BranchingLists.cond F I Y f ≤ spectrum F I f := by
  rw [conditional_fourier]
  apply sum_le_sum
  intro J _
  refine (le_abs_self _).trans ?_
  rw [abs_mul,chi_abs,mul_one]

variable [Nonempty ↥F]

lemma spectrum_mean (S : Finset R) (f : Finset V → ℝ) :
    avg (fun w : Draw R F => spectrum F (block S w) f) ≤
      ∑ J ∈ F.powerset, |fourier F f J| * ((S.card:ℝ)/F.card)^J.card := by
  have he (x : Draw R F) : spectrum F (block S x) f =
      ∑ J ∈ F.powerset, |fourier F f J| * test (J ⊆ block S x) := by
    have hh : F.powerset.filter (· ⊆ block S x) = (block S x).powerset := by
      ext J
      simp only [mem_filter,mem_powerset,and_iff_right_iff_imp]
      exact fun h => h.trans (block_sub S x)
    unfold spectrum
    rw [← hh,sum_filter]
    simp [test]
  simp only [he]
  rw [avg_sum F.powerset (fun J x => |fourier F f J| * test (J ⊆ block S x))]
  refine sum_le_sum (fun J _ => ?_)
  rw [avg_scale,div_pow]
  refine mul_le_mul_of_nonneg_left ((label_bound F S J).trans ?_) (abs_nonneg _)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.descFactorial_le_pow S.card J.card

lemma small_spectrum (S : Finset R) (hq : 0 < q) (hs : 2*(S.card:ℝ)^2 ≤ F.card*base q)
    (hτ : (1/4:ℝ)^q ≤ τ) (hf : ∀ X, 0 ≤ f X) (hc : ∀ X, f X ≤ 1)
    (hm : mean F f ≤ τ) :
    avg (fun w : Draw R F => spectrum F (block S w) f) ≤ 9*τ := by
  have hp : (0:ℝ) < F.card := by
    exact_mod_cast (show 0 < F.card by rw [← Fintype.card_coe]; exact Fintype.card_pos)
  have hu : (1:ℝ) ≤ F.card := by exact_mod_cast (show 1 ≤ F.card by rw [← Fintype.card_coe]; exact Fintype.card_pos)
  have ht := base_pos hq
  have htau : 0 < τ := lt_of_lt_of_le (by positivity) hτ
  let y := ((S.card:ℝ)/F.card)
  let z := y^2/base q
  have hz : 0 ≤ z := div_nonneg (sq_nonneg _) ht.le
  have hz' : F.card*z ≤ 1/2 := by unfold z y; field_simp; linarith
  have hz1 : z ≤ 1 := by linarith [le_mul_of_one_le_left hz hu]
  have he (J : Finset V) :
      2*τ * (|fourier F f J| * y^J.card) ≤
        (base q)^J.card * |fourier F f J|^2 + τ^2 * z^J.card := by
    have h1 := pow_pos ht J.card
    have he' : z^J.card = (y^J.card)^2 / (base q)^J.card := by
      unfold z
      rw [div_pow,← pow_mul,mul_comm 2,pow_mul]
    apply le_of_mul_le_mul_right _ h1
    rw [he',add_mul,mul_assoc (τ^2),div_mul_cancel₀ _ h1.ne']
    nlinarith [sq_nonneg ((base q)^J.card * |fourier F f J| - τ*y^J.card)]
  refine (spectrum_mean S f).trans ?_
  apply le_of_mul_le_mul_left _ (show 0 < 2*τ by positivity)
  rw [mul_sum]
  have hE := energy_sum F hq (f := f) (g := f) (fun X => (abs_of_nonneg (hf X)).le) hc
  have hb := bill_all hz hz1 hz'
  refine (sum_le_sum (fun J _ => he J)).trans ?_
  rw [sum_add_distrib,← mul_sum]
  have hm' := pow_le_pow_left₀ (add_nonneg (mean_nn F hf) (by positivity))
    (add_le_add hm hτ) 2
  unfold bill at hb
  linarith [mul_le_mul_of_nonneg_left hb (sq_nonneg τ)]
end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound

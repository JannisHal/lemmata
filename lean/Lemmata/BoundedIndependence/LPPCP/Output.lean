module

public import Lemmata.BoundedIndependence.LPPCP.Reduction
public import Lemmata.BoundedIndependence.LPPCP.Source

/-! Modular proof of Corollary 9. The verifier input has no hardness premise or
conclusion. It consists of constant-size NAND circuits indexed by polynomially
many equiprobable tapes. `Proximity.Parity` supplies this input. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Filter Real
namespace LPPCP
variable {m : ℕ} {γ ρ : ℝ}

lemma sampleSize_le (hm : 0 < m) (hg : 0 < γ) :
    (sampleSize m γ:ℝ) ≤ (32/γ^4)*(m:ℝ)^2 + 1 := by
  have hm' : (0:ℝ) < m := by positivity
  have hl := log_nonneg (by exact_mod_cast hm : (1:ℝ) ≤ m)
  apply le_trans (Nat.ceil_lt_add_one (by positivity)).le
  apply add_le_add_left
  rw [div_mul_eq_mul_div]; apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hm') hm'.le]

lemma cost_polynomial (hm : 0 < m) (hg : 0 < γ) (B : System m (sampleSize m γ)) :
    (cost B:ℝ) + 1 ≤ (7+128/γ^4)*(m:ℝ)^3 := by
  have h : (cost B:ℝ) ≤ 2*m+4*((sampleSize m γ:ℝ)*m) := by exact_mod_cast cost_le B
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have he := mul_le_mul_of_nonneg_right (sampleSize_le hm hg) (by positivity : 0 ≤ (m:ℝ))
  have hp := pow_le_pow_right₀ hm' (by decide : 1 ≤ 3)
  rw [pow_one] at hp
  rw [div_eq_mul_inv] at he ⊢
  linarith only [h,he,hp,hm']

/-- One amplified instance. Only the unary comparisons of `failure` depend on `x`.
The exact check count is `checks_card M K R 1 d`; the variable count is `M+p+R*K`. -/
structure Amplified (n m L M K d t : ℕ) (ρ c s H : ℝ) where
  A : System n m
  regular : Regular3Xor A L
  b : Cube m
  near : Minimum A b (nearDistance (1/22) m)
  Q : Reduction (rhs A b) (eval A) (ρ*(nearDistance (1/22) m / (m:ℝ))) M K d t c s
  hard : ∀ {I V : Type} [Fintype I] [AddCommGroup V] [Module ℝ V],
    Formulation (output 1 d Q.C (eval Q.B ∘ rhs A b) c) I V → H ≤ Fintype.card I

/-- Corollary 9. The source, parity sampler, and rank overhead are proved internally.
The parameter `LinearPCPP` is discharged in `amplified_unconditional`. All gap
and size parameters precede n. -/
theorem amplified_family (pcpp : LinearPCPP) (hρ : 0 < ρ) (hr : ρ < 1) :
    let γ := (1-ρ)/8
    ∃ (L K d t : ℕ) (c h κ : ℝ), 1 ≤ L ∧ 0 < κ ∧
      0 < mix 1 d * c / (K+1:ℝ) ∧ mix 1 d * c / (K+1:ℝ) < mix 1 d * h / (K+1:ℝ) ∧
      mix 1 d * h / (K+1:ℝ) < 1 ∧ ∀ᶠ n : ℕ in atTop,
      Nonempty (Amplified (3*n) (n*L) L (sampleSize (n*L) γ) K d t ρ c h
        (exp (κ*((n*L:ℕ):ℝ)^(1/14:ℝ)))) := by
  intro γ
  have hg : 0 < γ := by unfold γ; linarith
  obtain ⟨K,d,t,c,h,h₁,h₂,h₃,reduce⟩ := linear_amplification pcpp hρ hr
  obtain ⟨L,_,κ,hL,_,hκ,hpair⟩ := one_fourteenth (η := 1/8) (δ := 1/4)
    (by norm_num) (by norm_num) (by norm_num) hρ hr
  refine ⟨L,K,d,t,c,h,κ/2,hL,by positivity,h₁,h₂,h₃,?_⟩
  have ht : Tendsto (fun n : ℕ => n*L) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right n hL) tendsto_id
  have habs := exponential_absorbs (by norm_num : (0:ℝ) < 1/14) hκ
    (by positivity : (0:ℝ) < 7+128/γ^4)
  filter_upwards [hpair,ht.eventually habs,ht.eventually (eventually_ge_atTop 1),
    ht.eventually (near_bounds (a := 1/22) (δ := 1/4) (by norm_num) (by norm_num) (by norm_num))]
    with n hn habs hm hk
  obtain ⟨A,_,b,_,hA,hb⟩ := hn
  let m := n*L
  let D := (nearDistance (1/22) m:ℝ)
  let δ := D/m
  have hm' : 0 < m := hm
  have he : δ*m = D := div_mul_cancel₀ _ (by positivity)
  have hδ' : δ ≤ 1 := (div_le_one (by positivity)).mpr hb.near.le
  have hsep (x y) : δ ≤ dist (rhs A b x) (eval A y) / m :=
    (le_div_iff₀ (by positivity : (0:ℝ) < m)).mpr (he.trans_le ((hb.near.translate x).1 y))
  obtain ⟨Q⟩ := reduce _ A hm' (show 1 ≤ δ*m by rw [he]; exact hk.1) hδ' hsep
  have hrank := normalized_rank hm' hb.vanishing
  rw [mul_div_assoc ρ] at hrank
  refine ⟨⟨A,hA,b,hb.near,Q,?_⟩⟩
  intro I V _ _ _ P
  have : Nonempty (Assignment (sampleSize m γ) Q.p K Q.R) := ⟨Q.E (zeroWord _)⟩
  have hlp := P.size (Q.rank hrank)
  linarith only [hlp, habs, cost_polynomial hm' hg Q.B]
end LPPCP

module

public import Lemmata.BoundedIndependence.LPPCP.Family

/-! The separate weighted-source interface in Section 5. All triples and their
signs are installed once. Only strictly positive, uniformly comparable weights
vary by row. This file makes no claim about the downstream metric reduction. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Filter Finset Real
namespace LPPCP.Weighted
variable {n m L : ℕ} {ζ η δ R : ℝ} {A : System n m} {b : Cube m}

abbrev Signed (m : ℕ) := Fin m × Bool

def weight (ζ : ℝ) (z : Cube m) (j : Signed m) :=
  (ζ/2 + if z j.1 = j.2 then 1-ζ else 0) / m

def violation (ζ : ℝ) (A : System n m) (b : Cube m) (x y : Cube n) :=
  ∑ j : Signed m, weight ζ (rhs A b x) j * val (j.2 ^^ eval A y j.1)

def shift (ζ u : ℝ) := (1-ζ)*u + ζ/2

lemma occurrence (hA : Regular3Xor A L) (i : Fin n) :
    (univ.filter fun j : Signed m => i ∈ A j.1).card = 2*L := by
  rw [← hA.occurrence i,card_filter,card_filter,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,two_mul,sum_add_distrib]

lemma normalized (hm : 0 < m) (z : Cube m) (ζ : ℝ) : ∑ j, weight ζ z j = 1 := by
  have he (i : Fin m) : weight ζ z (i,true) + weight ζ z (i,false) = 1/(m:ℝ) := by
    cases h : z i <;> simp [weight,h] <;> ring
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

lemma weight_bounds (hζ : 0 < ζ) (hζ' : ζ < 1) (z : Cube m) (j : Signed m) :
    ζ/2/m ≤ weight ζ z j ∧ weight ζ z j ≤ 1/(m:ℝ) := by
  unfold weight
  constructor <;> apply div_le_div_of_nonneg_right _ (by positivity) <;> split <;> linarith

lemma violation_eq (hm : 0 < m) (ζ : ℝ) (A : System n m) (b : Cube m) (x y : Cube n) :
    violation ζ A b x y = shift ζ (dist (rhs A b x) (eval A y) / m) := by
  have he (i : Fin m) :
      (∑ s : Bool, weight ζ (rhs A b x) (i,s) * val (s ^^ eval A y i)) =
        (1-ζ)*val (rhs A b x i ^^ eval A y i)/m + ζ/2/m := by
    cases h : rhs A b x i <;> cases eval A y i <;> simp [weight,h,val] <;> ring
  simp only [violation,Fintype.sum_prod_type,he,sum_add_distrib,← sum_div,← mul_sum,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,shift,dist]
  field_simp

lemma rank (hm : 0 < m) (hζ : ζ < 1) (hr : RankLB (cosetSlack A b η) R) :
    RankLB (fun x y => violation ζ A b x y - shift ζ η) R := by
  intro r h
  have he : cosetSlack A b η = fun x y => (1-ζ)⁻¹ * (violation ζ A b x y - shift ζ η) := by
    funext x y; rw [violation_eq hm,dist_coset,shift,shift,add_sub_add_right_eq_sub,
      ← mul_sub,inv_mul_cancel_left₀ (sub_pos.mpr hζ).ne',cosetSlack]
  apply hr r; rw [he]; exact h.scale (inv_nonneg.mpr (sub_nonneg.mpr hζ.le))

/-- The concrete normalized weighted source: total weight one, individual weights
between `1/(200m)` and `1/m`, degree `2L` and `0.401/8 > 0.0149`. -/
theorem weighted_source :
    (0.0149:ℝ) < 0.401/8 ∧ ∃ (L : ℕ) (c : ℝ), 1 ≤ L ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∃ (A : System (3*n) (n*L)) (b : Cube (n*L)),
        Regular3Xor A L ∧ (∀ i, (univ.filter fun j : Signed (n*L) => i ∈ A j.1).card = 2*L) ∧
        (∀ x, (∑ j, weight (1/100) (rhs A b x) j) = 1) ∧
        (∀ x j, (1:ℝ)/200/(n*L:ℕ) ≤ weight (1/100) (rhs A b x) j ∧
          weight (1/100) (rhs A b x) j ≤ 1/((n*L:ℕ):ℝ)) ∧
        (∀ x y, 0.401 ≤ violation (1/100) A b x y) ∧
        RankLB (fun x y => violation (1/100) A b x y - 0.0149) (exp (c*((n*L:ℕ):ℝ)^(1/7:ℝ))) := by
  obtain ⟨L,c,_,hL,hc,_,hh⟩ := one_fourteenth (η := 1/100) (δ := 2/5) (ρ := 1/2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨by norm_num,L,c,hL,hc,?_⟩
  filter_upwards [hh,eventually_ge_atTop (1:ℕ)] with n hn hn'
  obtain ⟨A,b,_,d,hA,hp⟩ := hn
  have hm : 0 < n*L := Nat.mul_pos hn' hL
  refine ⟨A,b,hA,occurrence hA,fun _ => normalized hm _ _,?_,?_,?_⟩
  · intro x j
    simpa only [show (1:ℝ)/100/2 = 1/200 by norm_num] using
      weight_bounds (by norm_num : (0:ℝ) < 1/100) (by norm_num) (rhs A b x) j
  · intro x y
    have hl : (2:ℝ)/5 ≤ dist (rhs A b x) (eval A y) / (n*L:ℕ) :=
      (le_div_iff₀ (by positivity)).mpr (hp.distant.trans ((hp.far.translate x).1 y))
    rw [violation_eq hm,shift]; linarith
  · rw [show (0.0149:ℝ) = shift (1/100) (1/100) by norm_num [shift]]
    exact rank hm (by norm_num) hp.normalized
end LPPCP.Weighted

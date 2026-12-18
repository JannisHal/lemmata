module

public import Lemmata.BoundedIndependence.LPPCP.SmallSet

/-! A generating-function version of Step 1 of Lemma 6. Perturb each noise radius
independently by a sign. The coefficient on S of the resulting bounded polynomial is
`(1-θ)^|S| D_S u(x)`. Small-set expansion replaces the biased score moment argument. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset Real
namespace LPPCP
variable {m : ℕ} {a θ : ℝ} {h : Cube m → ℝ}

def perturb (θ : ℝ) (t : Cube m) (i : Fin m) := θ * (1 + (1-θ)*bit (t i))

private lemma perturb_unit (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (t : Cube m) (i : Fin m) :
    0 ≤ perturb θ t i ∧ perturb θ t i ≤ 1 := by
  unfold perturb; cases t i <;> norm_num [bit] <;> constructor <;> nlinarith [sq_nonneg (1-θ)]

private lemma perturb_expansion (θ : ℝ) (h : Cube m → ℝ) (x t : Cube m) :
    walsh univ (fun S => (1-θ)^S.card * diff S (noise θ h) x) t =
      ∑ J, (∏ i ∈ J, perturb θ t i) * hat h J * chi J x := by
  simp only [walsh, powerset_univ, diff, series, all_levels, hat_noise, mul_sum, sum_mul]
  rw [sum_comm]; apply sum_congr rfl; intro J _
  have he : (∏ i ∈ J, perturb θ t i) = θ^J.card * ∑ S ∈ J.powerset, (1-θ)^S.card * chi S t := by
    simp [perturb, prod_mul_distrib, prod_one_add, chi]
  rw [he, mul_sum, sum_mul, sum_mul]
  rw [show J.powerset = univ.filter (fun S => S ⊆ J) by ext; simp, sum_filter]
  apply sum_congr rfl; intro S _; split <;> ring

lemma product_bounds (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hh : ∀ x, 0 ≤ h x ∧ h x ≤ 1) (x : Cube m) :
    0 ≤ ∑ J, (∏ i ∈ J, p i) * hat h J * chi J x ∧
      (∑ J, (∏ i ∈ J, p i) * hat h J * chi J x) ≤ 1 := by
  let K := fun y : Cube m => ∏ i, (1+p i*bit (x i)*bit (y i))
  have hk (y) : K y = ∑ S : Mask m, (∏ i ∈ S, p i) * chi S x * chi S y := by
    simp [K, prod_one_add, prod_mul_distrib, chi]
  have hp' (y) : 0 ≤ K y := by
    apply prod_nonneg; intro i _; cases x i <;> cases y i <;> norm_num [bit] <;>
      linarith [(hp i).1, (hp i).2]
  have hm : (U m).avg K = 1 := by
    change (U m).avg (fun y => K y) = _
    simp only [hk, Law.sum, Law.smul]
    rw [sum_eq_single_of_mem ∅ (mem_univ _)]
    · simp [show chi (∅ : Mask m) = fun _ => 1 from funext chi_empty]
    · intro S _ h; rw [U_chi _ h, mul_zero]
  have he : (∑ J, (∏ i ∈ J, p i) * hat h J * chi J x) = (U m).avg (fun y => K y * h y) := by
    simp only [hk, sum_mul, Law.sum, hat, coeff, id_eq]
    apply sum_congr rfl; intro S _
    rw [← Law.smul, ← Law.mul]; exact Law.congr _ fun _ => by ring
  rw [he]
  exact ⟨Law.pos _ fun y => mul_nonneg (hp' y) (hh y).1,
    (Law.mono _ fun y => mul_le_of_le_one_right (hp' y) (hh y).2).trans_eq hm⟩

/-- All block sizes at once, with a weight of order `(1-θ)^2/k` for `a = 1/(4k)`. -/
theorem block_energy (ha : 0 ≤ a) (ha' : a ≤ 1/2) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hh : ∀ x, 0 ≤ h x ∧ h x ≤ 1) (x : Cube m) :
    ∑ S : Mask m, ((a/16)*(1-θ)^2)^S.card * diff S (noise θ h) x ^ 2 ≤
      (noise θ h x ^ (1-a))^2 := by
  let c := fun S : Mask m => (1-θ)^S.card * diff S (noise θ h) x
  have hw (t : Cube m) : 0 ≤ walsh univ c t ∧ walsh univ c t ≤ 1 := by
    unfold c; rw [perturb_expansion]; exact product_bounds _ (perturb_unit hθ hθ' t) hh x
  have hb := (small_set ha ha' _ c hw).2
  simp only [energy, c, powerset_univ, card_empty, pow_zero, diff_empty, one_mul] at hb
  apply le_trans _ hb
  apply le_of_eq; apply sum_congr rfl; intro S _
  rw [mul_pow, mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]; ring
end LPPCP

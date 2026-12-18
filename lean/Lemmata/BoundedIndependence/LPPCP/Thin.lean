module

public import Lemmata.BoundedIndependence.LPPCP.Counting
public import Mathlib.Data.Nat.Choose.Bounds

/-! Union bound for three independently relabelled copies of the slot partition.
We use only binomial estimates and a finite geometric sum. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset Real
namespace LPPCP.Host
variable {n L j : ℕ}

def base (L : ℕ) := exp 1 * 2^L
def fraction (L : ℕ) := min (1/2) (1/(256*base L ^ 6))
lemma base_pos (L : ℕ) : 0 < base L := by unfold base; positivity
lemma fraction_pos (L : ℕ) : 0 < fraction L := by unfold fraction base; positivity
lemma fraction_le (L : ℕ) : fraction L ≤ 1/2 := min_le_left _ _

private lemma binomial_upper (n h : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    n.choose h * x^h ≤ exp (n*x) := by
  have h₀ : (n.choose h:ℝ)*x^h ≤ (1+x)^n := by
    have hs : layer n h ⊆ (univ : Mask n).powerset := by simp
    have he := sum_le_sum_of_subset_of_nonneg (f := fun S : Mask n => x^S.card) hs
      (fun S _ _ => by positivity)
    have hp := prod_one_add (f := fun _ : Fin n => x) univ
    simp only [prod_const, card_univ, Fintype.card_fin] at hp
    rw [← hp, sum_powersetCard h _ (fun j => x^j)] at he
    simpa [nsmul_eq_mul] using he
  rw [exp_nat_mul]; exact h₀.trans (pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp x]) _)

private lemma binomial_lower (hL : 1 ≤ L) (hj : 0 < j) (hj' : 2*j ≤ n) :
    (1/2:ℝ)^j ≤ ((n*L).choose j:ℝ)*((j:ℝ)/n)^j := by
  have hn : 0 < n := by omega
  have hnL : n ≤ n*L := Nat.le_mul_of_pos_right _ hL
  have hp : (0:ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
  have h₁ := Nat.pow_le_choose (α := ℝ) j (n*L)
  apply le_trans _ (mul_le_mul_of_nonneg_right h₁ (by positivity))
  rw [div_mul_eq_mul_div, le_div_iff₀ hp, ← mul_pow]
  apply le_trans (mul_le_mul_of_nonneg_left (show (j.factorial:ℝ) ≤ (j:ℝ)^j by
    exact_mod_cast j.factorial_le_pow) (by positivity))
  rw [← mul_pow]; apply pow_le_pow_left₀ (by positivity)
  have he : (n:ℝ) ≤ 2*((n*L+1-j:ℕ):ℝ) := by exact_mod_cast (show n ≤ 2*(n*L+1-j) by omega)
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (j:ℝ))]

private lemma ratio_algebra {A D x Q : ℝ} (hA : 0 ≤ A) (_hD : 0 ≤ D)
    (hx : 0 < x) (hx' : x ≤ 1) (hQ : 0 < Q) (hxQ : Q^6*x ≤ 1/256)
    (ha : A*x^(j/2) ≤ Q^j) (hd : (1/2:ℝ)^j ≤ D*x^j) :
    A^3 ≤ (1/4:ℝ)^j * D^2 := by
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  apply le_of_mul_le_mul_right _ (pow_pos hx (4*j))
  calc
    _ = A^6 * x^(4*j) := by rw [← pow_mul]
    _ ≤ A^6 * x^(j/2*6+j) := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx.le hx' (by omega)) (by positivity)
    _ = (A*x^(j/2))^6*x^j := by rw [pow_add, pow_mul, mul_pow, mul_assoc]
    _ ≤ (Q^j)^6*x^j := by gcongr
    _ = (Q^6*x)^j := by rw [← pow_mul, Nat.mul_comm j, pow_mul, mul_pow]
    _ ≤ (1/256:ℝ)^j := pow_le_pow_left₀ (by positivity) hxQ _
    _ = ((1/4:ℝ)^j * ((1/2:ℝ)^j)^2)^2 := by
      rw [← pow_mul, Nat.mul_comm j, pow_mul, ← mul_pow, ← pow_mul, Nat.mul_comm j, pow_mul]; norm_num
    _ ≤ ((1/4:ℝ)^j * (D*x^j)^2)^2 := by gcongr
    _ = _ := by ring

lemma thin_ratio (hL : 1 ≤ L) (hj : 0 < j) (hj' : (j:ℝ) ≤ fraction L * n) :
    thinCount n L j ^ 3 ≤ (1/4:ℝ)^j * ((n*L).choose j:ℝ)^2 := by
  have hn' : 2*j ≤ n := by
    have he := hj'.trans (mul_le_mul_of_nonneg_right (fraction_le L) (Nat.cast_nonneg _))
    have h : (2:ℝ)*j ≤ n := by linarith
    exact_mod_cast h
  have hn : 0 < n := by omega
  let x := (j:ℝ)/n
  have hx : 0 < x := by unfold x; positivity
  have hx' : x ≤ fraction L := (div_le_iff₀ (by positivity)).mpr hj'
  have hxQ : base L^6*x ≤ 1/256 := by
    have hb := base_pos L
    have h := (le_div_iff₀ (by positivity : 0 < 256*base L^6)).mp (hx'.trans (min_le_right _ _))
    linarith only [h]
  apply ratio_algebra (sum_nonneg fun _ _ => thin_nn _) (by positivity) hx
    (by linarith [fraction_le L]) (base_pos L) hxQ _ (binomial_lower hL hj hn')
  have he := binomial_upper n (j/2) hx.le
  rw [show (n:ℝ)*x = j by unfold x; field_simp, ← mul_one (j:ℝ), exp_nat_mul] at he
  apply le_trans (mul_le_mul_of_nonneg_right (thin_count (L := L) (by omega : j ≤ n)) (by positivity))
  rw [base, mul_pow, mul_right_comm]
  exact mul_le_mul_of_nonneg_right he (by positivity)

/-- The expected number of sets thin in all three partitions, in one layer. -/
def bad (n L : ℕ) (σ τ : Perm (n*L)) (S : Mask (n*L)) :=
  thin n L S * thin n L (S.map σ.toEmbedding) * thin n L (S.map τ.toEmbedding)

lemma bad_nn (σ τ : Perm (n*L)) (S : Mask (n*L)) : 0 ≤ bad n L σ τ S :=
  mul_nonneg (mul_nonneg (thin_nn _) (thin_nn _)) (thin_nn _)

lemma expected_bad (hL : 1 ≤ L) (hj : 0 < j) (hj' : (j:ℝ) ≤ fraction L * n) :
    let μ := Law.uniform (Perm (n*L))
    μ.avg (fun σ => μ.avg fun τ => ∑ S ∈ layer (n*L) j, bad n L σ τ S) ≤ (1/4:ℝ)^j := by
  intro μ
  let D := ((n*L).choose j:ℝ)
  let A := thinCount n L j
  have h : j ≤ n*L := by
    have hjn : (j:ℝ) ≤ n := hj'.trans (mul_le_of_le_one_left (by positivity) (by linarith [fraction_le L]))
    exact le_trans (by exact_mod_cast hjn : j ≤ n) (Nat.le_mul_of_pos_right _ hL)
  have hd : 0 < D := by unfold D; exact_mod_cast Nat.choose_pos h
  have he (S : Mask (n*L)) (hs : S ∈ layer (n*L) j) :
      μ.avg (fun σ => thin n L (S.map σ.toEmbedding)) = A/D := by
    rw [eq_div_iff hd.ne', mul_comm]; exact average_image S ((mem_layer _).mp hs) _
  simp only [Law.sum, bad, Law.smul, Law.mul]
  calc
    _ = ∑ S ∈ layer (n*L) j, thin n L S * (A/D) * (A/D) := by
      apply sum_congr rfl; intro S hs; rw [he S hs]
    _ = A^3 / D^2 := by rw [← sum_mul, ← sum_mul]; change A*(A/D)*(A/D) = _; ring
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr (thin_ratio hL hj hj')
end LPPCP.Host

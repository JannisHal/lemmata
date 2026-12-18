module

public import Lemmata.BoundedIndependence.LPPCP.Parity
public import Mathlib.Analysis.SpecialFunctions.Bernstein

/-! Why the rank lower bounds must concern exact factorizations: the same Hamming
slacks have polynomial multiplicative approximate rank at a fixed positive margin. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset Real
open scoped unitInterval
namespace LPPCP
variable {X Y : Type} {m k : ℕ} {u : X → Cube m} {v : Y → Cube m} {η δ ε : ℝ}

lemma RankLE.pow {F : X → Y → ℝ} {r : ℕ} (h : RankLE F r) (k : ℕ) :
    RankLE (fun x y => F x y ^ k) (r^k) := by
  induction k with
  | zero => simp only [pow_zero]; exact RankLE.const zero_le_one
  | succ k ih => simp only [pow_succ]; exact ih.mul h

private def binomial (k : ℕ) (x : I) : Law (Fin (k+1)) where
  w i := bernstein k i x
  nonneg _ := bernstein_nonneg
  mass := bernstein.probability k x

private lemma binomial_mean (hk : 0 < k) (x : I) :
    (binomial k x).avg (fun i => (bernstein.z i : ℝ)) = x := by
  have h := bernsteinPolynomial.sum_smul ℝ k
  apply_fun fun p => Polynomial.aeval (x : ℝ) p at h
  simp only [Law.avg, binomial, bernstein.z, mul_div_assoc', ← sum_div]
  rw [div_eq_iff (by positivity)]
  simpa [Finset.sum_range, bernstein_apply,bernsteinPolynomial,nsmul_eq_mul,mul_comm,mul_left_comm,mul_assoc] using h

private lemma binomial_error (hk : 0 < k) (x : I) (hη : η ≤ (x:ℝ)) :
    let μ := binomial k x
    let f := fun i : Fin (k+1) => max ((bernstein.z i:ℝ)-η) 0
    (x:ℝ)-η ≤ μ.avg f ∧ μ.avg f ≤ (x:ℝ)-η + 1/(2*√k) := by
  intro μ f
  let Z := fun i : Fin (k+1) => (bernstein.z i:ℝ)
  have he : μ.avg (fun i => Z i - η) = (x:ℝ) - η := by rw [Law.sub,Law.const,binomial_mean hk]
  have hv : μ.avg (fun i => |(x:ℝ)-Z i|^2) = (x:ℝ)*(1-x)/k := by
    simpa only [Law.avg,μ,binomial,Z,sq_abs,mul_comm] using bernstein.variance hk.ne' x
  have hvar : μ.avg (fun i => |(x:ℝ)-Z i|^2) ≤ (1/(2*√k))^2 := by
    rw [hv,div_pow,mul_pow,Real.sq_sqrt (by positivity)]
    field_simp; nlinarith [sq_nonneg ((x:ℝ) - 1/2)]
  have hcs := μ.cs_bound (fun i => |(x:ℝ)-Z i|) (fun _ => 1) (by positivity) zero_le_one hvar
    (by simp)
  simp only [mul_one] at hcs
  rw [← he]
  refine ⟨μ.mono (fun _ => le_max_left ..),le_trans ?_ (add_le_add le_rfl hcs)⟩
  rw [← Law.add]; apply μ.mono; intro i
  change max (Z i - η) 0 ≤ _
  exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (by linarith [le_abs_self ((x:ℝ)-Z i)])

private lemma mismatch_fraction (u : X → Cube m) (v : Y → Cube m) :
    RankLE (fun x y => dist (u x) (v y) / m) (2*m) := by
  have h := RankLE.sum univ (fun i x y => val (u x i ^^ v y i)) (fun _ => 2)
    (fun _ _ => mismatch _ _)
  simpa [dist,div_eq_inv_mul,Nat.mul_comm] using h.scale (by positivity : 0 ≤ (m:ℝ)⁻¹)

/-- The order-k Bernstein approximation is above the true slack and has additive
error at most `1/(2√k)`. Both mismatch and agreement probabilities have rank ≤ 2m. -/
theorem approximate_rank (hm : 0 < m) (hk : 0 < k) (hsep : ∀ x y, η ≤ dist (u x) (v y) / m) :
    ∃ N : X → Y → ℝ, RankLE N ((k+1)*(2*m)^k) ∧
      ∀ x y, slack u v η x y ≤ N x y ∧ N x y ≤ slack u v η x y + 1/(2*√k) := by
  let w := fun x y => dist (u x) (v y) / m
  have hw (x y) : w x y ∈ I := ⟨div_nonneg (sum_nonneg fun _ _ => val_nn _) (by positivity),
    (div_le_one (by positivity)).mpr (dist_le _ _)⟩
  let F := fun (i : Fin (k+1)) x y => bernstein k i ⟨w x y,hw x y⟩ * max ((bernstein.z i:ℝ)-η) 0
  refine ⟨fun x y => ∑ i, F i x y,?_,fun x y => binomial_error hk ⟨w x y,hw x y⟩ (hsep x y)⟩
  have hv : RankLE (fun x y => 1 - w x y) (2*m) := by
    convert mismatch_fraction u (fun y i => !(v y i)) using 1
    funext x y
    have hb (a b : Bool) : val (a ^^ !b) = 1 - val (a ^^ b) := by cases a <;> cases b <;> norm_num [val]
    simp only [w,dist,hb,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  have hi (i : Fin (k+1)) : RankLE (F i) ((2*m)^k) := by
    have h := (((mismatch_fraction u v).pow i.val).mul (hv.pow (k-i.val))).scale
      (show 0 ≤ (k.choose i:ℝ) * max ((bernstein.z i:ℝ)-η) 0 by positivity)
    rw [← pow_add,Nat.add_sub_of_le i.is_le] at h
    convert h using 1; funext x y; simp only [F,bernstein_apply,w]; ring
  simpa using RankLE.sum univ F (fun _ => (2*m)^k) (fun i _ => hi i)

/-- The polynomial degree is uniform over all dimensions and both index types. -/
theorem relative_approximation (hgap : η < δ) (hε : 0 < ε) :
    ∃ k : ℕ, ∀ {m : ℕ}, 0 < m → ∀ {X Y : Type} (u : X → Cube m) (v : Y → Cube m),
    (∀ x y, δ ≤ dist (u x) (v y) / m) → ∃ N : X → Y → ℝ, RankLE N ((k+1)*(2*m)^k) ∧
      ∀ x y, slack u v η x y ≤ N x y ∧ N x y ≤ (1+ε)*slack u v η x y := by
  let a := ε*(δ-η)
  have ha : 0 < a := mul_pos hε (sub_pos.mpr hgap)
  obtain ⟨k,hk⟩ := exists_nat_gt (a⁻¹^2)
  have hk' : 0 < k := by exact_mod_cast (sq_nonneg _).trans_lt hk
  have hs : a⁻¹ ≤ √k := (Real.le_sqrt (by positivity) (by positivity)).mpr hk.le
  have he : 1/(2*√k) ≤ a := by
    rw [div_le_iff₀ (by positivity)]
    have := (inv_le_iff_one_le_mul₀ ha).mp hs; linarith
  refine ⟨k,?_⟩
  intro m hm X Y u v h
  obtain ⟨N,hN,hn⟩ := approximate_rank hm hk' (fun x y => hgap.le.trans (h x y))
  refine ⟨N,hN,fun x y => ⟨(hn x y).1, (hn x y).2.trans ?_⟩⟩
  rw [add_mul,one_mul]; exact add_le_add le_rfl (he.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub (h x y) le_rfl) hε.le))
end LPPCP

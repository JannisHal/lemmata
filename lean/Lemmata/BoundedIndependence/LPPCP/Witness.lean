module

public import Lemmata.BoundedIndependence.LPPCP.Extension
public import Lemmata.BoundedIndependence.LPPCP.Rank

/-! The signed witness and the finite, parameter-explicit rank theorem. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset Real
namespace LPPCP
variable {X Y : Type} [Fintype X] [Fintype Y] {m D t : ℕ}
  {μ : Law X} {ν : Law Y} {u : X → Cube m} {v : Y → Cube m} {θ η L : ℝ}

def val (b : Bool) : ℝ := if b then 1 else 0
lemma val_nn (b : Bool) : 0 ≤ val b := by cases b <;> simp [val]
lemma val_le (b : Bool) : val b ≤ 1 := by cases b <;> simp [val]

def dist (x y : Cube m) : ℝ := ∑ i, val (x i ^^ y i)

def slack (u : X → Cube m) (v : Y → Cube m) (η : ℝ) (x : X) (y : Y) :=
  dist (u x) (v y) / m - η

lemma dist_le (x y : Cube m) : dist x y ≤ m := by
  simpa [dist] using sum_le_card_nsmul univ (fun i => val (x i ^^ y i)) 1 (fun _ _ => val_le _)

omit [Fintype X] [Fintype Y] in
lemma slack_le (hm : 0 < m) (hη : 0 ≤ η) (x : X) (y : Y) : slack u v η x y ≤ 1 := by
  have hm' : (0:ℝ) < m := by positivity
  exact sub_le_self _ hη |>.trans ((div_le_one hm').mpr (dist_le _ _))

omit [Fintype X] [Fintype Y] in
lemma slack_eq (hm : 0 < m) (x : X) (y : Y) : slack u v η x y =
    (1/2 - η) - (2*(m:ℝ))⁻¹ * ∑ i, chi {i} (u x) * chi {i} (v y) := by
  have hb (b c : Bool) : val (b ^^ c) = (1 - bit b * bit c)/2 := by
    cases b <;> cases c <;> norm_num [val, bit]
  simp only [slack, dist, hb, ← sum_div, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, chi_single]
  have : (m:ℝ) ≠ 0 := by positivity
  field_simp; ring

/-- W may be negative. No bound on its total variation is required. -/
def kernel (D : ℕ) (θ : ℝ) (x y : Cube m) :=
  ∑ S ∈ levels m (2*D), θ^(2*S.card) * chi S x * chi S y

def test (μ : Law X) (ν : Law Y) (u : X → Cube m) (v : Y → Cube m)
    (D : ℕ) (θ : ℝ) (M : X → Y → ℝ) :=
  μ.avg fun x => ν.avg fun y => kernel D θ (u x) (v y) * M x y

lemma test_prod (f : X → ℝ) (g : Y → ℝ) :
    test μ ν u v D θ (fun x y => f x * g y) =
      ∑ S ∈ levels m (2*D), θ^(2*S.card) * coeff μ u f S * coeff ν v g S := by
  simp only [test, kernel, sum_mul, Law.sum]
  apply sum_congr rfl
  intro S _
  unfold coeff
  rw [← μ.smul, ← μ.mul]
  apply μ.congr; intro x
  rw [← Law.smul]
  exact ν.congr fun y => by ring

lemma test_extend (f : X → ℝ) (g : Y → ℝ) :
    test μ ν u v D θ (fun x y => f x * g y) =
      (U m).avg (fun z => extend μ u D θ f z * extend ν v D θ g z) := by
  rw [test_prod]
  have he := avg_product_series (uniform_full m (2*(2*D))) le_rfl
    (fun S => θ^S.card * coeff μ u f S) (fun S => θ^S.card * coeff ν v g S)
  apply Eq.trans _ he.symm
  exact sum_congr rfl fun S _ => by rw [Nat.mul_comm, pow_mul]; ring

lemma test_chi (hu : UniformTo μ u t) (hv : UniformTo ν v t) (ht : 4*D ≤ t)
    (S : Mask m) (hS : S ∈ levels m (2*D)) :
    test μ ν u v D θ (fun x y => chi S (u x) * chi S (v y)) = θ^(2*S.card) := by
  have hs := mem_levels.mp hS
  rw [test_prod, sum_eq_single_of_mem S hS]
  · unfold coeff; rw [hu.orth S S (by omega), hv.orth S S (by omega)]; simp
  · intro T hT hn
    have hl := mem_levels.mp hT
    unfold coeff; rw [hu.orth S T (by omega), ite_eq_right (Ne.symm hn)]; ring

lemma test_slack (hu : UniformTo μ u t) (hv : UniformTo ν v t) (ht : 4*D ≤ t)
    (hD : 1 ≤ D) (hm : 0 < m) (hθ : θ^2 = 1 - η) :
    test μ ν u v D θ (slack u v η) = -η/2 := by
  have hc : test μ ν u v D θ (fun _ _ => 1) = 1 := by
    simpa using (test_chi (θ := θ) hu hv ht ∅ (by simp))
  have hi (i : Fin m) : test μ ν u v D θ (fun x y => chi {i} (u x) * chi {i} (v y)) = θ^2 := by
    simpa using (test_chi (θ := θ) hu hv ht {i} (by simp; omega))
  have e : test μ ν u v D θ (slack u v η) =
      (1/2-η) * test μ ν u v D θ (fun _ _ => 1) - (2*(m:ℝ))⁻¹ *
        ∑ i, test μ ν u v D θ (fun x y => chi {i} (u x) * chi {i} (v y)) := by
    simp only [test, slack_eq hm, mul_sub, mul_one, mul_left_comm (kernel _ _ _ _) ((2*(m:ℝ))⁻¹),
      mul_sum, Law.sum, Law.sub, Law.smul, Law.mul]
    ring
  rw [e, hc]; simp only [hi, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, hθ]
  have : (m:ℝ) ≠ 0 := by positivity
  field_simp; ring

lemma test_factor (hu : UniformTo μ u t) (hv : UniformTo ν v t) (ht : 4*D ≤ t)
    (hη : 0 < η) (hη' : η ≤ 1) (hθ : θ^2 = 1 - η) (hL : 0 ≤ L)
    (hs : SquareApprox m D θ (exp (-(2*L)))) (f : X → ℝ) (g : Y → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ y, 0 ≤ g y ∧ g y ≤ 1) :
    -4 ≤ exp (L * (η/4)) * test μ ν u v D θ (fun x y => f x * g y) := by
  have ha : 0 ≤ η/4 := by positivity
  have ha' : η/4 ≤ 1 := by linarith
  have hn : (1+4*(η/4))*θ^2 ≤ 1 := by rw [hθ]; nlinarith [sq_nonneg η]
  rw [test_extend]
  apply (controlled_extend hu ht (exp_pos _).le hs ha ha' hn hf).product
    (controlled_extend hv ht (exp_pos _).le hs ha ha' hn hg) ha (exp_pos _).le (exp_pos L).le
  · rw [← Real.rpow_two, ← Real.rpow_two, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_mul]
    apply le_of_eq; congr 1; ring
  · rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]; nlinarith

/-- Finite form of Theorem 1. In particular neither the distributions nor the words need
be injective. The separation promise is necessary only for existence of a factorization. -/
theorem separated (hu : UniformTo μ u t) (hv : UniformTo ν v t) (ht : 4*D ≤ t)
    (hD : 1 ≤ D) (hm : 0 < m) (hη : 0 < η) (hη' : η ≤ 1) (hθ : θ^2 = 1 - η)
    (hL : 0 ≤ L) (hs : SquareApprox m D θ (exp (-(2*L)))) :
    RankLB (slack u v η) (η / 8 * exp (L * (η/4))) := by
  intro r hr
  obtain ⟨I, i, hi, ⟨P⟩⟩ := hr
  have : Nonempty X := by
    by_contra! h
    have := μ.mass; simp at this
  let A := exp (L * (η/4))
  have hp (j : I) : -4 ≤ A * test μ ν u v D θ (fun x y => P.left j x * P.right j y) := by
    obtain ⟨f,g,hf,hg,he⟩ := P.normalize (slack_le hm hη.le) j
    rw [he]; exact test_factor hu hv ht hη hη' hθ hL hs f g hf hg
  have he : test μ ν u v D θ (slack u v η) =
      ∑ j, test μ ν u v D θ (fun x y => P.left j x * P.right j y) := by
    simp only [test, P.expand, mul_sum, Law.sum]
  have h := sum_le_sum (s := univ) (fun j _ => hp j)
  rw [← mul_sum, ← he, test_slack hu hv ht hD hm hθ, sum_const, card_univ, nsmul_eq_mul] at h
  have hr' : (Fintype.card I:ℝ) ≤ r := by exact_mod_cast hi
  unfold A at h; linarith

end LPPCP

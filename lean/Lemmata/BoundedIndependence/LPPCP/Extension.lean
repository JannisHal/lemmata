module

public import Lemmata.BoundedIndependence.LPPCP.Hypercontractivity

/-! Section 2: extension of a bounded factor. The transfer to a t-wise uniform law
is made *after* orthogonal projection, and uses the degree of the squared error. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset
namespace LPPCP
variable {m t D : ℕ} {X : Type} [Fintype X] {μ : Law X} {w : X → Cube m}
  {θ a ε : ℝ} {f : X → ℝ}

def extend (μ : Law X) (w : X → Cube m) (D : ℕ) (θ : ℝ) (f : X → ℝ) :=
  series (2*D) fun S => θ^S.card * coeff μ w f S

def negative (x : ℝ) := max (-x) 0

lemma unit_second (μ : Law X) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    μ.avg (fun x => f x ^ 2) ≤ 1 :=
  μ.bound fun x => by nlinarith [(hf x).1, (hf x).2]

lemma extend_pair (μ : Law X) (w : X → Cube m) (D : ℕ) (θ : ℝ) (f : X → ℝ) (h : Cube m → ℝ) :
    (U m).avg (fun z => extend μ w D θ f z * h z) =
      μ.avg (fun x => f x * series (2*D) (hat (noise θ h)) (w x)) := by
  simp only [extend, mul_comm (series _ _ _) (h _)]
  rw [avg_series (U m) (fun x => x) h, avg_series]
  apply sum_congr rfl
  intro S _
  rw [hat_noise, hat, mul_right_comm]; rfl

lemma extend_negative (hμ : UniformTo μ w t) (ht : 4*D ≤ t) (hε : 0 ≤ ε)
    (hs : SquareApprox m D θ ε) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    (U m).avg (fun z => negative (extend μ w D θ f z)) ≤ ε := by
  let F := extend μ w D θ f
  let h := fun z => if F z < 0 then (1:ℝ) else 0
  let R := series (2*D) (hat (noise θ h))
  obtain ⟨Q,hQ,herr⟩ := hs h (fun z => by unfold h; split <;> simp)
  have he : μ.avg (fun x => (R (w x) - Q (w x)^2)^2) ≤ ε^2 := by
    rw [((series_low _ _).sub hQ.sq).sq.match_avg hμ (by omega)]
    exact (proj_error hQ.sq (noise θ h)).trans herr
  have hc := μ.cs_bound f (fun x => Q (w x)^2 - R (w x)) (by norm_num : (0:ℝ) ≤ 1) hε
    (by simpa using unit_second μ hf) (by
      apply le_trans _ he
      exact μ.mono fun x => by apply le_of_eq; ring)
  have hpt (z : Cube m) : negative (F z) = -1 * (F z * h z) := by
    unfold negative h; split <;> [rw [max_eq_left (by linarith)]; rw [max_eq_right (by linarith)]] <;> ring
  change (U m).avg (fun z => negative (F z)) ≤ ε
  simp_rw [hpt, Law.smul, F, extend_pair]
  calc
    _ = μ.avg (fun x => f x * (-R (w x))) := by
      rw [← Law.smul]; exact μ.congr fun x => by dsimp [R]; ring
    _ ≤ μ.avg (fun x => f x * (Q (w x)^2 - R (w x))) :=
      μ.mono fun x => mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (Q (w x))]) (hf x).1
    _ ≤ ε := by simpa using hc

/-- The three bounds needed to test a product. -/
structure Controlled (F : Cube m → ℝ) (a ε : ℝ) : Prop where
  second : (U m).avg (fun z => F z ^ 2) ≤ 1
  higher : (U m).avg (fun z => (F z ^ 2) ^ (a+1)) ≤ 1
  neg : (U m).avg (fun z => negative (F z)) ≤ ε

lemma controlled_extend (hμ : UniformTo μ w t) (ht : 4*D ≤ t) (hε : 0 ≤ ε)
    (hs : SquareApprox m D θ ε) (ha : 0 ≤ a) (ha' : a ≤ 1) (hθ : (1+4*a)*θ^2 ≤ 1)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : Controlled (extend μ w D θ f) a ε := by
  have hb := (bessel (k := 2*D) hμ (by omega) f).trans (unit_second μ hf)
  refine ⟨?_, hypercontract ha ha' hθ _ hb, extend_negative hμ ht hε hs hf⟩
  simpa [extend] using hypercontract (a := 0) (θ := θ) le_rfl (by norm_num)
    (by nlinarith [mul_nonneg ha (sq_nonneg θ)]) (coeff μ w f) hb

/-! Instead of sharp interpolation we split at `T` and use `2uv ≤ u² + v²` in the tail.
For `ε = exp(-2L)` take `T = exp L`, `A = exp (L*a)`. This loses only absolute constants. -/

private def charge (A T a x y : ℝ) : ℝ :=
  A*T*negative x + (x^2 + (y^2)^(a+1))/2

private lemma charge_pos {A T : ℝ} (hA : 0 ≤ A) (hT : 0 ≤ T) (a x y : ℝ) :
    0 ≤ charge A T a x y := by unfold charge negative; positivity

private lemma charge_bound {A T x y : ℝ} (hA : 0 ≤ A) (hT : 0 ≤ T) (ha : 0 ≤ a)
    (hAT : A^2 ≤ (T^2)^a) (hx : x ≤ 0) (hy : 0 ≤ y) :
    0 ≤ A*(x*y) + charge A T a x y := by
  unfold charge negative
  rw [max_eq_left (by linarith)]
  rcases le_total y T with h|h
  · have h₁ := mul_le_mul_of_nonneg_left h (mul_nonneg hA (neg_nonneg.mpr hx))
    nlinarith only [h₁, sq_nonneg x, Real.rpow_nonneg (sq_nonneg y) (a+1)]
  · have h₁ := hAT.trans (Real.rpow_le_rpow (sq_nonneg _) (show T^2 ≤ y^2 by nlinarith) ha)
    rw [Real.rpow_add_one' (sq_nonneg _) (by linarith)]
    nlinarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg y), sq_nonneg (x + A*y),
      mul_nonneg (mul_nonneg hA hT) (neg_nonneg.mpr hx)]

private lemma charge_avg {F G : Cube m → ℝ} {A T : ℝ} (hA : 0 ≤ A) (hT : 0 ≤ T)
    (he : A*T*ε ≤ 1) (hF : Controlled F a ε) (hG : Controlled G a ε) :
    (U m).avg (fun z => charge A T a (F z) (G z)) ≤ 2 := by
  unfold charge
  simp_rw [div_eq_mul_inv, Law.add, Law.smul, Law.mul, Law.add]
  linarith only [hF.second, hG.higher, (mul_le_mul_of_nonneg_left hF.neg (mul_nonneg hA hT)).trans he]

theorem Controlled.product {F G : Cube m → ℝ} {A T : ℝ} (hF : Controlled F a ε)
    (hG : Controlled G a ε) (ha : 0 ≤ a) (hA : 0 ≤ A) (hT : 0 ≤ T)
    (hAT : A^2 ≤ (T^2)^a) (he : A*T*ε ≤ 1) :
    -4 ≤ A * (U m).avg (fun z => F z * G z) := by
  have hp (x y : ℝ) : 0 ≤ A*(x*y) + charge A T a x y + charge A T a y x := by
    have hc := charge_pos hA hT a x y
    have hd := charge_pos hA hT a y x
    rcases le_total x 0 with hx|hx <;> rcases le_total y 0 with hy|hy
    · exact add_nonneg (add_nonneg (mul_nonneg hA (mul_nonneg_of_nonpos_of_nonpos hx hy)) hc) hd
    · exact add_nonneg (charge_bound hA hT ha hAT hx hy) hd
    · rw [mul_comm x y, add_right_comm]; exact add_nonneg (charge_bound hA hT ha hAT hy hx) hc
    · exact add_nonneg (add_nonneg (mul_nonneg hA (mul_nonneg hx hy)) hc) hd
  have h := (U m).pos fun z => hp (F z) (G z)
  rw [Law.add, Law.add, Law.smul] at h
  linarith only [h, charge_avg hA hT he hF hG, charge_avg hA hT he hG hF]

end LPPCP

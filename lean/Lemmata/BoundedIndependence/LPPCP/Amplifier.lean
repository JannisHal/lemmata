module

public import Lemmata.BoundedIndependence.LPPCP.Parity
public import Lemmata.BoundedIndependence.LPPCP.Circuit

/-! Deterministic part of Corollary 9. This file works with any given verifier and
sampler. `Sampler.lean` supplies the sampler and `Reduction.lean` packages the
result as a uniform reduction with an explicit proximity-verifier hypothesis. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset
namespace LPPCP
variable {X Y : Type} {m M K p R a d : ℕ} {u : X → Cube m} {v : Y → Cube m}
  {C : Tests M p K R} {B : System m M} {s h ξ α δ η L : ℝ}

/-- A verifier for membership in `range V`. Its proof only depends on the codeword.
The far-input condition uses strict inequality, as in the draft. -/
structure Proximity (C : Tests M p K R) (V : Y → Cube M) (radius ξ : ℝ) : Prop where
  complete : ∀ y, ∃ π, rejection C (V y) π = 0
  sound : ∀ z π, (∀ y, radius < dist z (V y) / M) → ξ ≤ rejection C z π

/-- The final slack. All dependence on the row enters only through the unary tests. -/
def output (a d : ℕ) (C : Tests M p K R) (U : X → Cube M) (c : ℝ)
    (x : X) (w : Assignment M p K R) := violation a d C (U x) w - mix a d * c / (K+1:ℝ)

lemma proximity_sound {U : X → Cube M} {V : Y → Cube M} (ha : 0 < a) (hM : 0 < M)
    (hR : 0 < R) (hC : Proximity C V (s-h) ξ) (hω : mix a d * h ≤ (1-mix a d)*ξ)
    (hsep : ∀ x y, s ≤ dist (U x) (V y) / M) (x : X) (w : Assignment M p K R) :
    mix a d * h / (K+1:ℝ) ≤ violation a d C (U x) w := by
  have hw : 0 ≤ mix a d := by unfold mix; positivity
  have hw' : mix a d ≤ 1 := (div_le_one (by positivity : (0:ℝ) < a+d)).mpr (by simp)
  apply le_trans _ (violation_sound ha hM hR C (U x) w)
  apply div_le_div_of_nonneg_right _ (by positivity)
  rcases le_or_gt h (dist (U x) w.z / M) with hnear|hfar
  · have hr : 0 ≤ rejection C w.z w.proof :=
      div_nonneg (sum_nonneg fun _ _ => val_nn _) (by positivity)
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left hnear hw) (mul_nonneg (by linarith) hr)
  · have hq : ξ ≤ rejection C w.z w.proof := by
      apply hC.sound; intro y
      have ht := div_le_div_of_nonneg_right (dist_triangle (U x) w.z (V y))
        (by positivity : (0:ℝ) ≤ M)
      rw [add_div] at ht; linarith [hsep x y]
    have he : 0 ≤ dist (U x) w.z / M :=
      div_nonneg (sum_nonneg fun _ _ => val_nn _) (by positivity)
    exact hω.trans (le_add_of_nonneg_of_le (mul_nonneg hw he)
      (mul_le_mul_of_nonneg_left hq (by linarith)))

lemma proximity_transfer {V : Y → Cube M} {U : X → Cube M} {c : ℝ}
    (ha : 0 < a) (hM : 0 < M) (hR : 0 < R) (hC : Proximity C V (s-h) ξ)
    (hr : RankLB (slack U V c) L) : RankLB (output a d C U c) L := by
  choose π hπ using hC.complete
  let E := fun y => honest C (V y) (π y)
  have he : slack U V c = fun x y => ((K+1:ℝ) / mix a d) * output a d C U c x (E y) := by
    funext x y
    have hw : 0 < mix a d := by unfold mix; positivity
    unfold E output slack
    rw [violation_honest ha hM hR, hπ, mul_zero, add_zero, ← sub_div, ← mul_sub]
    field_simp
  intro r ht
  apply hr r
  rw [he]
  exact (ht.restrict id E).scale (by unfold mix; positivity)

/-- Finite amplifier: a single, row-independent projection and proof system give
soundness and a lower bound with exactly the parity loss subtracted. -/
theorem amplify (ha : 0 < a) (hM : 0 < M) (hR : 0 < R) (hα : 0 < α)
    (hB : Sampler B δ α s) (hC : Proximity C (eval B ∘ v) (s-h) ξ)
    (hω : mix a d * h ≤ (1-mix a d)*ξ)
    (hsep : ∀ x y, δ ≤ dist (u x) (v y) / m) (hr : RankLB (slack u v η) L) :
    (∀ x w, mix a d * h / (K+1:ℝ) ≤ violation a d C (eval B (u x)) w) ∧
    RankLB (output a d C (eval B ∘ u) (α*η)) (L - cost B) := by
  exact ⟨proximity_sound (U := eval B ∘ u) ha hM hR hC hω (hB.sound hsep),
    proximity_transfer ha hM hR hC (parity_transfer hα hB.sparse hr)⟩

lemma amplified_thresholds {c : ℝ} (ha : 0 < a) (hc : 0 < c) (hch : c < h) (hh : h < 1) :
    0 < mix a d * c / (K+1:ℝ) ∧ mix a d * c / (K+1:ℝ) < mix a d * h / (K+1:ℝ) ∧
      mix a d * h / (K+1:ℝ) < 1 := by
  have hw : 0 < mix a d := by unfold mix; positivity
  have hw' : mix a d ≤ 1 := (div_le_one (by positivity : (0:ℝ) < a+d)).mpr (by simp)
  refine ⟨by positivity, div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hch hw) (by positivity),
    (div_lt_one (by positivity)).mpr ?_⟩
  nlinarith [show 0 ≤ (K:ℝ) by positivity]

/-- Combined LP conclusion on the coset, from the finite analytic estimate and
explicit combinatorial inputs. `I` is the index type of all inequalities in the LP. -/
theorem coset_amplified_lp {n t D : ℕ} {A : System n m} {b : Cube m} {θ : ℝ}
    (hA : DualDistance A t) (ht : 4*D ≤ t) (hD : 1 ≤ D) (hm : 0 < m)
    (hη : 0 < η) (hη' : η ≤ 1) (hθ : θ^2 = 1-η) (hL : 0 ≤ L)
    (hs : SquareApprox m D θ (Real.exp (-(2*L)))) (hd : Minimum A b (δ*m))
    (ha : 0 < a) (hM : 0 < M) (hR : 0 < R) (hα : 0 < α)
    (hB : Sampler B δ α s) (hC : Proximity C (eval B ∘ eval A) (s-h) ξ)
    (hω : mix a d * h ≤ (1-mix a d)*ξ)
    {I V : Type} [Fintype I] [AddCommGroup V] [Module ℝ V]
    (P : Formulation (output a d C (eval B ∘ rhs A b) (α*η)) I V) :
    (∀ x w, mix a d * h / (K+1:ℝ) ≤ violation a d C (eval B (rhs A b x)) w) ∧
      η / 8 * Real.exp (L * (η/4)) ≤ (Fintype.card I : ℝ) + 1 + cost B := by
  have hsep (x y : Cube n) : δ ≤ dist (rhs A b x) (eval A y) / m :=
    (le_div_iff₀ (by positivity : (0:ℝ) < m)).mpr ((hd.translate x).1 y)
  obtain ⟨hsound,hr⟩ := amplify ha hM hR hα hB hC hω hsep
    (separated (hA.translate b) hA.uniform ht hD hm hη hη' hθ hL hs)
  have : Nonempty (Assignment M p K R) := ⟨honest C (zeroWord M) (zeroWord p)⟩
  refine ⟨hsound, ?_⟩
  have := P.size hr
  linarith
end LPPCP

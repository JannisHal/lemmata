module

public import Lemmata.BoundedIndependence.FixedHost.Local.Margin
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Local
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Any finite sum of local terms. Terms can have arbitrary signs and weights.
Only the sum of their oscillations matters.
-/
variable {I : Type} [DecidableEq I] [Fintype I] {f : Field I} {k d : ℕ} {u w : ℝ}

structure Budget (k : ℕ) (w : ℝ) (f : Field I) : Prop where
  degree : Degree k f
  drift : ∀ u : ℝ, 0 ≤ u → ∀ x, noise (rho u ^ 2) f x ≤ f x + w * (k * u)

namespace Budget

lemma one {U : Finset I} (h : Reads U f) (hk : U.card ≤ k) (hw : 0 ≤ w)
    (hosc : ∀ x z, f z ≤ f x + w) : Budget k w f := by
  refine ⟨h.degree hk,?_⟩
  intro u hu x
  exact (h.noise_le hu hw hosc x).trans (by gcongr)

lemma add {J : Type} (T : Finset J) (F : J → Field I) (W : J → ℝ)
    (h : ∀ j ∈ T, Budget k (W j) (F j)) :
    Budget k (∑ j ∈ T, W j) (fun x => ∑ j ∈ T, F j x) := by
  refine ⟨degree_sum T F (fun j hj => (h j hj).degree),?_⟩
  intro u hu x
  rw [noise_sum _ T F,sum_mul,← sum_add_distrib]
  exact sum_le_sum fun j hj => (h j hj).drift u hu x

lemma mono (h : Budget k w f) {v : ℝ} (hv : w ≤ v) (hd : k ≤ d) (hw : 0 ≤ w) :
    Budget d v f := by
  refine ⟨fun S hS => h.degree S (hd.trans_lt hS),?_⟩
  intro u hu x
  have hv' := hw.trans hv
  exact (h.drift u hu x).trans (by gcongr)

lemma unit (h : Budget k w f) {a b : ℝ} (ha : 0 ≤ a) :
    Budget k (a*w) (fun x => a * f x - b) := by
  refine ⟨(h.degree.smul a).sub (degree_const b),?_⟩
  intro u hu x
  simp only [noise_sub,noise_mul,noise_const]
  linarith [mul_le_mul_of_nonneg_left (h.drift u hu x) ha]

end Budget

variable {X Y : Type} [Fintype Y] [Nonempty Y] {φ : X → Cube I} {ψ : Y → Cube I}
  {δ c : ℝ}

/-- The completeness assumption is needed only on average.
    No constraint is imposed on the extension at unrelated inputs. -/
theorem witness_of_budget (F : Y → Field I) (hb : ∀ y, Budget k w (F y))
    (hk : k ≤ d) (hu : 0 ≤ u)
    (hM : ∀ x y, F y (φ x) ≤ 1) (hc : (𝔼 y, F y (ψ y)) ≤ c)
    (hgap : c + w * (k*u) ≤ -δ) :
    Witness φ ψ (fun x y => F y (φ x)) d u δ := by
  refine ⟨hM,F,fun y S hS => (hb y).degree S (hk.trans_lt hS),fun _ _ => rfl,?_⟩
  refine (expect_le_expect (s := univ) (fun y _ => (hb y).drift u hu (ψ y))).trans ?_
  rw [expect_add_distrib,Fintype.expect_const]
  exact (add_le_add_left hc _).trans hgap

end FixedHost.Rank.Local

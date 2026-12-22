module

public import Lemmata.TspBounds.Common.Formulation
public import Lemmata.BoundedIndependence.FixedHost.Local.Exponential

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! Transfer for genuine cyclic orders and full metric costs. A budget
is required for the selected columns only. Both formulations use the same
inputs, tours, thresholds, and independence parameter. -/
noncomputable section
namespace TspCount
open Finset FixedHost FixedHost.Rank FixedHost.Rank.Local
open Real (exp)
variable {I W X Y : Type} [DecidableEq I] [Fintype I] [Fintype W]

structure Separation (D : Cube I → W → W → ℝ) (T : Y → Tour W)
    (φ : X → Cube I) (ψ : Y → Cube I) (k : ℕ) (A α β γ : ℝ) : Prop where
  positive : 0 < A
  threshold : 0 ≤ β
  local_cost : ∀ y, Budget k A (fun x => (T y).cost (D x))
  bounded : ∀ y x, (T y).cost (D x) ≤ A
  expensive : ∀ x (C : Tour W), α * (A*β) ≤ C.cost (D (φ x))
  cheap : ∀ y, (T y).cost (D (ψ y)) ≤ A*γ

namespace Separation
variable {D : Cube I → W → W → ℝ} {T : Y → Tour W} {φ : X → Cube I} {ψ : Y → Cube I}
  {k d : ℕ} {A α β γ u δ r : ℝ}

def slack (D : Cube I → W → W → ℝ) (T : Y → Tour W) (A β : ℝ) (y : Y) (t : Cube I) :=
  A⁻¹ * (T y).cost (D t) - β

lemma witness [Fintype Y] [Nonempty Y] (h : Separation D T φ ψ k A α β γ)
    (hu : 0 ≤ u) (hk : k ≤ d) (hg : γ + k*u + δ ≤ β) :
    Witness φ ψ (fun x y => slack D T A β y (φ x)) d u δ := by
  apply witness_of_budget (slack D T A β) (w := 1) _ hk hu (c := γ-β)
  · intro x y
    have hu := (inv_mul_le_iff₀ h.positive).mpr ((h.bounded y (φ x)).trans_eq (mul_one A).symm)
    exact le_trans (sub_le_self _ h.threshold) hu
  · apply expect_le univ_nonempty
    exact fun y _ => sub_le_sub ((inv_mul_le_iff₀ h.positive).mpr (h.cheap y)) le_rfl
  · linarith
  · intro y
    have hh := (h.local_cost y).unit (a := A⁻¹) (b := β) (by exact inv_nonneg.mpr h.positive.le)
    rw [inv_mul_cancel₀ h.positive.ne'] at hh
    exact hh

variable {E : Type} [AddCommGroup E] [Module ℝ E] {ok : E → Prop} {a : ℝ}

def normalize (A β : ℝ) (z : Form E) : Form E where
  lin := A⁻¹ • z.lin
  offset := A⁻¹ * z.offset - β

lemma eval (z : Form E) (p : E) :
    (normalize A β z).atPt p = A⁻¹ * z.atPt p - β := by
  simp [normalize,Form.atPt,mul_add,add_sub_assoc]

lemma valid (h : Separation D T φ ψ k A α β γ) (M : Represents D T a ok) (ha : 1 ≤ a)
    (hα : a ≤ α) (x : X) (p : E) (hp : ok p) :
    0 ≤ (normalize A β (M.objective (φ x))).atPt p := by
  obtain ⟨C,hC⟩ := M.guarantee (φ x) p hp
  rw [eval,sub_nonneg,le_inv_mul_iff₀ h.positive]
  exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right hα
    (mul_nonneg h.positive.le h.threshold)).trans ((h.expensive x C).trans hC)) (by linarith : 0 < a)

theorem lower [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (h : Separation D T φ ψ k A α β γ) (hφ : UniformTo φ (2*d)) (hψ : UniformTo ψ (2*d))
    (hu : 0 < u) (hk : k ≤ d) (hg : γ + k*u + δ ≤ β)
    (hr : ∀ m : ℕ, δ*exp (speed u*d) ≤ 54*(m+1:ℝ)^2 → r ≤ m)
    (ha : 1 ≤ a) (hα : a ≤ α) : Lower D T a r := by
  have hw := h.witness hu.le hk hg
  intro E R _ _ _
  constructor
  · intro H M
    have ht := hw.lp hφ hψ le_rfl hu (E := E) {
      H := H
      point := M.point
      objective := fun x => normalize A β (M.objective (φ x))
      feasible := M.feasible
      exact_on := fun x y => by rw [eval,M.exact_on]; rfl
      valid := h.valid M ha hα
    }
    exact hr _ (ht.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card R)]))
  · intro Q M
    apply hr
    exact hw.sdp hφ hψ le_rfl hu (E := E) {
      pencil := Q
      point := M.point
      objective := fun x => normalize A β (M.objective (φ x))
      feasible := M.feasible
      exact_on := fun x y => by rw [eval,M.exact_on]; rfl
      valid := h.valid M ha hα
    }

end Separation
end TspCount

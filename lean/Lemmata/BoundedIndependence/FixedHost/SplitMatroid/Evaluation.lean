module

public import Lemmata.BoundedIndependence.FixedHost.SplitMatroid.Accessible
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.SplitMatroid
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Obtain both formulation lower bounds under the finite hypotheses.
The independence test and the lower bounds use the very same matroid.
-/
open Local
variable {E F P R : Type} [DecidableEq E] [Fintype E] [_root_.Field F]
    [AddCommGroup P] [Module ℝ P] {m h a r d : ℕ} {u δ α β : ℝ}

namespace Nested
variable (A : Nested F m r a (2*d)) (e : Grid m h ↪ E) (σ : Cube (Fin h) ≃ F)

def slack (β : ℝ) (x y : A.code) :=
  gap β (translated σ A.code A.shift y) (translated σ A.code 0 x)

theorem test_matrix [Fintype A.code] (hb : 0 < β) (hu : 0 < u) (hd : h ≤ d)
    (hg : 0 + h*u + δ ≤ β) :
    Witness (translated σ A.code 0) (translated σ A.code A.shift) (A.slack σ β) d u δ := by
  have hm : 0 < m := by have := A.short; omega
  refine witness_of_budget (fun y => gap β (translated σ A.code A.shift y))
    (fun y => gap_budget hm _ _) hd hu.le (c := -β) ?_ ?_ ?_
  · intro x y
    unfold gap
    linarith [show 0 ≤ (m:ℝ)⁻¹ *
      (same (translated σ A.code 0 x) (translated σ A.code A.shift y)).card by positivity]
  · apply expect_le univ_nonempty
    intro y _
    have he (z : Cube (Bits m h)) : same z z = univ := by ext; simp [same]
    rw [gap,he,card_univ,Fintype.card_fin,inv_mul_cancel₀ (by positivity)]
    linarith
  · linarith

variable {ok : P → Prop} (M : Model (A.matroid e σ) ok α)

lemma column (β : ℝ) (x y : A.code) :
    (normalize m β (M.price (transversal e σ x.val))).atPt
      (M.point (transversal e σ (y.val+A.shift))) = A.slack σ β x y := by
  rw [eval,M.exact_on _ _ (A.base e σ y),asRow,asRow,row_inter]
  simp only [slack,gap,translated,add_zero]

lemma valid (hα : 0 ≤ α) (hc : α*r ≤ (1-β)*m) (x : A.code) (p : P) (hp : ok p) :
    0 ≤ (normalize m β (M.price (transversal e σ x.val))).atPt p := by
  obtain ⟨B,hB,hv⟩ := M.guarantee (transversal e σ x.val) p hp
  have hb : (A.rules e σ).Base B := ((A.rules e σ).isBase _ _).mp hB
  have hh : (B ∩ transversal e σ x.val).card ≤ r := hb.2 x
  have hm : 0 < m := by have := A.short; omega
  rw [inter_comm] at hh
  rw [eval,sub_nonneg,inv_mul_le_iff₀ (by positivity),mul_comm (m:ℝ)]
  exact hv.trans ((mul_le_mul_of_nonneg_left (by exact_mod_cast hh) hα).trans hc)

variable (hα : 0 ≤ α) (hc : α*r ≤ (1-β)*m)
include hα hc

def linear (L : BaseLP (A.matroid e σ) P R α) :
    AffineLP (A.slack σ β) P R where
  H := L.H
  point y := L.data.point (transversal e σ (y.val+A.shift))
  objective x := normalize m β (L.data.price (transversal e σ x.val))
  feasible _ := L.data.feasible _ (A.base e σ _)
  exact_on := A.column e σ L.data β
  valid := A.valid e σ L.data hα hc

def psd (L : BaseSDP (A.matroid e σ) P R α) :
    PSD.AffineSDP (A.slack σ β) P R where
  pencil := L.pencil
  point y := L.data.point (transversal e σ (y.val+A.shift))
  objective x := normalize m β (L.data.price (transversal e σ x.val))
  feasible _ := L.data.feasible _ (A.base e σ _)
  exact_on := A.column e σ L.data β
  valid := A.valid e σ L.data hα hc

theorem finite [Fintype A.code] [Fintype R] (hb : 0 < β) (hu : 0 < u) (hd : h ≤ d)
    (hg : 0 + h*u + δ ≤ β) :
    (BaseLP (A.matroid e σ) P R α →
      δ*exp (speed u*d) ≤ 54*(Fintype.card R + 1:ℝ)^2) ∧
    (BaseSDP (A.matroid e σ) P R α →
      δ*exp (speed u*d) ≤ 54*(Fintype.card R + 1:ℝ)^2) := by
  have hw := A.test_matrix σ hb hu hd hg
  have hφ := A.project.uniform σ 0
  have hψ := A.project.uniform σ A.shift
  constructor
  · intro L
    exact (hw.lp hφ hψ le_rfl hu (A.linear e σ hα hc L)).trans
      (by nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card R)])
  · intro L
    exact hw.sdp hφ hψ le_rfl hu (A.psd e σ hα hc L)

end Nested

end FixedHost.Rank.SplitMatroid

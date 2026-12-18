module

public import Lemmata.BoundedIndependence.FixedHost.SplitMatroid.Minimum
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.SplitMatroid
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Prices equal to 1 off a capped set give a minimum cost of at least
m-r. The local distance test therefore has a positive margin for
every finite approximation factor, using only binary prices.
-/
open Local
variable {E P R X Y : Type} [DecidableEq E] [Fintype E] [AddCommGroup P] [Module ℝ P]
    {M : Matroid E} {α β δ u : ℝ} {m h r d : ℕ} {e : Grid m h ↪ E}
    {φ : X → Cube (Bits m h)} {ψ : Y → Cube (Bits m h)}

def minMatrix (φ : X → Cube (Bits m h)) (ψ : Y → Cube (Bits m h)) (β : ℝ) :=
  fun x y => gap β (ψ y) (φ x)

theorem gap_witness [Fintype Y] [Nonempty Y] (hm : 0 < m)
    (hb : 0 < β) (hu : 0 < u) (hd : h ≤ d) (hg : 0 + h*u + δ ≤ β) :
    Witness φ ψ (minMatrix φ ψ β) d u δ := by
  refine witness_of_budget (fun y => gap β (ψ y)) (fun y => gap_budget hm _ _)
    hd hu.le (c := -β) ?_ ?_ ?_
  · intro x y
    unfold gap
    linarith [show 0 ≤ (m:ℝ)⁻¹ * (same (φ x) (ψ y)).card by positivity]
  · apply expect_le univ_nonempty
    intro y _
    have he : same (ψ y) (ψ y) = univ := by ext; simp [same]
    rw [gap,he,card_univ,Fintype.card_fin,inv_mul_cancel₀ (by positivity)]
    linarith
  · linarith

namespace CapsOn
variable (H : CapsOn M e φ ψ r) (hm : 0 < m) (hα : 0 < α) (hc : α*(β*m) ≤ (m:ℝ)-r)
include H hm hα hc

def linear (F : MinLP M P R α) : AffineLP (minMatrix φ ψ β) P R where
  H := F.H
  point y := F.data.point (row e (ψ y))
  objective x := rescale m β (F.data.price (row e (φ x))ᶜ)
  feasible _ := F.data.feasible _ (H.bases _)
  exact_on := H.column F.data hm β
  valid := H.valid F.data hm hα hc

def psd (F : MinSDP M P R α) : PSD.AffineSDP (minMatrix φ ψ β) P R where
  pencil := F.pencil
  point y := F.data.point (row e (ψ y))
  objective x := rescale m β (F.data.price (row e (φ x))ᶜ)
  feasible _ := F.data.feasible _ (H.bases _)
  exact_on := H.column F.data hm β
  valid := H.valid F.data hm hα hc

variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] [Fintype R]

theorem finite (hφ : UniformTo φ (2*d)) (hψ : UniformTo ψ (2*d)) (hb : 0 < β)
    (hu : 0 < u) (hd : h ≤ d) (hg : 0 + h*u + δ ≤ β) :
    (MinLP M P R α → δ*exp (speed u*d) ≤ 54*(Fintype.card R + 1:ℝ)^2) ∧
    (MinSDP M P R α → δ*exp (speed u*d) ≤ 54*(Fintype.card R + 1:ℝ)^2) := by
  have hw := gap_witness (φ := φ) (ψ := ψ) hm hb hu hd hg
  constructor
  · intro F
    exact (hw.lp hφ hψ le_rfl hu (H.linear hm hα hc F)).trans
      (by nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card R)])
  · intro F
    exact hw.sdp hφ hψ le_rfl hu (H.psd hm hα hc F)

end CapsOn

theorem Good.cap_bound {A : Family m h} {k a : ℕ} (G : Good A k a)
    (e : Grid m h ↪ E) (hr : a+m ≤ r+r) (ha : a ≤ r) :
    CapsOn (G.matroid e hr ha) e (low A) (high A) r :=
  ⟨fun B hb => ((G.exact_base e hr ha B).mp hb).1,
    fun B hb => ((G.exact_base e hr ha B).mp hb).2,G.feasible e hr ha⟩

theorem Nested.cap_bound {F : Type} [_root_.Field F] {k a : ℕ} (A : Nested F m r a k)
    (e : Grid m h ↪ E) (σ : Cube (Fin h) ≃ F) :
    CapsOn (A.matroid e σ) e (translated σ A.code 0)
      (translated σ A.code A.shift) r := by
  refine ⟨fun B hb => (((A.rules e σ).isBase _ B).mp hb).1,?_,A.base e σ⟩
  intro B hb x
  simp only [translated,add_zero]
  exact (((A.rules e σ).isBase _ B).mp hb).2 x

end FixedHost.Rank.SplitMatroid

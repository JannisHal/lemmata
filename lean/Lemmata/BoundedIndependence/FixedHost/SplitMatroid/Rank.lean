module

public import Lemmata.BoundedIndependence.FixedHost.SplitMatroid.Model
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.SplitMatroid
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Use all base points of the common formulation but only test one
transversal per input. The ordered pair of supports is held fixed
across the linear and semidefinite estimates.
-/
open Local
variable {E P R : Type} [DecidableEq E] [Fintype E] [AddCommGroup P] [Module ℝ P]
  {m h a r d : ℕ} {u δ α β : ℝ} {A : Family m h}
namespace Good
variable (G : Good A (2*d) a) (e : Grid m h ↪ E) (hr : a+m ≤ r+r)
    (ha : a ≤ r) (hm : 0 < m) (hα : 0 ≤ α) (hc : α*r ≤ (1-β)*m)

include hm hα hc

def linear (F : BaseLP (G.matroid e hr ha) P R α) :
    AffineLP (matrix A β) P R where
  H := F.H
  point y := F.data.point (row e (high A y))
  objective x := normalize m β (F.data.price (row e (low A x)))
  feasible _ := F.data.feasible _ (G.feasible e hr ha _)
  exact_on := G.column e hr ha F.data β
  valid := G.valid e hr ha F.data hm hα hc

def psd (F : BaseSDP (G.matroid e hr ha) P R α) :
    PSD.AffineSDP (matrix A β) P R where
  pencil := F.pencil
  point y := F.data.point (row e (high A y))
  objective x := normalize m β (F.data.price (row e (low A x)))
  feasible _ := F.data.feasible _ (G.feasible e hr ha _)
  exact_on := G.column e hr ha F.data β
  valid := G.valid e hr ha F.data hm hα hc

theorem finite [Fintype R] (hb : 0 < β) (hu : 0 < u) (hd : h ≤ d)
    (hg : 0 + h*u + δ ≤ β) :
    (BaseLP (G.matroid e hr ha) P R α →
      δ*exp (speed u*d) ≤ 54*(Fintype.card R + 1:ℝ)^2) ∧
    (BaseSDP (G.matroid e hr ha) P R α →
      δ*exp (speed u*d) ≤ 54*(Fintype.card R + 1:ℝ)^2) := by
  have hw := witness A hm hb hu.le hd hg
  constructor
  · intro F
    exact (hw.lp G.uniform_low G.uniform_high le_rfl hu
      (G.linear e hr ha hm hα hc F)).trans (by
        nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card R)])
  · intro F
    exact hw.sdp G.uniform_low G.uniform_high le_rfl hu (G.psd e hr ha hm hα hc F)

end Good

end FixedHost.Rank.SplitMatroid

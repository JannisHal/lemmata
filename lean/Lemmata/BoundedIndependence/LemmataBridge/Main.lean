module

public import Lemmata.BoundedIndependence.LemmataBridge.Graphs
public import Lemmata.BoundedIndependence.LemmataBridge.Matroids
public import Lemmata.BoundedIndependence.LPPCP.Proximity.Parity

/-! An unconditional amplified-family theorem in the public `fcLP` model. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Filter LPPCP Lemmata.ExtendedFormulations
namespace LemmataBridge

/-- The gap and the polynomial budget are fixed before the input dimension.
The costs are the actual fractions of failures, with common tests `C` and
varying unary comparisons to `U x`. The sign -1 means minimization. -/
theorem amplified_fcLP : ∃ (L K d t : ℕ) (u v κ : ℝ), 1 ≤ L ∧ 0 < κ ∧
    0 < u ∧ u < v ∧ v < 1 ∧ ∀ᶠ n : ℕ in atTop,
    let M := sampleSize (n*L) (1/16)
    ∃ (p R : ℕ) (C : Tests M p K R) (U : Cube (3*n) → Cube M),
      0 < R ∧ p+R ≤ (M+1)^t ∧ (∀ x w, v ≤ violation 1 d C (U x) w) ∧
      (⌈Real.exp (κ*((n*L:ℕ):ℝ)^(1/14:ℝ))⌉₊ : ℕ∞) ≤
        fcLP (-1) (fun x => violation 1 d C (U x)) (fun _ => u) (fun _ => v) := by
  obtain ⟨L,K,d,t,c,s,κ,hL,hκ,hc,hcs,hs,H⟩ :=
    amplified_unconditional (ρ := 1/2) (by norm_num) (by norm_num)
  refine ⟨L,K,d,t,_,_,κ,hL,hκ,hc,hcs,hs,?_⟩
  norm_num only [show ((1:ℝ)-1/2)/8 = 1/16 by norm_num] at H
  filter_upwards [H] with n hn
  obtain ⟨A⟩ := hn
  refine ⟨A.Q.p,A.Q.R,A.Q.C,eval A.Q.B ∘ rhs A.A A.b,A.Q.tapes,A.Q.size,A.Q.sound,?_⟩
  apply allRows_fcLP (by norm_num)
  · intro x w
    simp only [neg_one_mul,neg_le_neg_iff]
    exact A.Q.sound x w
  · simp only [neg_one_mul,neg_sub]
    exact fun _ _ _ _ _ P => A.hard P

end LemmataBridge

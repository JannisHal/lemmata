module

public import Lemmata.TspBounds.Weighted.Spread

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! Solve the homogeneous twist map along the hub chain and then at
each pendant leaf. Row independence and the short-test estimate imply
the full uniformity assertion on the affine clean fibre. -/
noncomputable section
namespace TspWeighted
open Finset TspCount FixedHost.Rank
variable {l n : ℕ}

def pathBit (t : Twists l n) (v : Name n) : ℕ → Bool
  | 0 => false
  | j+1 => if h : j < l then pathBit t v j ^^ t ((v,⟨j,h⟩),0) else false

def integrate (t : Twists l n) : Seed l n :=
  Sum.elim (fun p => pathBit t p.1 p.2)
    (fun p => pathBit t p.1.1 (root p.1 p.2).2 ^^ t (p.1,leaf p.2))

theorem onto : Function.Surjective (dTwist (l := l) (n := n)) := by
  intro t
  refine ⟨integrate t,?_⟩
  funext j
  obtain ⟨⟨v,k⟩,j⟩ := j
  fin_cases j
  · change (pathBit t v k.val ^^ pathBit t v (k.val+1)) = t ((v,k),0)
    rw [pathBit,dite_eq_left k.isLt]
    simp
  · simp [integrate,dTwist,endpoints,root,leaf]
  · simp [integrate,dTwist,endpoints,root,leaf]

lemma no_test {w : Wiring l n} {A : Finset (Switch l n)} (h : EqualSigns w A ∅) : A = ∅ := by
  by_contra ha
  have he (t : Twists l n) : chi A t = 1 := by
    obtain ⟨δ,rfl⟩ := onto t
    exact (h δ).trans (chi_empty _)
  have := cube_uniform A.card A ha le_rfl
  simp [he] at this

theorem uniform {w : Wiring l n} {d : ℕ} (h : IndependentTo (labels (label w)) (loss l * d)) :
    Nonempty (Clean w) ∧ UniformTo (fun y : Clean w => twist y.val) d := by
  apply conditional twist_shift (check_shift w)
  intro A S ha he
  change EqualSigns w A S at he
  have hs : S = ∅ := by
    by_contra hs
    obtain ⟨v,hv⟩ := h S hs (he.size.trans (Nat.mul_le_mul_left _ ha))
    exact he.list v hv
  subst S
  exact ⟨no_test he,rfl⟩

end TspWeighted

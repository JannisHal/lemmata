module

public import Lemmata.BoundedIndependence.FixedHost.SplitMatroid.Nullspace
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.SplitMatroid
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
It suffices to supply the standard evaluation-space estimates. The
auxiliary-space condition uses the dimension lower bound r-4v+1-g
and g ≤ v. The length B*v need not be even for these inequalities.
-/
namespace Tower
variable {F : Type} [_root_.Field F] [Fintype F] {B v : ℕ}

lemma parameters (hB : 15 ≤ B) (hv : 0 < v) :
    4*v + height B v < B*v ∧ 4*v + B*v ≤ height B v + height B v ∧
      B*v - height B v ≤ height B v - 4*v + 1 - v := by
  have hh : 15*v ≤ B*v := Nat.mul_le_mul_right v hB
  unfold height
  omega

def build (hB : 15 ≤ B) (hv : 0 < v)
    (C H D P : Submodule F (Vec F (B*v))) (w : Vec F (B*v))
    (hC : C ≤ H) (hw : w ∈ H) (hn : w ∉ C)
    (hu : Projects C (2*v)) (hz : Zeros H (4*v))
    (hi : D ≤ P) (hm : ∀ f ∈ C, ∀ d ∈ D, f*d ∈ P)
    (hd : Nat.card F^(height B v - 4*v + 1 - v) ≤ Nat.card D)
    (hp : Zeros P (height B v)) : Level F B v where
  code := C
  plus := H
  shift := w
  aux := D
  prod := P
  sub := hC
  member := hw
  outside := hn
  project := hu
  distance := hz
  inside := hi
  multiply := hm
  dim := by
    refine le_trans ?_ hd
    apply pow_le_pow_right₀ _ (parameters hB hv).2.2
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card.le
  zero := hp
  short := (parameters hB hv).1
  separate := (parameters hB hv).2.1

end Tower

end FixedHost.Rank.SplitMatroid

module

public import Lemmata.BoundedIndependence.FixedHost.SplitMatroid.Codes
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.SplitMatroid
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Fixing the designated coordinate on either side preserves all
moments up to the test radius. The signed test only uses these
ordinary binary moments, even though a weight reads a whole block.
-/
variable {m h a k : ℕ}

abbrev Input (m : ℕ) := Finset (Fin m)
def zeroSide (x : Input m) : Finset (Messages m) := x.image some
def oneSide (x : Input m) : Finset (Messages m) := insert none (zeroSide x)

@[simp] lemma zero_mem (x : Input m) (i : Fin m) : some i ∈ zeroSide x ↔ i ∈ x := by
  simp [zeroSide]

@[simp] lemma zero_out (x : Input m) : none ∉ zeroSide x := by simp [zeroSide]

lemma apart (x y : Input m) : zeroSide x ≠ oneSide y :=
  fun h => zero_out x (h.symm ▸ mem_insert_self _ _)

lemma faithful : Function.Injective (zeroSide (m := m)) := by
  intro x y he
  ext i
  rw [← zero_mem,← zero_mem,he]

def low (A : Family m h) (x : Input m) := encode A (zeroSide x)
def high (A : Family m h) (x : Input m) := encode A (oneSide x)
def checkBits (A : Family m h) (s : Finset (Bits m h)) : Cube (Messages m) :=
  fun v => parity s (fun i => A i v)

lemma duality (A : Family m h) (s : Finset (Bits m h)) (T : Finset (Messages m)) :
    chi s (encode A T) = chi T (checkBits A s) := by
  simp only [chi,encode,checkBits,sign_parity]
  rw [prod_comm]

namespace Good
variable {A : Family m h} (G : Good A k a)
include G

lemma uniform_low : UniformTo (low A) k := by
  intro s hn hs
  obtain ⟨v,hv⟩ := G.detects hn hs
  let f := fun x : Input m => x ∆ {v}
  have hf : Function.Involutive f := fun x => symmDiff_symmDiff_cancel_right _ _
  apply char_zero _ _ hf.toPerm
  intro x
  change chi s (encode A (zeroSide (x ∆ {v}))) = -chi s (encode A (zeroSide x))
  rw [duality,duality,zeroSide,image_symmDiff _ _ (Option.some_injective _),
    image_singleton,← chi_diff]
  have hh : chi {some v} (checkBits A s) = -1 := by simp [chi,checkBits,hv,sign]
  rw [hh,mul_neg_one]
  rfl

lemma uniform_high : UniformTo (high A) k := by
  intro s hn hs
  have he (x : Input m) : chi s (high A x) =
      sign (checkBits A s none) * chi s (low A x) := by
    rw [high,low,duality,duality,oneSide,chi,prod_insert (zero_out x)]
    rfl
  simp only [he,← mul_expect,G.uniform_low s hn hs,mul_zero]

end Good

end FixedHost.Rank.SplitMatroid

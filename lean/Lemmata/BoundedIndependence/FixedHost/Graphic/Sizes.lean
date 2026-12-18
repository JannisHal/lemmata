module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.Promise
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Graphic
open Finset
open scoped BigOperators symmDiff
open Real (exp)

open Paired Venue

/-!
Use the same constants for both graph classes. The cubic
case requires even N and the nonregular case allows all sizes.
-/
namespace Concrete
variable {B M N : ℕ} {regular : Bool}

def limit (B M : ℕ) :=
  max (Layered.threshold (3*B) M) (Layered.threshold (5*B) M)

def fraction (B M : ℕ) := Layered.fraction (5*B) M

lemma fraction_pos (hB : 0 < B) (hM : 0 < M) : 0 < fraction B M :=
  Layered.fraction_pos (by omega) hM

lemma sizes (hB : 0 < B) (hM : 0 < M) (hN : limit B M ≤ N)
    (hz : regular = true → N%2 = 0) :
    ∃ n u d : ℕ, N = scale regular * (1000000*(B*n)) + u ∧
      0 < n ∧ u ≤ 5*(B*n) ∧ (regular = true → u%2 = 0) ∧
      M*d ≤ n ∧ fraction B M*N ≤ d := by
  obtain ⟨hl,hr⟩ := max_le_iff.mp hN
  cases regular
  · obtain ⟨n,u,d,he,hn,_,hu,hd,hκ⟩ := Layered.sizes (by omega) hM hl
    have hh : fraction B M ≤ Layered.fraction (3*B) M := by
      unfold fraction Layered.fraction
      apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
      push_cast
      gcongr
      norm_num
    refine ⟨n,u,d,?_,hn,?_,by simp,hd,(mul_le_mul_of_nonneg_right hh
      (Nat.cast_nonneg N)).trans hκ⟩
    · rw [he]
      norm_num [scale]
      ring
    · rw [mul_assoc] at hu
      omega
  · obtain ⟨n,u,d,he,hn,_,hu,hd,hκ⟩ := Layered.sizes (by omega) hM hr
    rw [mul_assoc 5 B n] at hu
    refine ⟨n,u,d,?_,hn,hu,?_,hd,hκ⟩
    · rw [he]
      norm_num [scale]
      ring
    · have := hz rfl
      intro _
      omega

end Concrete

end FixedHost.Rank.Graphic

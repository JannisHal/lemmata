module

public import Lemmata.BoundedIndependence.FixedHost.SplitMatroid.Generator
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.SplitMatroid
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Separate the roles of the last input coordinate. When fixed to zero,
the resulting codewords index caps. When fixed to one they will
provide bases. Every two distinct messages agree on few blocks.
-/

variable {m h a k : ℕ}

structure Good (A : Family m h) (k a : ℕ) : Prop where
  dual : A ∉ short m h k
  primal : A ∉ close m h a

theorem choose_table (hh : 0 < h) {s : ℕ} (hm : m = 2*s)
    (hk : 4*h*k+s+2 ≤ m) (ha : m+1+m+2 ≤ a*h) :
    ∃ A : Family m h, Good A k a := by
  have hs := short_bound hh hm hk
  have hc := close_bound ha
  have ht := card_union_le (short m h k) (close m h a)
  have hn : 0 < Fintype.card (Family m h) := Fintype.card_pos
  have he : (short m h k ∪ close m h a).card < (univ : Finset (Family m h)).card := by
    rw [card_univ]
    omega
  obtain ⟨A,_,hA⟩ := exists_mem_notMem_of_card_lt_card he
  exact ⟨A,fun h => hA (mem_union_left _ h),fun h => hA (mem_union_right _ h)⟩

def encode (A : Family m h) (S : Finset (Messages m)) : Cube (Bits m h) :=
  fun i => parity S (A i)

def block (z : Cube (Bits m h)) (j : Fin m) : Cube (Fin h) := fun r => z (j,r)

def same (x y : Cube (Bits m h)) := univ.filter (fun j => block x j = block y j)

lemma difference {V : Type} [DecidableEq V] (S T : Finset V) (x : Cube V)
    (hh : parity S x = parity T x) : parity (S ∆ T) x = false := by
  have e : sign (parity (S ∆ T) x) = 1 := by
    rw [sign_parity,← chi_diff,← sign_parity,← sign_parity,hh]
    cases parity T x <;> norm_num [sign]
  cases hx : parity (S ∆ T) x
  · rfl
  · rw [hx] at e
    norm_num [sign] at e

namespace Good
variable {A : Family m h} (G : Good A k a)
include G

lemma detects {s : Finset (Bits m h)} (hne : s ≠ ∅) (hs : s.card ≤ k) :
    ∃ v : Fin m, parity s (fun i => A i (some v)) = true := by
  by_contra hn
  apply G.dual
  refine mem_biUnion.mpr ⟨s,mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),
    card_pos.mpr (nonempty_iff_ne_empty.mpr hne),hs⟩,(col_iff A).mpr ?_⟩
  intro u hu
  obtain ⟨v,_,rfl⟩ := mem_image.mp hu
  exact Bool.eq_false_iff.mpr (fun h => hn ⟨v,h⟩)

lemma agree {S T : Finset (Messages m)} (hn : S ≠ T) :
    (same (encode A S) (encode A T)).card < a := by
  by_contra! h
  obtain ⟨U,hu,hc⟩ := exists_subset_card_eq h
  have hst := mt symmDiff_eq_empty.mp hn
  have hs : S ∆ T ∈ masks m := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),
    card_pos.mpr (nonempty_iff_ne_empty.mpr hst)⟩
  apply G.primal
  refine mem_biUnion.mpr ⟨_,hs,mem_biUnion.mpr
    ⟨U,mem_powersetCard.mpr ⟨subset_univ _,hc⟩,(avoid_iff A).mpr ?_⟩⟩
  rintro ⟨j,r⟩ hj
  have he := (mem_filter.mp (hu (mem_product.mp hj).1)).2
  exact difference _ _ _ (congrFun he r)

end Good

end FixedHost.Rank.SplitMatroid

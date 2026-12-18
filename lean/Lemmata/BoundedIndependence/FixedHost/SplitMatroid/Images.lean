module

public import Lemmata.BoundedIndependence.FixedHost.SplitMatroid.Hulls
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.SplitMatroid
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Allow arbitrary affine images, with no bound on the number of lifted
variables. Only the image on the common feasible region matters.
-/
variable {E P : Type} [DecidableEq E] [AddCommGroup P] [Module ℝ P]
    {M : Matroid E} {α : ℝ} {S : Set (E → ℝ)}

structure MaxImage (M : Matroid E) (S : Set (E → ℝ)) (α : ℝ) : Prop where
  cover : baseHull M ⊆ S
  bound : ∀ x ∈ S, ∃ y ∈ independentHull M, x ≤ α • y

structure MinImage (M : Matroid E) (S : Set (E → ℝ)) (α : ℝ) : Prop where
  cover : baseHull M ⊆ S
  bound : ∀ x ∈ S, ∃ y ∈ baseHull M, y ≤ α • x

lemma between (hB : baseHull M ⊆ S) (hI : S ⊆ independentHull M) : MaxImage M S 1 :=
  ⟨hB,fun x hx => ⟨x,hI hx,by simp⟩⟩

lemma exact_min (M : Matroid E) : MinImage M (baseHull M) 1 :=
  ⟨Set.Subset.rfl,fun x hx => ⟨x,hx,by simp⟩⟩

variable (π : P →ᵃ[ℝ] (E → ℝ)) {ok : P → Prop}

lemma lift_bases (hc : baseHull M ⊆ π '' {p | ok p}) :
    ∃ u : Finset E → P, ∀ B : Finset E, M.IsBase B → ok (u B) ∧ π (u B) = point B := by
  classical
  have hh (B : Finset E) : ∃ p, M.IsBase B → ok p ∧ π p = point B := by
    by_cases h : M.IsBase B
    · obtain ⟨p,hp,he⟩ := hc (contains_base h)
      exact ⟨p,fun _ => ⟨hp,he⟩⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  exact Classical.axiomOfChoice hh

variable [Fintype E]

def price (W : Finset E) : Form P where
  lin := (massForm W).lin.comp π.linear
  offset := (massForm W).atPt (π 0)

lemma price_at (W : Finset E) (p : P) : (price π W).atPt p = ∑ i ∈ W, π p i := by
  have he : π p = π.linear p + π 0 := congrFun π.decomp p
  rw [← mass_at,he,Form.atPt,Form.atPt,map_add]
  simp only [price,Form.atPt,LinearMap.comp_apply,add_assoc]

lemma MaxImage.model (ha : 0 ≤ α) (H : MaxImage M (π '' {p | ok p}) α) :
    Nonempty (Model M ok α) := by
  obtain ⟨u,hu⟩ := lift_bases π H.cover
  refine ⟨⟨u,price π,fun B hb => (hu B hb).1,?_,?_⟩⟩
  · intro W B hb
    rw [price_at,(hu B hb).2,point_sum]
  · intro W p hp
    obtain ⟨y,hy,hh⟩ := H.bound _ ⟨p,hp,rfl⟩
    obtain ⟨B,hB,hmax⟩ := max_base M W
    refine ⟨B,hB,?_⟩
    rw [price_at]
    exact (sum_le_sum (s := W) (fun i _ => show π p i ≤ α*y i from hh i)).trans
      (by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hmax y hy) ha)

lemma MinImage.model (H : MinImage M (π '' {p | ok p}) α) :
    Nonempty (MinModel M ok α) := by
  obtain ⟨u,hu⟩ := lift_bases π H.cover
  refine ⟨⟨u,price π,fun B hb => (hu B hb).1,?_,?_⟩⟩
  · intro W B hb
    rw [price_at,(hu B hb).2,point_sum]
  · intro W p hp
    obtain ⟨y,hy,hh⟩ := H.bound _ ⟨p,hp,rfl⟩
    obtain ⟨B,hB,hmin⟩ := min_base M W
    refine ⟨B,hB,?_⟩
    rw [price_at,mul_sum]
    exact (hmin y hy).trans (sum_le_sum (fun i _ => hh i))

end FixedHost.Rank.SplitMatroid

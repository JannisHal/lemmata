module

public import Lemmata.RelativeNash.Factors

@[expose] public section

/-!
Merging duplicate actions preserves expected payoffs and transfers every
hybrid equilibrium. Supports can only decrease in the merged profile.
-/

noncomputable section
namespace Lemmata.RelativeNash.Duplicate
open Finset
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

def merge (e : I → J) (p : I → ℝ) (j : J) : ℝ := ∑ i ∈ univ with e i = j, p i

def copy (e : I → J) (A : J → J → ℝ) (i j : I) := A (e i) (e j)

variable {e : I → J} {p q : I → ℝ} {A B : J → J → ℝ}

lemma merged (e : I → J) (hp : p ∈ distSet I) : merge e p ∈ distSet J :=
  ⟨fun _ => sum_nonneg (fun _ _ => hp.1 _), (sum_fiberwise univ e p).trans hp.2⟩

lemma count (e : I → J) (p : I → ℝ) : suppSize (merge e p) ≤ suppSize p := by
  apply small_iff.mp
  refine ⟨(univ.filter fun i => 0 < p i).image e, card_image_le, ?_⟩
  intro j hj
  by_contra hn
  apply hj.not_ge
  apply sum_nonpos
  intro i hi
  exact le_of_not_gt fun h => hn
    (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,(mem_filter.mp hi).2⟩)

lemma expectation (e : I → J) (p : I → ℝ) (v : J → ℝ) :
    avg (merge e p) v = avg p (fun i => v (e i)) := by
  refine Eq.trans ?_ (sum_fiberwise univ e (fun i => p i * v (e i)))
  simp only [avg, merge, Finset.sum_mul]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i hi => ?_
  rw [(mem_filter.mp hi).2]

lemma preserve {ε δ : ℝ} (he : Function.Surjective e)
    (h : HybridGood ε δ (copy e A) p q) :
    HybridGood ε δ A (merge e p) (merge e q) := by
  have hv (j : J) : vals A (merge e q) j = avg q (fun i => A j (e i)) :=
    expectation e q _
  intro j
  obtain ⟨i,rfl⟩ := he j
  rw [expectation, hv]
  simp only [hv]
  exact h i

theorem decode {ε δ : ℝ} (he : Function.Surjective e)
    (h : HybridANE ε δ (copy e A) (copy e B) p q) :
    HybridANE ε δ A B (merge e p) (merge e q) :=
  ⟨merged _ h.1, merged _ h.2.1, preserve he h.2.2.1, preserve he h.2.2.2⟩

end Lemmata.RelativeNash.Duplicate

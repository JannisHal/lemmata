module

public import Lemmata.BoundedIndependence.FixedHost.SplitMatroid.Joint
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.SplitMatroid
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Convex hulls of actual incidence vectors. The feasible image may
contain all the bases without containing every independent set.
-/
variable {E : Type} [DecidableEq E] {M : Matroid E}

def baseHull (M : Matroid E) : Set (E → ℝ) :=
  convexHull ℝ {x | ∃ B : Finset E, M.IsBase B ∧ point B = x}

def independentHull (M : Matroid E) : Set (E → ℝ) :=
  convexHull ℝ {x | ∃ I : Finset E, M.Indep I ∧ point I = x}

lemma contains_base {B : Finset E} (hb : M.IsBase B) : point B ∈ baseHull M :=
  subset_convexHull ℝ _ ⟨B,hb,rfl⟩

lemma hull_mono (M : Matroid E) : baseHull M ⊆ independentHull M := by
  apply convexHull_mono
  rintro _ ⟨B,hB,rfl⟩
  exact ⟨B,hB.indep,rfl⟩

omit [DecidableEq E] in
lemma mass_linear (W : Finset E) : IsLinearMap ℝ (fun x : E → ℝ => ∑ i ∈ W, x i) := by
  constructor
  · intro x y
    simp [sum_add_distrib]
  · intro t x
    simp [mul_sum]

variable [Fintype E]

lemma max_base (M : Matroid E) (W : Finset E) :
    ∃ B : Finset E, M.IsBase B ∧
      ∀ p ∈ independentHull M, ∑ i ∈ W, p i ≤ ((W ∩ B).card:ℝ) := by
  classical
  let T := univ.filter (fun B : Finset E => M.IsBase B)
  have ht : T.Nonempty := by
    obtain ⟨B,hb⟩ := M.exists_isBase
    exact ⟨B.toFinset,mem_filter.mpr ⟨mem_univ _,by simpa⟩⟩
  obtain ⟨B,hb,hmax⟩ := exists_max_image T (fun B => (W ∩ B).card) ht
  refine ⟨B,(mem_filter.mp hb).2,?_⟩
  suffices hh : independentHull M ⊆ {p | ∑ i ∈ W, p i ≤ ((W ∩ B).card:ℝ)} from
    fun _ hp => hh hp
  refine convexHull_min ?_ (convex_halfSpace_le (mass_linear W) _)
  rintro _ ⟨I,hi,rfl⟩
  obtain ⟨C,hc,hsub⟩ := hi.exists_isBase_superset
  have he : I ⊆ C.toFinset := by simpa using hsub
  have hc' : C.toFinset ∈ T := mem_filter.mpr ⟨mem_univ _,by simpa⟩
  change ∑ i ∈ W, point I i ≤ _
  rw [point_sum]
  exact_mod_cast (card_le_card (inter_subset_inter (Subset.refl W) he)).trans (hmax _ hc')

lemma min_base (M : Matroid E) (W : Finset E) :
    ∃ B : Finset E, M.IsBase B ∧
      ∀ p ∈ baseHull M, ((W ∩ B).card:ℝ) ≤ ∑ i ∈ W, p i := by
  classical
  let T := univ.filter (fun B : Finset E => M.IsBase B)
  have ht : T.Nonempty := by
    obtain ⟨B,hb⟩ := M.exists_isBase
    exact ⟨B.toFinset,mem_filter.mpr ⟨mem_univ _,by simpa⟩⟩
  obtain ⟨B,hb,hmin⟩ := exists_min_image T (fun B => (W ∩ B).card) ht
  refine ⟨B,(mem_filter.mp hb).2,?_⟩
  suffices hh : baseHull M ⊆ {p | ((W ∩ B).card:ℝ) ≤ ∑ i ∈ W, p i} from
    fun _ hp => hh hp
  refine convexHull_min ?_ (convex_halfSpace_ge (mass_linear W) _)
  rintro _ ⟨I,hi,rfl⟩
  change _ ≤ ∑ i ∈ W, point I i
  rw [point_sum]
  exact_mod_cast hmin I (mem_filter.mpr ⟨mem_univ _,hi⟩)

end FixedHost.Rank.SplitMatroid

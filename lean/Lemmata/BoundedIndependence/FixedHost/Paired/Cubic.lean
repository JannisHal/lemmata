module

public import Lemmata.BoundedIndependence.FixedHost.Paired.Order
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Paired
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
A switch is an edge of a simple cubic bipartite graph on the equations.
The two row incidences of a switch are independent of their order on
the variable path.
-/

structure Cubic (J E X : Type) [DecidableEq E] where
  row : J → Finset E
  triple : ∀ j, (row j).card = 3
  split : (Bool × X) ≃ J
  left : E → X
  right : E → X
  simple : ∀ i j, left i = left j → right i = right j → i = j
  incidence : ∀ i j, i ∈ row j ↔
    j = split (false,left i) ∨ j = split (true,right i)

namespace Cubic
variable {J E X : Type} [DecidableEq E] [Fintype E] [DecidableEq J] [Fintype J]
  [DecidableEq X] [Fintype X] (G : Cubic J E X)

abbrev lo (i : E) := G.split (false,G.left i)
abbrev hi (i : E) := G.split (true,G.right i)

omit [Fintype E] [DecidableEq J] [Fintype J] [DecidableEq X] [Fintype X] in
lemma different (i : E) : G.lo i ≠ G.hi i := by simp [lo,hi]

omit [Fintype E] [DecidableEq J] [Fintype J] [DecidableEq X] [Fintype X] in
lemma mem_lo (x : X) (i : E) :
    i ∈ G.row (G.split (false,x)) ↔ x = G.left i := by simp [G.incidence]

omit [Fintype E] [DecidableEq J] [Fintype J] [DecidableEq X] [Fintype X] in
lemma mem_hi (x : X) (i : E) :
    i ∈ G.row (G.split (true,x)) ↔ x = G.right i := by simp [G.incidence]

def near (y : X) := (G.row (G.split (true,y))).image G.left

omit [Fintype E] [DecidableEq J] [Fintype J] in
lemma near_left (x : X) :
    univ.filter (fun y => x ∈ G.near y) = (G.row (G.split (false,x))).image G.right := by
  ext y
  rw [mem_filter, and_iff_right (mem_univ _),near,mem_image,mem_image]
  simp only [mem_lo,mem_hi]
  exact ⟨fun ⟨i,hi,hi'⟩ => ⟨i,hi'.symm,hi.symm⟩,
    fun ⟨i,hi,hi'⟩ => ⟨i,hi'.symm,hi.symm⟩⟩

omit [Fintype E] [DecidableEq J] [Fintype J] [Fintype X] in
lemma right_card (y : X) : (G.near y).card = 3 := by
  unfold near
  rw [card_image_of_injOn, G.triple]
  intro i hi j hj he
  exact G.simple i j he (((G.mem_hi _ _).mp hi).symm.trans ((G.mem_hi _ _).mp hj))

omit [Fintype E] [DecidableEq J] [Fintype J] in
lemma left_card (x : X) : (univ.filter (fun y => x ∈ G.near y)).card = 3 := by
  rw [near_left,card_image_of_injOn,G.triple]
  intro i hi j hj he
  exact G.simple i j (((G.mem_lo _ _).mp hi).symm.trans ((G.mem_lo _ _).mp hj)) he

def Independent (S : Finset J) : Prop := ∀ i, G.lo i ∈ S → G.hi i ∉ S

def side (S : Finset J) (b : Bool) := univ.filter (fun x => G.split (b,x) ∈ S)

def parts (S : Finset J) := (G.side S false,G.side S true)

omit [Fintype E] [DecidableEq X] in
lemma size (S : Finset J) :
    S.card = (G.parts S).1.card + (G.parts S).2.card := by
  have he : S.card = ∑ j, if j ∈ S then 1 else 0 := by
    rw [← card_filter,filter_mem_eq_inter,univ_inter]
  rw [he,← G.split.sum_comp]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,parts,side,card_filter]
  exact Nat.add_comm _ _

omit [Fintype E] [Fintype J] [DecidableEq X] in
lemma inject : Function.Injective G.parts := by
  intro S T h
  have he (b : Bool) : G.side S b = G.side T b := by
    cases b
    · exact (Prod.mk.inj h).1
    · exact (Prod.mk.inj h).2
  ext j
  obtain ⟨⟨b,x⟩,rfl⟩ := G.split.surjective j
  simpa only [side,mem_filter,mem_univ,true_and] using
    (show x ∈ G.side S b ↔ x ∈ G.side T b by rw [he])

omit [Fintype E] [Fintype J] in
lemma allowed {S : Finset J} (h : G.Independent S) :
    G.parts S ∈ Bipartite.choices G.near := by
  apply Bipartite.mem_choices.mpr
  intro y hy
  refine mem_filter.mpr ⟨mem_univ _,eq_empty_iff_forall_notMem.mpr ?_⟩
  intro x hxy
  have hx : G.split (false,x) ∈ S := (mem_filter.mp (mem_inter.mp hxy).1).2
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_inter.mp hxy).2
  rw [G.mem_hi] at hi
  have hy' : G.split (true,y) ∈ S := (mem_filter.mp hy).2
  rw [hi] at hy'
  exact h i hx hy'

end Cubic

namespace Cubic
variable {J E X : Type} [DecidableEq E] [Fintype E] [DecidableEq J] [Fintype J]
  [DecidableEq X] [Fintype X] (G : Cubic J E X)

def independentSets : Finset (Finset J) := by
  classical
  exact univ.filter G.Independent

omit [Fintype E] [DecidableEq J] [DecidableEq X] [Fintype X] in
lemma independent_iff {S : Finset J} : S ∈ G.independentSets ↔ G.Independent S := by
  simp [independentSets]

omit [Fintype E] in
theorem independent_sum (z : ℝ) (hz : 0 < z) :
    (∑ S ∈ G.independentSets, z^S.card)^3 ≤ (2*(1+z)^3-1)^Fintype.card X := by
  have hn := Bipartite.independent G.near 3 (by decide) G.left_card G.right_card z hz
  have hs : G.independentSets.image G.parts ⊆ Bipartite.choices G.near := by
    intro w hw
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hw
    exact G.allowed (G.independent_iff.mp hS)
  refine le_trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) ?_ 3) hn
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
  rw [sum_image G.inject.injOn]
  exact sum_congr rfl fun S _ => congrArg (z^·) (G.size S)

def touched (S : Finset J) := S.biUnion G.row

omit [Fintype E] [DecidableEq J] [Fintype J] [DecidableEq X] [Fintype X] in
lemma touched_iff (i : E) (S : Finset J) :
    i ∈ G.touched S ↔ G.lo i ∈ S ∨ G.hi i ∈ S := by
  simp only [touched,mem_biUnion,G.incidence]
  constructor
  · rintro ⟨j,hj,h|h⟩
    · subst j; exact .inl hj
    · subst j; exact .inr hj
  · rintro (h|h)
    · exact ⟨_,h,.inl rfl⟩
    · exact ⟨_,h,.inr rfl⟩

omit [Fintype E] [DecidableEq J] [Fintype J] [DecidableEq X] [Fintype X] in
lemma touched_card {S : Finset J} (h : G.Independent S) :
    (G.touched S).card = 3*S.card := by
  rw [touched,card_biUnion]
  · simp [G.triple,mul_comm]
  intro j hj l hl hjl
  apply disjoint_left.mpr
  intro i hi hi'
  rcases (G.incidence i j).mp hi with rfl|rfl <;>
    rcases (G.incidence i l).mp hi' with rfl|rfl
  · contradiction
  · exact h i hj hl
  · exact h i hl hj
  · contradiction

end Cubic

end FixedHost.Rank.Paired

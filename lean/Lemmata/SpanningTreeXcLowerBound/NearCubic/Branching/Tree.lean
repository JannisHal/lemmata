module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Branching.Core

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
Labeled branching trees. Each column has an injective assignment of core
positions and a parent choice for every remaining label. The assignment
is extended to a bijection between all vertex roles and the ground set.
-/

namespace BranchingTree
open Finset BranchingReuse BranchingReuse.Geometry BranchingDraw BranchingCore
  BranchingPrune BranchingLayer
open scoped Classical
noncomputable section

structure Tree (V : Type) (k : ℕ) where
  core : Role k ↪ V
  owner : V → Option (Fin k)

variable {V L : Type} {k r : ℕ}

def vertexEquiv : Vertex k L ≃ Role k ⊕ L where
  toFun
    | .center => .inl (mid .center)
    | .x i => .inl (mid (.x i))
    | .y i => .inl (mid (.y i))
    | .endpoint i => .inl (ep i)
    | .leaf z => .inr z
  invFun
    | .inl (.inl .center) => .center
    | .inl (.inl (.x i)) => .x i
    | .inl (.inl (.y i)) => .y i
    | .inl (.inr i) => .endpoint i
    | .inr z => .leaf z
  left_inv := by intro v; cases v <;> rfl
  right_inv := by rintro (((_ | _ | _) | _) | _) <;> rfl

abbrev Leaf (t : Tree V k) := {z : V // z ∉ Set.range t.core}

instance (priority := 1800) finiteLeaf [Fintype V] (t : Tree V k) : Fintype (Leaf t) :=
  Fintype.ofFinite _

def tag (t : Tree V k) : Vertex k (Leaf t) ≃ V :=
  vertexEquiv.trans ((Equiv.sumCongr (Equiv.ofInjective t.core t.core.injective)
    (Equiv.refl (Leaf t))).trans (Equiv.sumCompl (fun z => z ∈ Set.range t.core)))

@[simp] lemma tag_c (t : Tree V k) : tag t .center = t.core (mid .center) := rfl
@[simp] lemma tag_x (t : Tree V k) (i : Fin k) : tag t (.x i) = t.core (mid (.x i)) := rfl
@[simp] lemma tag_y (t : Tree V k) (i : Fin k) : tag t (.y i) = t.core (mid (.y i)) := rfl
@[simp] lemma tag_e (t : Tree V k) (i : Fin k) : tag t (.endpoint i) = t.core (ep i) := rfl
@[simp] lemma tag_l (t : Tree V k) (z : Leaf t) : tag t (.leaf z) = z.val := rfl

def owner (t : Tree V k) (z : Leaf t) := t.owner z
def marks (t : Tree V k) (S : Finset V) : Set (Vertex k (Leaf t)) :=
  {v | tag t v ∈ S}

def entry [Fintype V] (t : Tree V k) (S : Finset V) := slack (owner t) (marks t S)

variable [DecidableEq V] {F : Finset V} {w : Draw (Role k) F}

def column (w : Draw (Role k) F) (h : Function.Injective (value w)) (o : V → Fin k) :
    Tree V k := ⟨⟨value w,h⟩,fun z => if z ∈ F then some (o z) else none⟩

@[simp] lemma col (h : Function.Injective (value w)) (o : V → Fin k) (p : Role k) :
    (column w h o).core p = value w p := rfl

def points (w : Draw (Role k) F) := block (ends k) w
def inside (w : Draw (Role k) F) := block (BranchingCore.inner k) w
def coord (w : Draw (Role k) F) (p : Position k) := value w (mid p)
def coordSet (w : Draw (Role k) F) (J : Finset (Position k)) := J.image (coord w)

lemma in_block (h : Function.Injective (value w)) (p : Role k) (S : Finset (Role k)) :
    value w p ∈ block S w ↔ p ∈ S := by
  constructor
  · intro hp
    obtain ⟨q,hq,he⟩ := mem_image.mp hp
    rwa [h he] at hq
  · exact mem_image_of_mem _

omit [DecidableEq V] in
lemma inject_coord (h : Function.Injective (value w)) : Function.Injective (coord w) :=
  fun _ _ he => Sum.inl.inj (h he)

lemma in_points (h : Function.Injective (value w)) (p : Position k) :
    coord w p ∉ points w := by
  simp [coord,points,in_block h,ends,ep,mid]

lemma in_inside (w : Draw (Role k) F) (p : Position k) : coord w p ∈ inside w :=
  mem_image_of_mem _ (mem_image_of_mem mid (mem_univ p))

lemma endpoint (w : Draw (Role k) F) (i : Fin k) : value w (ep i) ∈ points w :=
  mem_image_of_mem _ (mem_image_of_mem ep (mem_univ i))

lemma end_out (h : Function.Injective (value w)) (i : Fin k) :
    value w (ep i) ∉ inside w := by
  simp [inside,in_block h,BranchingCore.inner,ep,mid]

lemma coord_mem (h : Function.Injective (value w)) (p : Position k) (J : Finset (Position k)) :
    coord w p ∈ coordSet w J ↔ p ∈ J := by
  constructor
  · intro hp
    obtain ⟨q,hq,he⟩ := mem_image.mp hp
    rwa [inject_coord h he] at hq
  · exact mem_image_of_mem _

lemma coord_sub (w : Draw (Role k) F) (J : Finset (Position k)) :
    coordSet w J ⊆ inside w := by
  intro v hv
  obtain ⟨p,_,rfl⟩ := mem_image.mp hv
  exact in_inside w p

lemma point_sub (w : Draw (Role k) F) : points w ⊆ F := block_sub _ _
lemma inside_sub (h : Function.Injective (value w)) : inside w ⊆ F \ points w := by
  intro v hv
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
  obtain ⟨p,_,rfl⟩ := mem_image.mp hq
  exact mem_sdiff.mpr ⟨(w _).property,in_points h _⟩

lemma card_points (h : Function.Injective (value w)) : (points w).card = k := by
  rw [points,block,card_image_of_injective _ h,card_ends]

lemma card_inside (h : Function.Injective (value w)) : (inside w).card = 2*k+1 := by
  rw [inside,block,card_image_of_injective _ h,card_inner]

lemma card_coords (h : Function.Injective (value w)) (J : Finset (Position k)) :
    (coordSet w J).card = J.card := card_image_of_injective _ (inject_coord h)

def assignment (w : Draw (Role k) F) (J : Finset (Position k)) :=
  inside w \ coordSet w J

lemma assignment_sub (w : Draw (Role k) F) (J : Finset (Position k)) :
    assignment w J ⊆ inside w := sdiff_subset

lemma assignment_bit (h : Function.Injective (value w)) (p : Position k)
    (J : Finset (Position k)) : coord w p ∈ assignment w J ↔ p ∉ J := by
  simp [assignment,in_inside,coord_mem h]

variable [Fintype V] {o : V → Fin k} {B W : Bank V r} {U : Finset V → Bank V r}
  {N : Finset V}

omit [Fintype V] in
lemma remaining_iff (h : Function.Injective (value w)) (o : V → Fin k) (i : Fin k)
    (v : Vertex k (Leaf (column w h o))) :
    tag (column w h o) v ∈ block (rest i) w ↔ v ∈ remaining i := by
  cases v with
  | leaf z =>
    simp only [tag_l]
    refine iff_of_false ?_ (by simp [remaining])
    intro hz
    obtain ⟨p,_,he⟩ := mem_image.mp hz
    exact z.property ⟨p,he⟩
  | _ => simp [in_block h,rest,remaining,ep,mid]

omit [Fintype V] in
lemma outside_reservoir (h : Function.Injective (value w)) (o : V → Fin k)
    (v : Vertex k (Leaf (column w h o))) (hv : tag (column w h o) v ∉ F) :
    v ∈ reservoir (owner (column w h o)) := by
  have hm : ∀ p, value w p ∈ F := fun p => (w p).property
  cases v with
  | leaf z =>
    rw [tag_l] at hv
    change (if z.val ∈ F then some (o z.val) else none) = none
    exact ite_eq_right hv
  | _ => simp [hm] at hv

omit [Fintype V] in
lemma stored_sub {D : Finset V} {j : Fin r} (hD : D ∈ W j) : D ⊆ labels (W j) :=
  fun _ hz => mem_biUnion.mpr ⟨D,hD,hz⟩

set_option maxHeartbeats 550000 in
/-- A witness uses the same tree and may be a completely different row. -/
theorem stored_zero (h : Sound N B W U w o) (i : Fin k) (j : Fin r)
    (hs : special U i j w) (hn : ¬critical (W j) (coord w (.x i))) :
    ∃ S ∈ B j, entry (column w h.inj o) S = 0 := by
  unfold critical at hn
  push Not at hn
  obtain ⟨D,hD,hx⟩ := hn
  obtain ⟨S,hS,hlo,hhi⟩ := h.witness i j hs D hD
  refine ⟨S,hS,?_⟩
  let t := column w h.inj o
  have hd : D ⊆ labels (W j) := stored_sub hD
  unfold entry
  apply witness_zero (D := marks t D) (i := i)
  · intro v hv
    exact hlo ((remaining_iff h.inj o i v).mpr hv)
  · intro v hv
    rcases mem_union.mp (hhi hv) with h' | h'
    · rcases mem_union.mp h' with h'' | h''
      · exact Or.inl (Or.inl ((remaining_iff h.inj o i v).mp h''))
      · exact Or.inl (Or.inr h'')
    · exact Or.inr (outside_reservoir h.inj o v (mem_sdiff.mp h').2)
  · exact hx
  · exact fun hz => h.omitEnd i j hs (hd hz)
  · intro z hz he
    have hm : z.val ∈ D := hz
    change (if z.val ∈ F then some (o z.val) else none) = some i at he
    split at he
    · rename_i hzF
      have hei := Option.some.inj he
      exact h.ownerOK z.val hzF j (by rw [hei]; exact hs) (hd hm)
    · contradiction

def coreCost (J : Finset (Position k)) :=
  bit (Position.center ∉ J) - 1 + ∑ i, branchCost J i

omit [Fintype V] in
lemma assignment_exists (h : Function.Injective (value w)) (Q : Finset V) :
    ∃ J, Q ∩ inside w = assignment w J := by
  refine ⟨univ.filter (fun p => coord w p ∉ Q),?_⟩
  ext v
  by_cases hv : v ∈ inside w
  · obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    obtain ⟨p,_,rfl⟩ := mem_image.mp hu
    change coord w p ∈ _ ↔ coord w p ∈ _
    simp only [mem_inter,in_inside,assignment_bit h,mem_filter,mem_univ,true_and,and_true,not_not]
  · simp [assignment,hv]

set_option maxHeartbeats 550000 in
theorem comparison_slack (h : Function.Injective (value w)) (o : V → Fin k)
    {Q : Finset V} (hq : Q ⊆ F \ points w) {J : Finset (Position k)}
    (hj : Q ∩ inside w = assignment w J) :
    entry (column w h o) (points w ∪ Q) = coreCost J := by
  let t := column w h o
  let L : Set (Leaf t) := {z | z.val ∈ points w ∪ Q}
  have hm : ∀ z ∈ L, owner t z ≠ none := by
    intro z hz
    have hf := union_subset (point_sub w) (hq.trans sdiff_subset) hz
    change (if z.val ∈ F then some (o z.val) else none) ≠ none
    simp [hf]
  have hc : ∀ p, coord w p ∈ points w ∪ Q ↔ p ∉ J := by
    intro p
    rw [← assignment_bit h,hj.symm]
    simp [in_points h,in_inside]
  have he : marks t (points w ∪ Q) = row J L := by
    ext v
    cases v with
    | center => exact hc .center
    | x i => exact hc (.x i)
    | y i => exact hc (.y i)
    | endpoint i => exact iff_of_true (mem_union_left _ (endpoint w i)) trivial
    | leaf z => rfl
  change slack (owner t) (marks t _) = _
  rw [he]
  exact row_slack hm J

lemma bit_le (P : Prop) : bit P ≤ 1 := by unfold bit; split <;> norm_num

lemma cost_le (J : Finset (Position k)) : coreCost J ≤ 3*(k:ℝ) := by
  have hb : ∀ i, branchCost J i ≤ 3 := by
    intro i
    unfold branchCost
    exact (add_le_add (add_le_add (bit_le _) (bit_le _)) (bit_le _)).trans (by norm_num)
  have hs := sum_le_sum (s := univ) (fun i _ => hb i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  unfold coreCost
  linarith [bit_le (Position.center ∉ J)]

lemma comparison_le (h : Function.Injective (value w)) (o : V → Fin k)
    {Q : Finset V} (hq : Q ⊆ F \ points w) :
    entry (column w h o) (points w ∪ Q) ≤ 3*(k:ℝ) := by
  obtain ⟨J,hj⟩ := assignment_exists h Q
  rw [comparison_slack h o hq hj]
  exact cost_le J

open Position

@[simp] lemma cost_empty : coreCost (∅ : Finset (Position k)) = 0 := by
  simp [coreCost,branchCost,bit]

@[simp] lemma cost_x (i : Fin k) : coreCost {x i} = 1 := by
  simp [coreCost,branchCost,bit]

@[simp] lemma cost_y (i : Fin k) : coreCost {y i} = 1 := by
  simp [coreCost,branchCost,bit]

@[simp] lemma cost_c : coreCost ({center} : Finset (Position k)) = (k:ℝ)-1 := by
  simp [coreCost,branchCost,bit]
  ring

@[simp] lemma cost_xy (i : Fin k) : coreCost {x i,y i} = 1 := by
  have hxy : ∀ j, branchCost {x i,y i} j = if j = i then 1 else 0 := by
    intro j
    by_cases h : j = i <;> simp [branchCost,bit,h]
  simp [coreCost,hxy,bit]

@[simp] lemma cost_cy (i : Fin k) : coreCost {center,y i} = (k:ℝ)-1 := by
  have hcy : ∀ j, branchCost {center,y i} j = 1 := by
    intro j
    by_cases h : j = i <;> simp [branchCost,bit,h]
  simp [coreCost,hcy,bit]
  ring

omit [Fintype V] in
lemma lift_set (h : Function.Injective (value w)) {D : Finset V} (hs : D ⊆ inside w) :
    ∃ J, coordSet w J = D ∧ J.card = D.card := by
  let J := univ.filter (fun p => coord w p ∈ D)
  have he : coordSet w J = D := by
    ext v
    constructor
    · intro hv
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
      exact (mem_filter.mp hp).2
    · intro hv
      obtain ⟨u,hu,he⟩ := mem_image.mp (hs hv)
      obtain ⟨p,_,rfl⟩ := mem_image.mp hu
      exact mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,(show coord w p = v from he).symm ▸ hv⟩,he⟩
  exact ⟨J,he,he ▸ (card_coords h J).symm⟩

omit [Fintype V] in
lemma xy_special (h : Function.Injective (value w)) {J : Finset (Position k)} {j : Fin r}
    (hj : J.card ≤ 2) (hl : coordSet w J ∈ U (points w) j) {i : Fin k}
    (hx : x i ∈ J) (hy : y i ∈ J) : special U i j w := by
  have hs : ({x i,y i} : Finset (Position k)) ⊆ J := by simp [insert_subset_iff,hx,hy]
  have he := eq_of_subset_of_card_le hs (by simpa using hj)
  subst J
  refine ⟨_,mem_filter.mpr ⟨hl,by rw [card_coords h]; simp⟩,?_⟩
  simp [coordSet,block,pair,coord]

omit [Fintype V] in
lemma flip {J K : Finset (Position k)} {p : Position k} (h : Function.Injective (value w))
    (he : ∀ q ≠ p, q ∈ J ↔ q ∈ K) :
    ∀ v ∈ inside w, v ≠ coord w p → (v ∈ assignment w J ↔ v ∈ assignment w K) := by
  intro v hv hne
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
  obtain ⟨q,_,rfl⟩ := mem_image.mp hu
  change coord w q ∈ _ ↔ coord w q ∈ _
  rw [assignment_bit h,assignment_bit h,he q (by rintro rfl; exact hne rfl)]

end
end BranchingTree

end Lemmata.SpanningTreeXcLowerBound

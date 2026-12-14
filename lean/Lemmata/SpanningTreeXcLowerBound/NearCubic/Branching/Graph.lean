module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Branching.Asymptotic
public import Lemmata.SpanningTreeMinSplit.Trees
import all Lemmata.SpanningTreeMinSplit.Trees

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
Realize each labeled branching column by a genuine simple spanning tree.
The parent-edge count uses the graph convention of the Lemmata
SpanningTreeMinSplit entry, as in the local Broom/PlantedTree.lean.
-/

namespace BranchingGraph
open Finset SimpleGraph BranchingTree BranchingReuse.Geometry
open Lemmata.SpanningTreeMinSplit (subtourSlack edgeValue)
open scoped Classical
noncomputable section

variable {n k : ℕ} {L : Type} (t : Tree (Fin n) k)

def root := tag t .center
def par (z : Fin n) := tag t (parent (owner t) ((tag t).symm z))

lemma par_tag (v : Vertex k (Leaf t)) :
    par t (tag t v) = tag t (parent (owner t) v) := by
  rw [par,Equiv.symm_apply_apply]

lemma to_root (z : Fin n) : par t (par t (par t (par t z))) = root t := by
  obtain ⟨v,rfl⟩ := (tag t).surjective z
  simp only [par_tag,root]
  cases v with
  | leaf u => cases he : owner t u <;> simp [parent,he]
  | _ => rfl

lemma par_ne (z : Fin n) (hz : z ≠ root t) : z ≠ par t z := by
  intro he
  have ht := to_root t z
  simp only [← he] at ht
  contradiction

lemma no_swap (z y : Fin n) (hz : z ≠ root t) (hy : z = par t y) (he : par t z = y) :
    False := by
  have ht := to_root t z
  rw [he,← hy,he,← hy] at ht
  exact hz ht

def edges : Finset (Sym2 (Fin n)) := (univ.erase (root t)).image fun z => s(z,par t z)
def graph : SimpleGraph (Fin n) := fromEdgeSet (↑(edges t) : Set _)

lemma edge_set : (graph t).edgeSet = (↑(edges t) : Set _) := by
  rw [graph,edgeSet_fromEdgeSet]
  ext e
  refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
  obtain ⟨z,hz,rfl⟩ := mem_image.mp h
  exact fun hd => par_ne t z (mem_erase.mp hz).1 (Sym2.mk_isDiag_iff.mp hd)

lemma adj (z : Fin n) (hz : z ≠ root t) : (graph t).Adj z (par t z) := by
  rw [graph,fromEdgeSet_adj]
  exact ⟨mem_image.mpr ⟨z,mem_erase.mpr ⟨hz,mem_univ _⟩,rfl⟩,par_ne t z hz⟩

lemma reach (z : Fin n) : (graph t).Reachable (par t z) z := by
  by_cases hz : z = root t
  · rw [hz,root,par_tag]
    exact .refl _
  · exact (adj t z hz).symm.reachable

theorem is_tree : (graph t).IsTree := by
  have hc : (graph t).Connected := by
    apply (connected_iff_exists_forall_reachable _).mpr
    refine ⟨root t,fun z => ?_⟩
    rw [← to_root t z]
    exact (reach t _).trans ((reach t _).trans ((reach t _).trans (reach t z)))
  apply isTree_iff_connected_and_card.mpr
  refine ⟨hc,le_antisymm ?_ hc.card_vert_le_card_edgeSet_add_one⟩
  rw [edge_set,Finset.coe_sort_coe,Nat.card_eq_finsetCard]
  have hle : (edges t).card ≤ (univ.erase (root t)).card := card_image_le
  have hc' := card_erase_add_one (mem_univ (root t))
  simpa using (show (edges t).card + 1 ≤ (univ : Finset (Fin n)).card by omega)

def tree : Lemmata.SpanningTreeMinSplit.Tree n := ⟨graph t,is_tree t⟩

/-- The sum over actual unordered pairs, diagonal pairs included. -/
theorem internal (S : Finset (Fin n)) :
    (∑ e ∈ S.sym2, edgeValue (tree t) e) =
      ∑ z ∈ univ.erase (root t), bit (z ∈ S ∧ par t z ∈ S) := by
  have hbit : ∀ z, bit (z ∈ S ∧ par t z ∈ S) =
      if z ∈ S ∧ par t z ∈ S then (1:ℝ) else 0 := by
    intro z
    by_cases h : z ∈ S ∧ par t z ∈ S <;> simp [bit,h]
  simp only [edgeValue,Lemmata.ExtendedFormulations.graphIncidence,tree,edge_set,hbit]
  rw [sum_boole,sum_boole]
  congr 1
  symm
  apply card_bij (fun z _ => s(z,par t z))
  · intro z hz
    obtain ⟨hz,hm⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mk_mem_sym2_iff.mpr hm,mem_image.mpr ⟨z,hz,rfl⟩⟩
  · intro z hz y _ he
    rcases Sym2.eq_iff.mp he with h | h
    · exact h.1
    · exact (no_swap t z y (mem_erase.mp (mem_filter.mp hz).1).1 h.1 h.2).elim
  · intro e he
    obtain ⟨hm,he⟩ := mem_filter.mp he
    obtain ⟨z,hz,rfl⟩ := mem_image.mp he
    exact ⟨z,mem_filter.mpr ⟨hz,mk_mem_sym2_iff.mp hm⟩,rfl⟩

abbrev Child (k : ℕ) (L : Type) := (Fin k ⊕ Fin k) ⊕ (Fin k ⊕ L)

def slot : Option (Child k L) ≃ Vertex k L where
  toFun
    | none => .center
    | some (.inl (.inl i)) => .y i
    | some (.inl (.inr i)) => .x i
    | some (.inr (.inl i)) => .endpoint i
    | some (.inr (.inr z)) => .leaf z
  invFun
    | .center => none
    | .y i => some (.inl (.inl i))
    | .x i => some (.inl (.inr i))
    | .endpoint i => some (.inr (.inl i))
    | .leaf z => some (.inr (.inr z))
  left_inv := by rintro (_ | ((_ | _) | (_ | _))) <;> rfl
  right_inv := by intro v; cases v <;> rfl

lemma totals (f : Fin n → ℝ) :
    (∑ z, f z) = f (root t) + byChild (fun v => f (tag t v)) := by
  rw [← Equiv.sum_comp (slot.trans (tag t)) f,Fintype.sum_option]
  simp only [Fintype.sum_sum_type,Equiv.trans_apply,slot,Equiv.coe_fn_mk,byChild,
    root,sum_add_distrib]
  ring

lemma children (f : Fin n → ℝ) :
    (∑ z ∈ univ.erase (root t), f z) = byChild (fun v => f (tag t v)) := by
  apply add_left_cancel (a := f (root t))
  rw [add_sum_erase _ _ (mem_univ _),totals]

theorem actual_slack (S : Finset (Fin n)) :
    subtourSlack (tree t) S = entry t S := by
  have hv : (S.card:ℝ) = ∑ z : Fin n, bit (z ∈ S) := by
    have he : ∀ z : Fin n, bit (z ∈ S) = if z ∈ S then (1:ℝ) else 0 := by
      intro z
      by_cases hz : z ∈ S <;> simp [bit,hz]
    simp_rw [he]
    rw [sum_boole,filter_mem_eq_inter,univ_inter]
  rw [subtourSlack,hv,totals,internal,children]
  simp only [par_tag]
  rfl

end
end BranchingGraph

end Lemmata.SpanningTreeXcLowerBound

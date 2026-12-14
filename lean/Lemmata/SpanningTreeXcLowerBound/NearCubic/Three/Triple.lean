module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Weight

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Only the coarser list is tested against triples containing an
arbitrary edge. For the finer list, all three positions must lie
in one closed neighborhood. -/
namespace ThreeLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer FiveLog
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

variable {k t : ℕ} {w : Draw (Role k t) F}
  {L M : Family V} {p q : Pos k t} {P θ : ℝ}

def endpoint (w : Draw (Role k t) F) (i : Fin k) := value w (ep t i)
def special (L : Family V) (i : Fin k) (j : Fin t) (w : Draw (Role k t) F) :=
  Hit L 2 (pair i j) w

def core (w : Draw (Role k t) F) := block univ w
def label (w : Draw (Role k t) F) (p : Pos k t) := value w (mid p)
def lab (w : Draw (Role k t) F) (J : Finset (Pos k t)) := J.image (label w)
def positions3 (q : Pos k t) (z : Role k t) := insert z ((ends q).image mid)
def blocked [NeZero k] (L : Family V) (w : Draw (Role k t) F) :=
  ∃ q ∈ edges k t, ∃ z, Hit L 3 (positions3 q z) w

lemma block_positions3 (q : Pos k t) (z : Role k t) (w : Draw (Role k t) F) :
    block (positions3 q z) w = insert (value w z) (lab w (ends q)) := by
  simp [block,positions3,lab,image_image,Function.comp_def]
  rfl

lemma positions3_small (q : Pos k t) (z : Role k t) : (positions3 q z).card ≤ 3 := by
  refine (card_insert_le _ _).trans ?_
  have hh := card_image_le (s := ends q) (f := mid)
  have hq : (ends q).card ≤ 2 := by
    refine (card_insert_le _ _).trans ?_
    simp
  omega

omit [DecidableEq V] in
lemma lab_inj (hw : Function.Injective (value w)) : Function.Injective (label w) :=
  hw.comp Sum.inl_injective

lemma lab_size (hw : Function.Injective (value w)) (J : Finset (Pos k t)) :
    (lab w J).card = J.card := card_image_of_injective _ (lab_inj hw)

lemma lab_mem (hw : Function.Injective (value w)) (J : Finset (Pos k t)) (q : Pos k t) :
    label w q ∈ lab w J ↔ q ∈ J := by
  simp [lab, (lab_inj hw).eq_iff]

lemma lab_sub (w : Draw (Role k t) F) (J : Finset (Pos k t)) : lab w J ⊆ core w := by
  intro z hz
  obtain ⟨p,_,rfl⟩ := mem_image.mp hz
  exact mem_image_of_mem _ (mem_univ (mid p))

variable [NeZero k]

def nearby (p : Pos k t) := (inc p).biUnion (fun q => (ends q).image mid)
def bent (M : Family V) (w : Draw (Role k t) F) := ∃ p, Hit M 3 (nearby p) w

lemma nearby_small (p : Pos k t) : (nearby p).card ≤ 6 := by
  refine card_biUnion_le.trans ?_
  have hh (q) (hq : q ∈ inc p) : ((ends q).image mid).card ≤ 2 :=
    card_image_le.trans (ends_card (mem_filter.mp hq).1).le
  refine (sum_le_sum hh).trans ?_
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right 2 (inc_small p)

lemma nearby_contains (w : Draw (Role k t) F) (hq : q ∈ inc p) :
    lab w (ends q) ⊆ block (nearby p) w := by
  intro z hz
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
  exact mem_image_of_mem _ (mem_biUnion.mpr ⟨q,hq,mem_image_of_mem _ hv⟩)

def Brief (L : Family V) (w : Draw (Role k t) F) :=
  ∀ E ∈ L, E ⊆ core w → E.card ≤ 3

structure Regular (L M : Family V) (w : Draw (Role k t) F) : Prop where
  inj : Function.Injective (value w)
  short : Brief L w
  short' : Brief M w
  safe : ¬ blocked L w
  safe' : ¬ bent M w

lemma Regular.edge_eq (h : Regular L M w) (hq : q ∈ edges k t) {D : Finset V}
    (hd : D ∈ L) (hs : D ⊆ core w) (he : lab w (ends q) ⊆ D) : D = lab w (ends q) := by
  have h3 := h.short _ hd hs
  have h2 : (lab w (ends q)).card = 2 := by rw [lab_size h.inj,ends_card hq]
  by_contra hn
  have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨he,Ne.symm hn⟩)
  have hne : ¬ D ⊆ lab w (ends q) := fun hh => hn (Subset.antisymm hh he)
  obtain ⟨z,hz,hout⟩ := not_subset.mp hne
  obtain ⟨u,_,rfl⟩ := mem_image.mp (hs hz)
  have heq : insert (value w u) (lab w (ends q)) = D := by
    refine eq_of_subset_of_card_le (insert_subset hz he) ?_
    rw [card_insert_of_notMem hout,h2]
    exact h3
  apply h.safe
  refine ⟨q,hq,u,D,hd,by omega,?_⟩
  rw [block_positions3,heq]

lemma Regular.fine (h : Regular L M w) (hq : q ∈ inc p) {D : Finset V}
    (hd : D = lab w (ends q)) {v : V} (hv : v ∉ D) (hn : v ∈ block (nearby p) w) :
    Clear (core w) D v M := by
  intro E he hs hde hz
  have h2 : D.card = 2 := by rw [hd,lab_size h.inj,ends_card (mem_filter.mp hq).1]
  have h3 : (insert v D).card = 3 := by rw [card_insert_of_notMem hv,h2]
  have heq := eq_of_subset_of_card_le (insert_subset hz hde) (by rw [h3]; exact h.short' _ he hs)
  apply h.safe'
  refine ⟨p,E,he,?_,?_⟩
  · rw [← heq,h3]
  rw [← heq,hd]
  exact insert_subset hn (nearby_contains w hq)

lemma Regular.coarse (h : Regular L M w) {D : Finset V}
    (hd : D ∈ L) (hs : D ⊆ core w) {i : Fin k} {j : Fin t}
    (hp : label w (x i j.castSucc) ∈ D) (he : ¬special L i j w) :
    label w (x i j.succ) ∉ D ∧ Clear (core w) D (label w (x i j.succ)) L := by
  have ha := x_edge i j.castSucc
  have hb : lab w (ends (x i j.castSucc)) = block (pair i j) w := by
    simp [lab,ends,block,pair,label]
  have hh : Clear (core w) D (label w (x i j.succ)) L := by
    intro E hE hsub hde hy
    have hm : lab w (ends (x i j.castSucc)) ⊆ E := by
      have hx := hde hp
      simp [lab,ends,insert_subset_iff,hx,hy]
    have heq := h.edge_eq ha hE hsub hm
    apply he
    refine ⟨E,hE,?_,?_⟩
    · rw [heq,lab_size h.inj,ends_card ha]
    · rw [heq,hb]
  exact ⟨hh D hd hs (Subset.refl _),hh⟩

end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound

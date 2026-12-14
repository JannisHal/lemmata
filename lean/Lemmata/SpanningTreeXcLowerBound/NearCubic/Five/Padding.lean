module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Five.Permutation

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Fill a request on a restricted pool by a larger request on the original pool.
The two small supplementary sets will be common to all rules in one branch. -/
namespace FiveLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

variable {J T : Finset V}
lemma push_inter (p : ↥(perms G)) (U : Finset V) :
    push p U ∩ G = push p (U ∩ G) := by
  conv => lhs; rhs; rw [← push_ground p]
  exact (image_inter _ _ p.val.injective).symm

lemma push_disjoint_inter (p : ↥(perms G)) (h : Disjoint G S) (U : Finset V) :
    push p U ∩ S = U ∩ S := by
  conv => lhs; rhs; rw [← push_fixed p h]
  change U.image p.val ∩ S.image p.val = _
  rw [← image_inter _ _ p.val.injective]
  exact push_fixed p (h.mono_right inter_subset_right)

def move (p : ↥(perms F)) (q : ↥(perms W)) (E : Finset V) :=
  push p (push q E)

lemma move_F (p : ↥(perms F)) (q : ↥(perms W)) (h : Disjoint F W) (E : Finset V) :
    move p q E ∩ F = push p (E ∩ F) := by
  rw [move,push_inter,push_disjoint_inter q h.symm]

lemma move_W (p : ↥(perms F)) (q : ↥(perms W)) (h : Disjoint F W) (E : Finset V) :
    move p q E ∩ W = push q (E ∩ W) := by
  rw [move,push_disjoint_inter p h,push_inter]

lemma move_mul (p p' : ↥(perms F)) (q q' : ↥(perms W)) (h : Disjoint F W)
    (E : Finset V) : move (p*p') (q*q') E = move p q (move p' q' E) := by
  have hh (D : Finset V) : push p' (push q D) = push q (push p' D) := by
    rw [push,push,push,push,image_image,image_image]
    congr 1
    funext x
    simp only [Function.comp_apply]
    by_cases hx : x ∈ F
    · rw [fixed q x (fun hg => disjoint_left.mp h hx hg),
        fixed q (p'.val x) (fun hg => disjoint_left.mp h ((mem_perm p' x).mpr hx) hg)]
    have hn : q.val x ∉ F := by
      by_cases hx' : x ∈ W
      · exact fun hf => disjoint_left.mp h hf ((mem_perm q x).mpr hx')
      rwa [fixed q _ hx']
    rw [fixed p' _ hn,fixed p' _ hx]
  rw [move,push_mul,push_mul,hh,move,move]

lemma arrange (h : Disjoint F W) (hc : C ⊆ F) (hj : J ⊆ F)
    (ht : T ⊆ W) (hs : C.card ≤ (E ∩ F).card)
    (hjc : E.card ≤ J.card) (htc : E.card ≤ T.card) :
    ∃ (p : ↥(perms F)) (q : ↥(perms W)),
      C ⊆ move p q E ∩ F ∧ move p q E ∩ F ⊆ C ∪ J ∧ move p q E ∩ W ⊆ T := by
  have he : (E ∩ F).card ≤ (C ∪ J).card :=
    (card_le_card inter_subset_left).trans (hjc.trans (card_le_card subset_union_right))
  obtain ⟨X,hx,hx',heq⟩ := exists_subsuperset_card_eq subset_union_left hs he
  obtain ⟨Y,hy,hy'⟩ := exists_subset_card_eq
    ((card_le_card (inter_subset_left (s₁ := E) (s₂ := W))).trans htc)
  obtain ⟨p,hp⟩ := permutes inter_subset_right (hx'.trans (union_subset hc hj)) heq.symm
  obtain ⟨q,hq⟩ := permutes inter_subset_right (hy.trans ht) hy'.symm
  refine ⟨p,q,?_⟩
  rw [move_F _ _ h,move_W _ _ h,hp,hq]
  exact ⟨hx,hx',hy⟩

variable [Fintype V]
def auxiliary (F W J T R : Finset V) := R ∪ (J ∪ T) ∪ (F ∪ W)ᶜ

lemma transfer_miss (h : Disjoint F W) (hc : C ⊆ E ∩ F)
    (hj : E ∩ F ⊆ C ∪ J) (ht : E ∩ W ⊆ T) (p : ↥(perms F)) (q : ↥(perms W))
    (B : Family V) (R : Finset V) :
    test (Miss B (auxiliary F W (push p J) (push q T) R) (push p C)) ≤
        test (Miss B R (move p q E)) := by
  apply test_mono
  rintro hm ⟨S,hs,hce,hse⟩
  have hc' := push_mono p hc
  have hj' := push_mono p hj
  have ht' := push_mono q ht
  rw [← move_F p q h] at hc' hj'
  rw [← move_W p q h] at ht'
  rw [push_union] at hj'
  refine hm ⟨S,hs,(hc'.trans inter_subset_left).trans hce,hse.trans ?_⟩
  intro v hv
  rcases mem_union.mp hv with hr|he
  · exact mem_union_left _ (mem_union_left _ (mem_union_left _ hr))
  by_cases hf : v ∈ F
  · rcases mem_union.mp (hj' (mem_inter.mpr ⟨he,hf⟩)) with hc|hj
    · exact mem_union_right _ hc
    exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_union_left _ hj)))
  by_cases hw : v ∈ W
  · exact mem_union_left _ (mem_union_left _ (mem_union_right _
      (mem_union_right _ (ht' (mem_inter.mpr ⟨he,hw⟩)))))
  exact mem_union_left _ (mem_union_right _ (mem_compl.mpr (by simp [hf,hw])))

lemma rotate (h : Disjoint F W) (p' : ↥(perms F)) (q' : ↥(perms W))
    (f : Finset V → ℝ) (E : Finset V) :
    avg (fun p : ↥(perms F) => avg (fun q : ↥(perms W) => f (move p q (move p' q' E)))) =
      avg (fun p : ↥(perms F) => avg (fun q : ↥(perms W) => f (move p q E))) := by
  simp_rw [← move_mul _ _ _ _ h]
  have he (p : ↥(perms F)) := right_avg (fun q : ↥(perms W) => f (move (p*p') q E)) q'
  simp_rw [he]
  exact right_avg (fun p => avg (fun q => f (move p q E))) p'

end
end FiveLog

end Lemmata.SpanningTreeXcLowerBound

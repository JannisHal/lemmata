module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Tree

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Connectivity of a witness with the upper member of its pair optional. -/
namespace ThreeLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer FiveLog
open scoped Classical
noncomputable section
open SimpleGraph
open Lemmata.SpanningTreeMinSplit (subtourSlack edgeValue Tree)
variable {n : ℕ}
variable {k t : ℕ} [NeZero k] {F : Finset (Fin n)} {w : Draw (Role k t) F}
  {o : Fin n → Fin k} {S : Finset (Fin n)} {J : Finset (Pos k t)}

variable {i : Fin k} {h : Fin t}

omit [NeZero k] in
@[simp] lemma c_rest (i : Fin k) (h : Fin t) (j : Fin k) : mid (c t j) ∈ rest i h := by
  simp [rest,mid,c,ep,x]

omit [NeZero k] in
@[simp] lemma x_rest (i : Fin k) (h : Fin t) (j : Fin k) (l : Fin (t+1)) :
    mid (x j l) ∈ rest i h ↔ i = j → h.succ < l := by
  by_cases he : i = j <;> simp [rest,mid,ep,x,he]

omit [NeZero k] in
@[simp] lemma ep_rest (i : Fin k) (h : Fin t) (j : Fin k) :
    ep t j ∈ rest i h ↔ j ≠ i := by
  simp [rest,mid,ep]

omit [NeZero k] in
lemma parent_rest (p : Pos k t) (hp : mid p ∈ rest i h ∨ mid p = mid (x i h.succ)) :
    mid (parent p) ∈ rest i h := by
  rcases p with j | ⟨j,l⟩
  · exact c_rest _ _ _
  · change mid (parent (x j l)) ∈ rest i h
    cases l using Fin.lastCases with
    | last => rw [parent_topX]; exact c_rest _ _ _
    | cast l =>
      rw [parent_x,x_rest]
      intro he
      subst j
      change mid (x i l.castSucc) ∈ rest i h ∨ mid (x i l.castSucc) = _ at hp
      rcases hp with hp | hp
      · exact ((x_rest _ _ _ _).mp hp rfl).trans Fin.castSucc_lt_succ
      · have heq : l.castSucc = h.succ := congrArg Prod.snd (Sum.inr.inj (Sum.inl.inj hp))
        rw [← heq]
        exact Fin.castSucc_lt_succ

lemma sealed (hw : Function.Injective (value w)) (hs : block (rest i h) w ⊆ S)
    (hx : ∀ a, value w a ∈ S → a ∈ rest i h ∨ a = mid (x i h.succ))
    (hz : ∀ z ∈ S, z ∈ F → z ∉ core w → o z ≠ i) :
    subtourSlack (planted hw o).tree S = 0 := by
  have hroot : label w (center k t) ∈ S :=
    hs (mem_image_of_mem _ (c_rest i h 0))
  apply (planted hw o).tight hroot
  intro z h'
  obtain ⟨v,rfl⟩ := (tag hw).surjective z
  rcases v with (p | j) | u
  · change label w p ∈ S at h'
    change (planted hw o).par (label w p) ∈ S
    rw [par_label]
    exact hs (mem_image_of_mem _ (parent_rest p (hx _ h')))
  · change endpoint w j ∈ S at h'
    change (planted hw o).par (endpoint w j) ∈ S
    rw [par_ep]
    have hn : j ≠ i := (ep_rest _ _ _).mp ((hx _ h').resolve_right (by simp [ep,mid]))
    exact hs (mem_image_of_mem _ (show mid (tip t j) ∈ rest i h from
      (x_rest _ _ _ _).mpr fun he => (hn he.symm).elim))
  · change u.val ∈ S at h'
    change (planted hw o).par u.val ∈ S
    rw [par_leaf]
    split
    next hg =>
      have ht := hz u.val h' hg (off_core u)
      exact hs (mem_image_of_mem _ ((ep_rest i h (o u.val)).mpr ht))
    next => exact hroot

end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound

module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Switch

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! A planted tree with an arbitrary number of intermediate positions. -/
namespace ThreeLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer FiveLog
open scoped Classical
noncomputable section
open SimpleGraph
open Lemmata.SpanningTreeMinSplit (subtourSlack edgeValue Tree)
variable {n : ℕ}
variable {k t : ℕ} [NeZero k] {F : Finset (Fin n)} {w : Draw (Role k t) F}
  {o : Fin n → Fin k} {S : Finset (Fin n)} {J : Finset (Pos k t)}

abbrev Leaf (w : Draw (Role k t) F) := {z : Fin n // z ∉ Set.range (value w)}
abbrev Slots (w : Draw (Role k t) F) := Role k t ⊕ Leaf w

def tag (hw : Function.Injective (value w)) : Slots w ≃ Fin n :=
  (Equiv.sumCongr (Equiv.ofInjective _ hw) (Equiv.refl (Leaf w))).trans
    (Equiv.sumCompl (fun z => z ∈ Set.range (value w)))

def up (w : Draw (Role k t) F) (o : Fin n → Fin k) : Slots w → Role k t
  | .inl (.inl p) => mid (parent p)
  | .inl (.inr i) => mid (tip t i)
  | .inr z => if z.val ∈ F then ep t (o z.val) else mid (center k t)

def depth (w : Draw (Role k t) F) : Slots w → ℕ
  | .inl (.inl p) => level p
  | .inl (.inr i) => level (tip t i)+1
  | .inr _ => k+t+4

omit [NeZero k] in
lemma off_core (z : Leaf w) : z.val ∉ core w := by
  intro h
  obtain ⟨p,_,hp⟩ := mem_image.mp h
  exact z.property ⟨p,hp⟩

lemma descent (o : Fin n → Fin k) (v : Slots w) (hn : v ≠ .inl (mid (center k t))) :
    depth w (.inl (up w o v)) < depth w v := by
  rcases v with (p | i) | z
  · exact lower ((in_edges _).mpr (fun h => hn (by rw [h])))
  · exact Nat.lt_succ_self _
  · simp only [up]
    split
    · simp only [depth,level]
      have := (o z.val).isLt
      omega
    · simp [depth,level]

def planted (hw : Function.Injective (value w)) (o : Fin n → Fin k) : Rooted n where
  root := label w (center k t)
  par z := value w (up w o ((tag hw).symm z))
  ht z := depth w ((tag hw).symm z)
  down z hz := by
    have he : ∀ p : Role k t, (tag hw).symm (value w p) = Sum.inl p :=
      fun p => (tag hw).symm_apply_apply (.inl p)
    rw [he]
    exact descent o _ (fun h => hz (by rw [← (tag hw).apply_symm_apply z,h]; rfl))

lemma par_label (hw : Function.Injective (value w)) (o : Fin n → Fin k) (p : Pos k t) :
    (planted hw o).par (label w p) = label w (parent p) := by
  change value w (up w o ((tag hw).symm (tag hw (.inl (mid p))))) = _
  rw [Equiv.symm_apply_apply]
  rfl

lemma par_ep (hw : Function.Injective (value w)) (o : Fin n → Fin k) (i : Fin k) :
    (planted hw o).par (endpoint w i) = label w (tip t i) := by
  change value w (up w o ((tag hw).symm (tag hw (.inl (ep t i))))) = _
  rw [Equiv.symm_apply_apply]
  rfl

lemma par_leaf (hw : Function.Injective (value w)) (o : Fin n → Fin k) (z : Leaf w) :
    (planted hw o).par z.val =
      if z.val ∈ F then endpoint w (o z.val) else label w (center k t) := by
  change value w (up w o ((tag hw).symm (tag hw (.inr z)))) = _
  rw [Equiv.symm_apply_apply,up]
  split <;> rfl

omit [NeZero k] in
lemma totals (hw : Function.Injective (value w)) (f : Fin n → ℝ) :
    (∑ z, f z) = ((∑ p, f (label w p)) + ∑ i, f (endpoint w i)) +
      ∑ z : Leaf w, f z.val := by
  rw [← Equiv.sum_comp (tag hw) f,Fintype.sum_sum_type,Fintype.sum_sum_type]
  rfl

lemma children (hw : Function.Injective (value w)) (o : Fin n → Fin k) (f : Fin n → ℝ) :
    (∑ z ∈ univ.erase (planted hw o).root, f z) =
      ((∑ p ∈ edges k t, f (label w p)) + ∑ i, f (endpoint w i)) +
      ∑ z : Leaf w, f z.val := by
  apply add_left_cancel (a := f (planted hw o).root)
  rw [add_sum_erase _ _ (mem_univ _),totals hw,← add_sum_erase _ _ (mem_univ (center k t))]
  simp only [add_assoc]
  rfl

end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound

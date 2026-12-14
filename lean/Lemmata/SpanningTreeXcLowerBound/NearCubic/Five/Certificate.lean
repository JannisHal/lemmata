module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Five.Risk

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Witness information needed by the actual column. The test for a
failed numerical comparison only uses this information and the core. -/
namespace FiveLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

variable {k r : ℕ} {w : Draw (Role k) F} {o : V → Fin k} {i : Fin k}
    {A M : Fin r → Family V} {D : Fin r → Bank V} {L : Family V} {j : Fin r} {ρ : ℝ}

def ExistsRow (W : Finset V) (B : Family V) (w : Draw (Role k) F) (o : V → Fin k)
    (i : Fin k) :=
  ∃ X ∈ B, block (rest i) w ⊆ X ∧ label w (x i) ∉ X ∧ endpoint w i ∉ X ∧
    ∀ z ∈ X, z ∈ F ∪ W → z ∉ core w → o z ≠ i

structure Good [NeZero k] (W : Finset V) (B : Family V) (D : Bank V) (L : Family V)
    (w : Draw (Role k) F) (o : V → Fin k) : Prop where
  safe : ¬blocked L w
  witness : ∀ i, special L i w → label w (x i) ∈ D.active → ExistsRow W B w o i

variable [Fintype V] {u : Trial V}

lemma contained {z : V} {C P X : Finset V}
    (hx : X ⊆ auxiliary F W u.extraF u.extraW (u.mask ∪ P) ∪ C)
    (hz : z ∈ X) (hf : z ∈ F ∪ W) (hn : z ∉ C) :
    (z ∈ u.mask ∨ z ∈ u.pad) ∨ z ∈ P := by
  have hh := (mem_union.mp (hx hz)).resolve_right hn
  obtain h | h := mem_union.mp ((mem_union.mp hh).resolve_right (notMem_compl.mpr hf))
  · rcases mem_union.mp h with h | h
    · exact .inl (.inl h)
    · exact .inr h
  · exact .inl (.inr h)

lemma certify (hw : Function.Injective (value w)) (ht : Valid (D j) N (F ∪ W) s (4*k-3) K ρ (A j))
    (hs : L ⊆ M j) (he : special L i w) (ha : label w (x i) ∈ (D j).active)
    (hm : u.mask ⊆ ground N w i) (hp : obstruction (label w (x i)) (endpoint w i) u < 1)
    (hb : bad W (A j) (D j) L w i u < 1)
    (ho : ∀ z ∈ F ∪ W, o z = i → ¬ denied D M w i z u) :
    ExistsRow W (A j) w o i := by
  let v := label w (x i)
  let P := (D j).get v u.mask
  simp only [bad,yes he,one_mul,err,ite_eq_left ha] at hb
  have h₁ : endpoint w i ∉ P := by
    intro hz
    exact not_lt.mpr (le_add_of_le_of_nonneg (yes hz).ge (test_nn _)) hb
  have h₂ : ¬Miss (A j) (auxiliary F W u.extraF u.extraW (u.mask ∪ P)) (block (rest i) w) := by
    intro hn
    exact not_lt.mpr (le_add_of_nonneg_of_le (test_nn _) (yes hn).ge) hb
  obtain ⟨U,hu,hc,hU⟩ := not_not.mp h₂
  obtain ⟨hx,hy⟩ := mask_omit hm
  obtain ⟨hx',hy'⟩ := no_ob hp
  refine ⟨U,hu,hc,fun hv => ?_,fun hv => ?_,fun z hz hf hn hz' => ?_⟩
  · have hn : v ∉ block (rest i) w := by
      rw [show v = value w (mid (x i)) from rfl,value_mem hw]; simp [rest]
    have hf : v ∈ F ∪ W := mem_union_left _ (w _).property
    exact ht.get_omit ha u.mask ((contained hU hv hf hn).resolve_left (not_or.mpr ⟨hx,hx'⟩))
  · have hn : endpoint w i ∉ block (rest i) w := by rw [endpoint,value_mem hw]; simp [rest]
    have hf : endpoint w i ∈ F ∪ W := mem_union_left _ (w _).property
    exact h₁ ((contained hU hv hf hn).resolve_left (not_or.mpr ⟨hy,hy'⟩))
  · have hsub : block (rest i) w ⊆ core w := image_mono _ (subset_univ _)
    apply ho z hf hz'
    rcases contained hU hz hf (fun hh => hn (hsub hh)) with h | h
    · exact .inl h
    · exact .inr ⟨j,special_mono hs he,ha,h⟩

variable [NeZero k]

lemma good_cost {R : Fin k → Trial V}
    (hw : Function.Injective (value w)) (ht : Valid (D j) N (F ∪ W) s (4*k-3) K ρ (A j))
    (hs : L ⊆ M j)
    (hm : ∀ i, (R i).mask ⊆ ground N w i)
    (hp : ∀ i, obstruction (label w (x i)) (endpoint w i) (R i) < 1)
    (ho : ∀ z ∈ F ∪ W, ¬ denied D M w (o z) z (R (o z))) :
    test (¬Good W (A j) (D j) L w o) ≤ test (blocked L w) +
      ∑ i, bad W (A j) (D j) L w i (R i) := by
  have hn (i) (_ : i ∈ univ) : 0 ≤ bad W (A j) (D j) L w i (R i) :=
    bad_nn _ _ _ _ _ _ _
  by_cases hh : Good W (A j) (D j) L w o
  · rw [no (not_not.mpr hh)]
    exact add_nonneg (test_nn _) (sum_nonneg hn)
  refine (test_le _).trans (le_of_not_gt ?_)
  intro h
  apply hh
  constructor
  · exact fun h' => not_lt.mpr (le_add_of_le_of_nonneg (yes h').ge (sum_nonneg hn)) h
  intro i he ha
  have hb := (le_add_of_nonneg_of_le (test_nn _) (single_le_sum hn (mem_univ i))).trans_lt h
  exact certify hw ht hs he ha (hm i) (hp i) hb (fun z hz hzo => hzo ▸ ho z hz)

end
end FiveLog

end Lemmata.SpanningTreeXcLowerBound

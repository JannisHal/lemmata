module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Risk

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! The upper member of a protected pair may be either marked or
unmarked in the witness. All higher positions are required. -/
namespace ThreeLog
open Finset Real BranchingDraw BranchingLayer LinearLayer FiveLog
open BranchingSpread hiding trial
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

variable {k t r : ℕ} {w : Draw (Role k t) F} {o : V → Fin k} {i : Fin k} {h : Fin t}
    {A J : Fin r → Family V} {D : Fin r × Bool → Bank V} {L M : Family V}
    {j : Fin r} {b : Bool} {ρ : ℝ}

def ExistsRow (W : Finset V) (B : Family V) (w : Draw (Role k t) F) (o : V → Fin k)
    (i : Fin k) (h : Fin t) :=
  ∃ X ∈ B, block (rest i h) w ⊆ X ∧
    (∀ a, value w a ∈ X → a ∈ rest i h ∨ a = mid (x i h.succ)) ∧
    ∀ z ∈ X, z ∈ F ∪ W → z ∉ core w → o z ≠ i

structure Good [NeZero k] (W : Finset V) (B : Family V) (D : Bank V) (L M : Family V)
    (w : Draw (Role k t) F) (o : V → Fin k) : Prop where
  safe : ¬blocked L w
  fine : ¬bent M w
  witness : ∀ i h, special L i h w → low w i h ∈ D.active → ExistsRow W B w o i h

lemma not_rest_arm {a : Role k t} (ha : a ∉ rest i h) : a ∈ arm t i := by
  by_contra hn
  apply ha
  refine mem_sdiff.mpr ⟨mem_univ _,fun hu => hn ?_⟩
  rcases mem_insert.mp hu with rfl|hu
  · exact mem_insert_self _ _
  obtain ⟨l,_,rfl⟩ := mem_image.mp hu
  exact in_arm _ _

lemma value_mem (hw : Function.Injective (value w)) (a : Role k t) (S : Finset (Role k t)) :
    value w a ∈ block S w ↔ a ∈ S := by simp [block,hw.eq_iff]

variable [Fintype V] {u : Trial V}

lemma certify (hw : Function.Injective (value w))
    (ht : Valid (D (j,b)) N (F ∪ W) s (arity k t) K ρ (A j))
    (hs : L ⊆ J j) (he : special L i h w) (ha : low w i h ∈ (D (j,b)).active)
    (hm : u.mask ⊆ ground N w i)
    (hb : bad W (A j) (D (j,b)) L w i h u < 1)
    (ho : ∀ z ∈ F ∪ W, o z = i → available D J w i z u) :
    ExistsRow W (A j) w o i h := by
  let v := low w i h
  let P := (D (j,b)).get v u.mask
  simp only [bad,yes he,one_mul,err,ite_eq_left ha] at hb
  have hp : touches (arm t i) w u.pad < 1 :=
    lt_of_le_of_lt (le_add_of_nonneg_right (add_nonneg (touches_nn _ _ _) (test_nn _))) hb
  have hh : touches (side i h) w P +
      absence F W (A j) ((D (j,b)).get v) (block (rest i h) w) u < 1 :=
    lt_of_le_of_lt (le_add_of_nonneg_left (touches_nn _ _ _)) hb
  have h₁ : touches (side i h) w P < 1 :=
    lt_of_le_of_lt (le_add_of_nonneg_right (test_nn _)) hh
  have h₂ : ¬Miss (A j) (auxiliary F W u.extraF u.extraW (u.mask ∪ P)) (block (rest i h) w) := by
    intro hn
    exact not_lt.mpr (le_add_of_nonneg_of_le (touches_nn _ _ _) (yes hn).ge) hh
  obtain ⟨U,hu,hc,hU⟩ := not_not.mp h₂
  refine ⟨U,hu,hc,fun a hv => ?_,fun z hz hf hn hz' => ?_⟩
  · by_cases har : a ∈ rest i h
    · exact .inl har
    have hma := not_rest_arm har
    have hn : value w a ∉ block (rest i h) w := by rw [value_mem hw]; exact har
    have hf : value w a ∈ F ∪ W := mem_union_left _ (w _).property
    have hx : value w a ∉ u.mask := fun hz =>
      (mem_sdiff.mp (hm hz)).2 (mem_image_of_mem _ hma)
    have hvp : value w a ∈ P :=
      (contained hU hv hf hn).resolve_left (not_or.mpr ⟨hx,touches_low hp a hma⟩)
    have hpa : a ∈ pair i h := by
      by_contra heq
      exact touches_low h₁ a (mem_sdiff.mpr ⟨hma,heq⟩) hvp
    right
    rcases mem_insert.mp hpa with rfl|hpa
    · exact (ht.get_omit ha u.mask hvp).elim
    exact mem_singleton.mp hpa
  · have hsub : block (rest i h) w ⊆ core w := image_mono _ (subset_univ _)
    obtain ⟨hu',hp',hok⟩ := ho z hf hz'
    have hv : z ∈ P := (contained hU hz hf (fun h => hn (hsub h))).resolve_left
      (not_or.mpr ⟨hu',hp'⟩)
    exact hok h ⟨(j,b),of_special hs he,ha,hv⟩

variable [NeZero k]

lemma good_cost {R : Fin k → Trial V}
    (hw : Function.Injective (value w))
    (ht : Valid (D (j,b)) N (F ∪ W) s (arity k t) K ρ (A j))
    (hs : L ⊆ J j)
    (hm : ∀ i, (R i).mask ⊆ ground N w i)
    (ho : ∀ z ∈ F ∪ W, available D J w (o z) z (R (o z))) :
    test (¬Good W (A j) (D (j,b)) L M w o) ≤
      (test (blocked L w) + test (bent M w)) +
      ∑ i, ∑ h, bad W (A j) (D (j,b)) L w i h (R i) := by
  have hn (i) (_ : i ∈ univ) : 0 ≤ ∑ h, bad W (A j) (D (j,b)) L w i h (R i) :=
    sum_nonneg fun _ _ => bad_nn _ _ _ _ _ _ _ _
  by_cases hh : Good W (A j) (D (j,b)) L M w o
  · rw [no (not_not.mpr hh)]
    exact add_nonneg (add_nonneg (test_nn _) (test_nn _)) (sum_nonneg hn)
  refine (test_le _).trans (le_of_not_gt ?_)
  intro he
  have hx := (le_add_of_nonneg_right (sum_nonneg hn)).trans_lt he
  apply hh
  refine ⟨fun h => not_lt.mpr (le_add_of_le_of_nonneg (yes h).ge (test_nn _)) hx,
    fun h => not_lt.mpr (le_add_of_nonneg_of_le (test_nn _) (yes h).ge) hx,?_⟩
  intro i h hh' ha
  have hb := (le_add_of_nonneg_of_le (add_nonneg (test_nn _) (test_nn _))
    (single_le_sum hn (mem_univ i))).trans_lt he
  have hb' := (single_le_sum (f := fun h => bad W (A j) (D (j,b)) L w i h (R i))
    (fun _ _ => bad_nn _ _ _ _ _ _ _ _) (mem_univ h)).trans_lt hb
  exact certify hw ht hs hh' ha (hm i) hb' (fun z hz hzo => hzo ▸ ho z hz)

end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound

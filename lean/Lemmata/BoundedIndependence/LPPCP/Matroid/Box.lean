module

public import Lemmata.BoundedIndependence.LPPCP.Matroid.Polytope

/-! A factor-two relaxation for all nonnegative weights on the explicit
large-alphabet family. Only coordinate bounds and a cardinality inequality
are needed, independently of the weights and the center code. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset
open scoped Classical
namespace LPPCP.Bases
variable {E : Type} [DecidableEq E]

private lemma heaviest (w : E → ℝ) (u : Finset E) (l : ℕ) (hl : l ≤ u.card) :
    ∃ T ⊆ u, T.card = l ∧ ∀ i ∈ T, ∀ j ∈ u, j ∉ T → w j ≤ w i := by
  induction l generalizing u with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp⟩
  | succ l ih =>
    obtain ⟨a,ha,hmax⟩ := exists_max_image u w (card_pos.mp (by omega))
    obtain ⟨T,ht,hc,h⟩ := ih (u.erase a) (by rw [card_erase_of_mem ha]; omega)
    have he : a ∉ T := fun ha' => notMem_erase a u (ht ha')
    refine ⟨insert a T,insert_subset ha (ht.trans (erase_subset _ _)),by rw [card_insert_of_notMem he,hc],?_⟩
    intro i hi j hj hj'
    rcases mem_insert.mp hi with rfl|hi
    · exact hmax j hj
    · exact h i hi j (mem_erase.mpr ⟨fun eq => hj' (mem_insert.mpr (.inl eq)),hj⟩)
        (fun h => hj' (mem_insert_of_mem h))

variable [Fintype E]

/-- Exactly two coordinate inequalities per element and one total-size inequality. -/
def box (E : Type) [Fintype E] (m : ℕ) : Set (E → ℝ) :=
  {z | (∀ e, 0 ≤ z e ∧ z e ≤ 1) ∧ (∑ e, z e) ≤ m}

lemma in_box {m : ℕ} (T : Finset E) (h : T.card ≤ m) : incidence T ∈ box E m := by
  constructor
  · intro e; unfold incidence; split <;> norm_num
  · simpa [incidence] using (show (T.card:ℝ) ≤ m by exact_mod_cast h)

/-- A threshold at the lightest of the `l` heaviest elements bounds a
fractional solution whenever its mass is at most `2*l`. -/
theorem box_bound (w : E → ℝ) (hw : ∀ i, 0 ≤ w i) {l m : ℕ} (hp : 0 < l)
    (hl : l ≤ Fintype.card E) (hm : m ≤ 2*l) :
    ∃ T : Finset E, T.card = l ∧ ∀ z ∈ box E m, (∑ i, w i * z i) ≤ 2*∑ i ∈ T, w i := by
  obtain ⟨T,_,hc,hT⟩ := heaviest w univ l (by simpa using hl)
  obtain ⟨a,ha,ha'⟩ := exists_min_image T w (card_pos.mp (by omega))
  refine ⟨T,hc,?_⟩
  rintro z ⟨hz,hs⟩
  have he (i : E) : w i * z i ≤ w a * z i + (if i ∈ T then w i - w a else 0) := by
    split
    · next hi => nlinarith only [mul_nonneg (sub_nonneg.mpr (ha' i hi)) (sub_nonneg.mpr (hz i).2)]
    · next hi => rw [add_zero]; exact mul_le_mul_of_nonneg_right (hT a ha i (mem_univ i) hi) (hz i).1
  have hu := sum_le_sum (s := univ) (fun i _ => he i)
  rw [sum_add_distrib,← mul_sum,← sum_filter] at hu
  have hf : univ.filter (· ∈ T) = T := by ext; simp
  rw [hf,sum_sub_distrib,sum_const,nsmul_eq_mul,hc] at hu
  have hb : (l:ℝ)*w a ≤ ∑ i ∈ T, w i := by
    simpa [hc] using (sum_le_sum (s := T) (fun i hi => ha' i hi))
  have hmass : (∑ i, z i) ≤ 2*(l:ℝ) := hs.trans (by exact_mod_cast hm)
  linarith only [hu,hb,mul_le_mul_of_nonneg_left hmass (hw a)]

/-- A single common relaxation for both bases and independent sets. The
basis witnessing the bound may depend on the weight vector, but not on `z`. -/
def BoxTwo (M : Matroid E) (m : ℕ) : Prop :=
  (∀ I : Independent M, incidence I.val ∈ box E m) ∧
  ∀ w : E → ℝ, (∀ e, 0 ≤ w e) → ∃ B : Base M, ∀ z ∈ box E m,
    (∑ e, w e * z e) ≤ 2*∑ e ∈ B.val, w e

theorem box_two (M : Matroid E) {m l : ℕ} (hp : 0 < l) (hl : l ≤ Fintype.card E) (hm : m ≤ 2*l)
    (hs : ∀ I : Independent M, I.val.card ≤ m)
    (hf : ∀ T : Finset E, T.card = l → M.Indep (T : Set E)) : BoxTwo M m := by
  refine ⟨fun I => in_box _ (hs I),fun w hw => ?_⟩
  obtain ⟨T,hT,ht⟩ := box_bound w hw hp hl hm
  obtain ⟨B,hB,hsub⟩ := (hf T hT).exists_isBase_superset
  refine ⟨⟨B.toFinset,by simpa using hB⟩,fun z hz => (ht z hz).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact sum_le_sum_of_subset_of_nonneg (fun _ hi => Set.mem_toFinset.mpr (hsub hi)) (fun e _ _ => hw e)

namespace RS.Large

/-- The factor 2 upper bound extends from the `N+1` system for the center
indicators to the `2N+1` box relaxation for *every* nonnegative weighting. -/
theorem all_weights (n : ℕ) : BoxTwo (family n) (rank n) := by
  have hr : rank n = dim n + 2*K n := rfl
  have hk := k_pos n
  refine box_two (l := rank n - K n) _ (by omega) ?_ (by omega) ?_ ?_
  · have h := full (locations n) (shape n) (basis (locations n) (shape n) 0)
    exact (Nat.sub_le _ _).trans (h.ge.trans (card_le_univ _))
  · intro I; exact ((test n I.val).mp I.property).1
  · intro T hT
    exact (packing (locations n) (shape n)).indep_iff.mpr
      ⟨by omega,fun _ => (card_le_card inter_subset_left).trans hT.le⟩

end RS.Large
end LPPCP.Bases

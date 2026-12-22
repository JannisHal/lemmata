module

public import Lemmata.TspBounds.Weighted.Factor

@[expose] public section

namespace Lemmata.TspBounds

/-! Project a union of components to the row ports of one copy.
A used row contributes both active slots, hence different components
cannot claim the same row of the same copy. -/
noncomputable section
namespace TspWeighted
open Finset TspCount TspCount.Road
variable {k n : ℕ} {w : Wiring (k+1) n}

abbrev Region (k n : ℕ) := City (k+1) n → Prop

open scoped Classical in
def flag (y : Clean w) (b : Bool) (f : Region k n) (p : Port (Row (k+1) n)) :=
  rowBits w y.val p && decide (f (contact w b p))

def active (y : Clean w) (b : Bool) (f : Region k n) :=
  univ.filter fun p => flag y b f p

def rows (y : Clean w) (b : Bool) (f : Region k n) :=
  univ.filter fun r => ∃ c, flag y b f (r,c) = true

variable {y : Clean w} {b : Bool} {f : Region k n}

lemma flag_iff (p : Port (Row (k+1) n)) :
    flag y b f p = true ↔ rowBits w y.val p = true ∧ f (contact w b p) := by
  simp [flag]

lemma active_iff (p : Port (Row (k+1) n)) :
    p ∈ active y b f ↔ rowBits w y.val p = true ∧ f (contact w b p) := by
  rw [← flag_iff,active,mem_filter,and_iff_right (mem_univ _)]

lemma rows_iff (r : Row (k+1) n) :
    r ∈ rows y b f ↔ ∃ c, flag y b f (r,c) = true := by simp [rows]

lemma slot_iff (s : Slot (k+1) n) :
    slots w s ∈ active y b f ↔ activity y.val s = true ∧ f (endSlot b s) := by
  rw [active_iff]
  exact and_congr (congrArg (· = true) (at_site w y.val s) |>.to_iff)
    (congrArg f (slot_contact w b s) |>.to_iff)

lemma track_triangle : ∀ x z : Color → Bool, (x 0 ^^ x 1 ^^ x 2) = false →
    (∀ c, x c = true → x (c+1) = true → z c = z (c+1)) →
    (∃ c, (x c && z c) = true) →
    (∀ c, x c = true → z c = true) ∧ (∑ c, (x c && z c).toNat) = 2 := by decide +kernel

lemma wire_stable (h : (input y).Stable (factorEdges y) f) (e)
    (he : 0 < chosen w y.val e) : f ((wires w).src e) ↔ f ((wires w).dst e) :=
  h (.inr e) he

lemma row_trace (h : (input y).Stable (factorEdges y) f) {r} (hr : r ∈ rows y b f) :
    (∀ c, rowBits w y.val (r,c) = true → f (contact w b (r,c))) ∧
      (∑ c, (flag y b f (r,c)).toNat) = 2 := by
  classical
  let x (c) := rowBits w y.val (r,c)
  let z (c) := decide (f (contact w b (r,c)))
  have he (c) (hc : x c = true) (hd : x (c+1) = true) : z c = z (c+1) := by
    have hu : f (contact w b (r,c)) ↔ f (contact w b (r,c+1)) := by
      exact wire_stable h (tri b (r,c)) (show 0 < (x c && x (c+1)).toNat by simp [hc,hd])
    simp [z,hu]
  obtain ⟨ha,hb⟩ := track_triangle x z (y.property r) he ((rows_iff r).mp hr)
  exact ⟨fun c hc => of_decide_eq_true (ha c hc),hb⟩

lemma active_card (h : (input y).Stable (factorEdges y) f) (b) :
    #(active y b f) = 2 * #(rows y b f) := by
  have he (r) : (∑ c, (flag y b f (r,c)).toNat) =
      if r ∈ rows y b f then 2 else 0 := by
    split
    next hr => exact (row_trace h hr).2
    next hr =>
      apply sum_eq_zero
      intro c _
      have hf : flag y b f (r,c) ≠ true := fun hu => hr ((rows_iff r).mpr ⟨c,hu⟩)
      simp [Bool.eq_false_iff.mpr hf]
  rw [active,card_filter,Fintype.sum_prod_type]
  calc
    _ = ∑ r, ∑ c, (flag y b f (r,c)).toNat := by
      refine sum_congr rfl fun r _ => sum_congr rfl fun c _ => ?_
      cases flag y b f (r,c) <;> rfl
    _ = _ := by simp [he,mul_comm]

lemma same_row {g : Region k n} (hg : (input y).Stable (factorEdges y) g)
    {r} (hr : r ∈ rows y b f) (hs : r ∈ rows y b g) : ∃ x, f x ∧ g x := by
  obtain ⟨c,hc⟩ := (rows_iff _).mp hr
  obtain ⟨ha,hb⟩ := (flag_iff _).mp hc
  exact ⟨_,hb,(row_trace hg hs).1 _ ha⟩

end TspWeighted

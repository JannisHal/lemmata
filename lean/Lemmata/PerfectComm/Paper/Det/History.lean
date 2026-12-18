module

public import Lemmata.PerfectComm.Paper.Det.Palette
public import Lemmata.PerfectComm.Paper.Det.Slot

@[expose] public section

/-! A finite array of the 2m public neighborhood unions. The charging
weights depend only on previous entries, even if the whole array is
given. -/
noncomputable section
namespace Lemmata.PerfectComm.Paper.Det
open Finset Classical StabGen
open Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
variable {α : Type} {G : SimpleGraph α} {l : Logbook α} {m i j : ℕ}
  {C : Finset α} {R : α → Finset ℕ} {ν : α → ℝ} {q : ℝ} {x : α}

abbrev History (α : Type) (m : ℕ) := Fin (2*m) → Finset α

def entry (h : History α m) (i : ℕ) : Finset α :=
  if hi : i < 2*m then h ⟨i,hi⟩ else ∅
def extend (h : History α m) (i : ℕ) (C : Finset α) : History α m :=
  fun j => if j.val = i then C else h j
def blocked (G : SimpleGraph α) (h : History α m) (i : ℕ) (x : α) : Finset ℕ :=
  (range i).filter fun j => ∃ v ∈ entry h j, (color G (who m j)).Adj v x
def left (G : SimpleGraph α) (l : Logbook α) (h : History α m) (i : ℕ) (x : α) :=
  colors m (owner l x) i \ blocked G h i x
def weights (G : SimpleGraph α) (ν : α → ℝ) (q : ℝ) (R : α → Finset ℕ)
    (h : History α m) (i : ℕ) : α → ℝ :=
  MergeCheck.balance ν q R (blocked G h i) i

variable {h : History α m}

lemma old (h : History α m) (C : Finset α) (ne : j ≠ i) :
    entry (extend h i C) j = entry h j := by simp [entry,extend,ne]

lemma current (h : History α m) (C : Finset α) (hi : i < 2*m) :
    entry (extend h i C) i = C := by simp [entry,extend,hi]

lemma snapshot (le : j ≤ i) :
    MergeCheck.balance ν q R (blocked G h i) j = weights G ν q R h j := by
  funext x
  have eq : blocked G h i x ∩ range j = blocked G h j x ∩ range j := by
    ext a
    simp only [blocked,mem_inter,mem_filter,mem_range]
    exact ⟨fun ⟨⟨_,p⟩,s⟩ => ⟨⟨s,p⟩,s⟩,fun ⟨⟨_,p⟩,s⟩ => ⟨⟨s.trans_le le,p⟩,s⟩⟩
  simp only [weights,MergeCheck.balance,eq]

lemma unchanged (le : j ≤ i) :
    weights G ν q R (extend h i C) j = weights G ν q R h j := by
  have same : blocked G (extend h i C) j = blocked G h j := by
    funext x
    apply filter_congr
    intro k hk
    rw [old h C ((mem_range.mp hk).trans_le le).ne]
  rw [weights,weights,same]

lemma weights_nn (nz : NN ν) (pq : 0 < q) (G : SimpleGraph α)
    (R : α → Finset ℕ) (h : History α m) (i : ℕ) : NN (weights G ν q R h i) :=
  fun x => mul_nonneg (nz x) (pow_nonneg pq.le _)

lemma left_update [Fintype α] (hi : i < 2*m) :
    (left G l (extend h i C) (i+1) x).card = (left G l h i x).card +
      (if who m i = owner l x ∧ x ∉ shadow (color G (who m i)) univ C then 1 else 0) := by
  have same (a : ℕ) (ne : a ≠ i) :
      a ∈ left G l (extend h i C) (i+1) x ↔ a ∈ left G l h i x := by
    simp [left,blocked,colors,range_add_one,ne,old h C ne]
  have at_i : i ∈ left G l (extend h i C) (i+1) x ↔
      who m i = owner l x ∧ x ∉ shadow (color G (who m i)) univ C := by
    simp [left,blocked,colors,current h C hi]
  have out : i ∉ left G l h i x := by simp [left,colors]
  split
  next yes =>
    have eq : left G l (extend h i C) (i+1) x = insert i (left G l h i x) := by
      ext a
      by_cases ne : a = i
      · simp [ne,at_i.mpr yes]
      · simp only [mem_insert,ne,false_or,same a ne]
    rw [eq,card_insert_of_notMem out]
  next no =>
    have eq : left G l (extend h i C) (i+1) x = left G l h i x := by
      ext a
      by_cases ne : a = i
      · simp only [ne,at_i,no,out]
      · exact same a ne
    rw [eq,add_zero]

end Lemmata.PerfectComm.Paper.Det

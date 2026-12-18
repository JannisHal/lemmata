module

public import Lemmata.PerfectComm.Paper.Branches

@[expose] public section

/-! Follow a single branch with a fixed multicoloring of the entire
sample. A deficient vertex uses its first assigned color of high degree. -/
noncomputable section
namespace Lemmata.PerfectComm.Paper.Sample
open Finset Classical Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Colored
open Lemmata.PerfectComm.Multi
variable {α : Type} {X : Finset α} {G : SimpleGraph α} {w : α → ℝ}
  {m : ℕ} {p : ℝ} {d : α → ℕ} {A C : Palette α m}

def allowed (G : SimpleGraph α) (w : α → ℝ) (p : ℝ) (A C : Palette α m) (x : α) :=
  (choices G w p C x).filter fun i => x ∈ A i

def route (G : SimpleGraph α) (w : α → ℝ) (X : Finset α) (d : α → ℕ)
    (p : ℝ) (A : Palette α m) : Palette α m → List α → Palette α m
  | C, [] => trim G w p C
  | C, x::l =>
    let Y := shortage d X (trim G w p C)
    if p < Weighted.mass w Y then
      if x ∈ Y then
        let I := allowed G w p A C x
        if h : I.Nonempty then route G w X d p A (thin G C (I.min' h) x) l
        else trim G w p C
      else route G w X d p A C l
    else trim G w p C

def Meets (G : SimpleGraph α) (w : α → ℝ) (X : Finset α) (d : α → ℕ) (p : ℝ)
    (U : Palette α m) :=
  (∀ i, U i ⊆ X ∧ Sparse G w (U i) p) ∧ Weighted.mass w (shortage d X U) ≤ p

theorem route_ok (nn : NN w) (l : List α) (sub : ∀ i, C i ⊆ X)
    (stable : ∀ i, G.IsIndepSet (A i : Set α)) (keep : ∀ i, A i ⊆ C i)
    (req : ∀ x ∈ l.toFinset ∩ X, d x ≤ count A x)
    (stop : ¬ unfinished G w X d p C l) :
    Meets G w X d p (route G w X d p A C l) := by
  induction l generalizing C with
  | nil =>
    rw [unfinished,not_lt] at stop
    rw [route]
    exact ⟨fun i => ⟨(filter_subset ..).trans (sub i),low_sparse nn _ _ _⟩,stop⟩
  | cons x l ih =>
    let Y := shortage d X (trim G w p C)
    have rest : ∀ y ∈ l.toFinset ∩ X, d y ≤ count A y := by
      intro y hy
      exact req y (mem_inter.mpr ⟨by simp [(mem_inter.mp hy).1],(mem_inter.mp hy).2⟩)
    rw [route]
    dsimp only
    by_cases heavy : p < Weighted.mass w Y
    · rw [ite_eq_left heavy]
      rw [unfinished] at stop
      change ¬ (p < Weighted.mass w Y ∧ if x ∈ Y then _ else _) at stop
      by_cases xy : x ∈ Y
      · rw [ite_eq_left xy]
        have ne : (allowed G w p A C x).Nonempty := by
          have dx := req x (mem_inter.mpr ⟨by simp,(mem_filter.mp xy).1⟩)
          obtain ⟨i,xi,hi⟩ := assigned_choice xy keep dx
          exact ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hi⟩,xi⟩⟩
        rw [dite_eq_left ne]
        obtain ⟨hi,xi⟩ := mem_filter.mp (min'_mem _ ne)
        exact ih (fun j => (thin_subset ..).trans (sub j)) (assigned_preserved stable keep xi)
          rest (fun h => stop ⟨heavy,by rw [ite_eq_left xy]; exact ⟨_,hi,h⟩⟩)
      · rw [ite_eq_right xy]
        exact ih sub keep rest (fun h => stop ⟨heavy,by rw [ite_eq_right xy]; exact h⟩)
    · rw [ite_eq_right heavy]
      exact ⟨fun i => ⟨(filter_subset ..).trans (sub i),low_sparse nn _ _ _⟩,le_of_not_gt heavy⟩

theorem follow (nn : NN w) (l : List α) (sub : ∀ i, C i ⊆ X)
    (ok : feasible G d X C l.toFinset) (stop : ¬ unfinished G w X d p C l) :
    Enough d G w p m X := by
  obtain ⟨A,stable,keep,req⟩ := ok
  exact ⟨_,route_ok nn l sub stable keep req stop⟩

end Lemmata.PerfectComm.Paper.Sample

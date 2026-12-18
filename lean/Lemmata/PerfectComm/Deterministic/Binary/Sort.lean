module

public import Lemmata.PerfectComm.Deterministic.Binary.Tables

@[expose] public section

/-! Lexicographic comparison of rational tapes and insertion sorting
with duplicate elimination. All tests are derived from first-bit tests. -/

namespace Lemmata.PerfectComm.StabGen.Binary
open StabGen.Time (Small World budget)

variable {I J K : Type} {s : Scope I} {t : Scope J} {w : Scope K} {f : J → I} {g : K → J}
  {α β γ : Type} [Wire α] [Wire β] [Wire γ]
  {x y : I → α} {u : I → β} {v : I → γ}
  {L M : I → List α} {a b d : I → ℕ} {p q : I → Bool}

open StabGen.Time (Tape Bits Fits)
variable {r z : I → ℚ} {A B : I → Tape} {P Q : I → List Tape}

theorem lex_step (x y : Tape) :
    (x = [] ∨ y ≠ [] ∧ (x.head < y.head ∨ x.head = y.head ∧ x.tail ≤ y.tail)) ↔ x ≤ y := by
  cases x with
  | nil => simp [show ([] : Tape) ≤ y from not_lt.mp (List.not_lt_nil y)]
  | cons a x =>
    cases y with
    | nil => simp
    | cons b y =>
      conv_rhs => rw [← not_lt,List.cons_lt_cons_iff]
      rcases lt_trichotomy a b with l|l|l
      · simp [Tape.head,l,l.ne',not_lt.mpr l.le]
      · simp [Tape.head,l]
      · simp [Tape.head,l,l.ne',not_lt.mpr l.le]

theorem Can.lex (h : Can s A) (k : Can s B) : Test s (fun i => A i ≤ B i) := by
  let S := fun i j => decide ((A i).drop ((A i).length-j) ≤ (B i).drop ((A i).length-j))
  suffices hh : Can s (fun i => S i (A i).length) by
    exact hh.test.congr (fun _ => by simp [S])
  apply h.tally.times S ((fixed _ true).congr (fun _ => by simp [S]; exact not_lt.mp (List.not_lt_nil _)))
    (Small.const _ 3) (fun _ _ _ => size_bool _)
  intro J t f r l le num prev
  have n := (h.tally.pull r).subCount num.countSucc
  have L := (h.pull r).drop n
  have M := (k.pull r).drop n
  have last : Test t (fun j => ((A (f j)).drop ((A (f j)).length-(l j+1))).tail ≤
      ((B (f j)).drop ((A (f j)).length-(l j+1))).tail) := by
    apply prev.test.congr
    intro j
    have := le j
    simp only [S,decide_eq_true_eq,List.tail_drop,
      show (A (f j)).length-(l j+1)+1=(A (f j)).length-l j by omega]
  have e := (L.head.qlt M.head).or ((L.head.qeq M.head).and last)
  have out := (L.isNil.or (M.nonempty.and e)).congr (fun _ => lex_step ..)
  apply Can.congr out
  intro j
  unfold S
  exact decide_eq_decide.mpr Iff.rfl

theorem Can.lexLt (h : Can s A) (k : Can s B) : Test s (fun i => A i < B i) :=
  (k.lex h).not.congr (fun _ => not_le)

theorem Can.lexEq (h : Can s A) (k : Can s B) : Test s (fun i => A i = B i) :=
  ((h.lex k).and (k.lex h)).congr (fun _ => le_antisymm_iff.symm)

def put (x : Tape) : List Tape → List Tape
  | [] => [x]
  | y::l => if x < y then x::y::l else if x = y then y::l else y::put x l

theorem put_size (x : Tape) (l : List Tape) :
    size (put x l) ≤ size x + size l + 1 := by
  induction l with
  | nil => exact le_rfl
  | cons y l ih =>
    rw [put]
    split_ifs <;> simp only [size_cons] <;> omega

theorem put_mem (x z : Tape) (l : List Tape) : z ∈ put x l ↔ z = x ∨ z ∈ l := by
  induction l with
  | nil => simp [put]
  | cons y l ih =>
    rw [put]
    split_ifs <;> simp_all only [List.mem_cons] <;> grind

theorem put_sorted (x : Tape) (l : List Tape) (h : l.SortedLT) : (put x l).SortedLT := by
  rw [List.sortedLT_iff_pairwise] at h ⊢
  induction l with
  | nil => simp [put]
  | cons y l ih =>
    obtain ⟨le,t⟩ := List.pairwise_cons.mp h
    rw [put]
    split
    next xy =>
      refine List.pairwise_cons.mpr ⟨?_,List.pairwise_cons.mpr ⟨le,t⟩⟩
      intro z m
      rcases List.mem_cons.mp m with rfl|e
      · exact xy
      · exact xy.trans (le z e)
    next hi =>
      split
      · exact List.pairwise_cons.mpr ⟨le,t⟩
      next ne =>
        refine List.pairwise_cons.mpr ⟨?_,ih t⟩
        intro z m
        rcases (put_mem x z l).mp m with rfl|e
        · exact lt_of_le_of_ne (le_of_not_gt hi) (Ne.symm ne)
        · exact le z e

theorem sort_put (l : List Tape) : l.foldr put [] = Tape.sort l := by
  induction l with
  | nil => simp [Tape.sort]
  | cons x l ih =>
    rw [List.foldr_cons,ih]
    exact (put_sorted x _ (Finset.sortedLT_sort _)).eq_of_mem_iff (Finset.sortedLT_sort _)
      (fun z => by simp [put_mem,Tape.sort])

theorem Can.putTape (h : Can s A) (k : Can s P) :
    Can s (fun i => put (A i) (P i)) := by
  let F (i : I) (y : Tape) (r : List Tape × List Tape) :=
    (y::r.1,if A i < y then A i::y::r.1 else if A i = y then y::r.1 else y::r.2)
  let z := fun i => (([] : List Tape),[A i])
  have eq (i : I) (l : List Tape) : l.foldr (F i) (z i) = (l,put (A i) l) := by
    induction l with
    | nil => rfl
    | cons x l ih => rw [List.foldr_cons,ih,put]
  suffices hh : Can s (fun i => (P i).foldr (F i) (z i)) by
    exact hh.snd.congr (fun i => by rw [eq])
  apply k.foldr ((nil _ _).pair h.single) F
    ((k.bound.add ((h.bound.add k.bound).add (Small.const _ 1))).add (Small.const _ 1))
  · intro i l m
    rw [eq,size_pair]
    have := put_size (A i) l
    have := size_suffix m
    omega
  · intro J t f r x l _ hx prev
    have a := h.pull r
    have tail := hx.cons prev.fst
    exact tail.pair ((a.lexLt hx).ite (a.cons tail)
      ((a.lexEq hx).ite tail (hx.cons prev.snd)))

theorem put_fold_size (l : List Tape) : size (l.foldr put []) ≤ size l := by
  induction l with
  | nil => exact le_rfl
  | cons h t ih =>
    rw [List.foldr_cons,size_cons]
    have := put_size h (t.foldr put [])
    omega

theorem Can.sort (h : Can s P) : Can s (fun i => Tape.sort (P i)) := by
  apply Can.congr _ (fun i => sort_put (P i))
  apply h.foldr (fixed _ []) (fun _ => put) h.bound
  · intro i l m
    exact (put_fold_size l).trans (size_suffix m)
  · intro J t f r x l _ k b
    exact k.putTape b

end Lemmata.PerfectComm.StabGen.Binary

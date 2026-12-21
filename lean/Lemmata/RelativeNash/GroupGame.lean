module

public import Lemmata.RelativeNash.Penalty
public import Lemmata.RelativeNash.Binary

@[expose] public section

/-!
The binary cycle as actual payoff matrices. The definitions include an
independent test for the successor bonus. It never overlaps a local win
when next has no fixed points. Both payoff arrays take own action first.
-/

noncomputable section

namespace Lemmata.RelativeNash.Binary
open Finset Blocks

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]

def row (I : Type) [DecidableEq I] (D : J → J → ℝ) (x y : I × J) : ℝ :=
  if x.1 = y.1 then 1 - D x.2 y.2 else 0

def col (next : I → I) (D : J → J → ℝ) (y x : I × J) : ℝ :=
  (if next y.1 = x.1 then 1 else 0) + (if y.1 = x.1 then D x.2 y.2 else 0)

def WinLose {α : Type} (A B : α → α → ℝ) : Prop :=
  ∀ i j, (A i j = 0 ∨ A i j = 1) ∧ (B j i = 0 ∨ B j i = 1) ∧ A i j + B j i ≤ 1

variable {D : J → J → ℝ} {k : ℕ} {b : ℝ} {next : I → I}
  {p q : I × J → ℝ} {a c : I → ℝ} {u v : I → J → ℝ}

omit [Fintype I] in
lemma win_lose (hD : Threat D k b) (hn : ∀ i, next i ≠ i) :
    WinLose (row I D) (col next D) := by
  rintro ⟨i,x⟩ ⟨j,y⟩
  by_cases he : i = j
  · subst j
    rcases hD.bit x y with h | h <;> norm_num [row, col, h, hn]
  · by_cases hh : next j = i <;> norm_num [row, col, he, Ne.symm he, hh]

omit [DecidableEq I] in
lemma cost_range {p : J → ℝ} (hp : p ∈ distSet J) (hD : Threat D k b) (i j : J) :
    (0 ≤ avg p (D i) ∧ avg p (D i) ≤ 1) ∧
    (0 ≤ avg p (fun x => D x j) ∧ avg p (fun x => D x j) ≤ 1) := by
  have hh (i j) : 0 ≤ D i j ∧ D i j ≤ 1 := by
    rcases hD.bit i j with h | h <;> norm_num [h]
  exact ⟨⟨le_avg_of_le hp (fun _ _ => (hh _ _).1), avg_le_of_le hp (fun _ _ => (hh _ _).2)⟩,
    le_avg_of_le hp (fun _ _ => (hh _ _).1),avg_le_of_le hp (fun _ _ => (hh _ _).2)⟩

lemma row_value (hq : Split q c v) (D : J → J → ℝ) (i : I) (x : J) :
    vals (row I D) q (i,x) = c i * (1 - avg (v i) (D x)) := by
  unfold vals row
  rw [hq.local_eq i (fun j => 1 - D x j)]
  simp only [avg, mul_sub, mul_one, sum_sub_distrib, (hq.inner _).2]

lemma col_value (hp : Split p a u) (next : I → I) (D : J → J → ℝ) (i : I) (y : J) :
    vals (col next D) p (i,y) = a (next i) + a i * avg (u i) (fun x => D x y) := by
  unfold vals col
  have havg (f g : I × J → ℝ) :
      avg p (fun x => f x + g x) = avg p f + avg p g := by
    simp only [avg, mul_add, sum_add_distrib]
  rw [havg, hp.local_eq (next i) (fun _ => 1), hp.local_eq i (fun x => D x y),
    avg_const (hp.inner _), mul_one]

lemma row_mean (hq : Split q c v) (hu : ∀ i, u i ∈ distSet J)
    (D : J → J → ℝ) (i : I) :
    avg (u i) (fun x => vals (row I D) q (i,x)) =
    c i * (1 - avg (u i) (vals D (v i))) := by
  rw [show c i * (1 - avg (u i) (vals D (v i))) =
    c i + (-c i)*avg (u i) (vals D (v i)) by ring, ← avg_affine (hu i)]
  apply congrArg (avg (u i))
  funext x
  rw [row_value hq]
  unfold vals
  ring

lemma col_mean (hp : Split p a u) (hv : ∀ i, v i ∈ distSet J)
    (next : I → I) (D : J → J → ℝ) (i : I) :
    avg (v i) (fun y => vals (col next D) p (i,y)) =
    a (next i) + a i * avg (u i) (vals D (v i)) := by
  rw [avg_swap (u i) (v i) D]
  simp only [col_value hp]
  exact avg_affine (hv _) _ _ _

omit [DecidableEq I] in
lemma budget (hp : Split p a u) (f : I × J → ℝ) (w : I → ℝ) {P Q V t C : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hL : 1 ≤ Fintype.card I * P)
    (hC : 0 ≤ C) (ht : 0 ≤ t) (hbest : ∀ i, f i ≤ Q*V)
    (hw : ∀ i, avg (u i) (fun x => f (i,x)) = Q*w i)
    (he : Q*V - avg p f ≤ t * (C * Q)) :
    (∀ i, 0 ≤ a i/P * (V-w i)) ∧ ∑ i, a i/P * (V-w i) ≤ C*t*Fintype.card I := by
  constructor
  · intro i
    have hu := avg_le_of_le (u := fun x => f (i,x)) (hp.inner i) (fun x _ => hbest (i,x))
    rw [hw] at hu
    exact mul_nonneg (div_nonneg (hp.outer.1 _) hP.le)
      (sub_nonneg.mpr (le_of_mul_le_mul_left hu hQ))
  · apply normalize hP hQ hL hC ht he
    have heq : Q*V = ∑ i, a i * (Q*V) := by rw [← sum_mul, hp.outer.2, one_mul]
    rw [hp.avg_eq, heq, ← sum_sub_distrib, Finset.mul_sum]
    apply sum_le_sum
    intro i _
    rw [hw]
    apply le_of_eq
    field_simp

omit [DecidableEq I] in
lemma extremes [Nonempty I] {a : I → ℝ} (ha : a ∈ distSet I) :
    ∃ P : ℝ, 0 < P ∧ 1 ≤ Fintype.card I * P ∧ (∀ i, a i ≤ P) ∧ ∃ i, a i = P := by
  obtain ⟨i,hi,hu⟩ := heavy ha
  have h : 0 < a i := by
    by_contra! h
    linarith only [hi,mul_nonpos_of_nonneg_of_nonpos
      (Nat.cast_nonneg (α := ℝ) (Fintype.card I)) h]
  exact ⟨a i, h, hi, hu, i, rfl⟩

end Lemmata.RelativeNash.Binary

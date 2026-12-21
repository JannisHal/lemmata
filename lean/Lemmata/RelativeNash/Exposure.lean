module

public import Lemmata.RelativeNash.Helly
public import Lemmata.RelativeNash.SignTail

@[expose] public section

/-!
Expose a prescribed set of columns. Once they are fixed, a single candidate
mixing vector is tested against all remaining columns by a finite counting
argument. The bounds apply to every deterministic choice of the candidate.
-/

noncomputable section

namespace Lemmata.RelativeNash.Exposure
open Finset Real Coloring SignTail Certificate
open scoped Classical

variable {I J X : Type} [Fintype I] [Fintype J] [Fintype X]

def restrict (S : Finset I) (x : I → X) : S → X := fun i => x i

/-- A column test of relative cardinality at most q on the selected rows
has relative cardinality at most q among all columns. -/
theorem cylinder [DecidableEq I] (S : Finset I) (U : Finset (S → X)) (E : Finset (I → X))
    {q : ℝ} (hu : (U.card : ℝ) ≤ q * Fintype.card (S → X))
    (h : ∀ x ∈ E, restrict S x ∈ U) :
    (E.card : ℝ) ≤ q * Fintype.card (I → X) := by
  classical
  let R := {j // j ∉ S}
  let e : (I → X) ≃ (S → X) × (R → X) :=
    Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun _ => X)
  have he : E.card ≤ (U ×ˢ (univ : Finset (R → X))).card :=
    card_le_card_of_injOn e (fun x hx => mem_product.mpr ⟨h x hx, mem_univ _⟩)
      e.injective.injOn
  rw [card_product, card_univ] at he
  rw [Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul, ← mul_assoc]
  exact (Nat.cast_le.mpr he).trans (by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _))

/-- Uniform column bound after arbitrary exposure on T. -/
theorem after_exposure [DecidableEq J] (T : Finset J) (E : Finset (J → X))
    {q : ℝ}
    (h : ∀ y : T → X, ∃ U : Finset X, (U.card : ℝ) ≤ q * Fintype.card X ∧
        ∀ x ∈ E, restrict T x = y → ∀ j ∉ T, x j ∈ U) :
    (E.card : ℝ) ≤ Fintype.card (J → X) * q ^ (Fintype.card J - T.card) := by
  classical
  let R := {j // j ∉ T}
  let e : (J → X) ≃ (T → X) × (R → X) :=
    Equiv.piEquivPiSubtypeProd (fun j => j ∈ T) (fun _ => X)
  have hr : Fintype.card R = Fintype.card J - T.card := by
    rw [Fintype.card_subtype_compl (fun j => j ∈ T), Fintype.card_coe]
  have bound (y : T → X) :
      ((E.filter (fun x => restrict T x = y)).card : ℝ) ≤
        Fintype.card (R → X) * q ^ Fintype.card R := by
    obtain ⟨U,hu,hU⟩ := h y
    have hc : (E.filter (fun x => restrict T x = y)).card ≤
        (Fintype.piFinset (fun _ : R => U)).card := by
      apply card_le_card_of_injOn (fun x => (e x).2)
      · intro x hx
        obtain ⟨hx', he⟩ := mem_filter.mp hx
        exact Fintype.mem_piFinset.mpr fun j => hU x hx' he j j.2
      · intro x hx z hz he
        exact e.injective (Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm) he)
    rw [Fintype.card_piFinset, prod_const, card_univ] at hc
    rw [Fintype.card_fun, Nat.cast_pow]
    refine (Nat.cast_le.mpr hc).trans ?_
    rw [Nat.cast_pow, mul_comm, ← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg U.card) hu _
  have split : E.card = ∑ y, (E.filter fun x => restrict T x = y).card :=
    card_eq_sum_card_fiberwise (f := restrict T) (fun _ _ => mem_univ _)
  rw [split, Nat.cast_sum]
  refine (sum_le_sum (fun y _ => bound y)).trans ?_
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_congr e, Fintype.card_prod,
    Nat.cast_mul, ← hr, mul_assoc]

lemma pass_rate [DecidableEq I] {u : I → ℝ} (hu : u ∈ distSet I)
    {b : ℝ} (hb : 0 ≤ b) (hb' : b < 1) :
    ((univ.filter fun s : I → Bool => dot u s ≤ b).card : ℝ) ≤
      exp (-rate (Fintype.card I) b) * Fintype.card (I → Bool) := by
  have hh := SignTail.weighted_signs hu hb hb'
  have hc := Finset.card_filter_add_card_filter_not (s := univ)
    (fun s : I → Bool => dot u s ≤ b)
  simp only [not_le, card_univ] at hc
  have hc' := congrArg (fun x : ℕ => (x:ℝ)) hc
  simp only [Nat.cast_add, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow,
    Nat.cast_ofNat] at hc' ⊢
  linarith only [hh, hc', mul_le_mul_of_nonneg_right (add_one_le_exp
    (-rate (Fintype.card I) b)) (by positivity : 0 ≤ (2:ℝ)^Fintype.card I)]


section Skew
variable [LinearOrder I]

/-- Column first, so that a row distribution acts on each column by avg. -/
def skew (A : I → I → Bool) (j i : I) : ℝ :=
  if i < j then sign (A j i) else if j < i then -sign (A i j) else 0

omit [Fintype I] in
lemma skew_symm (A : I → I → Bool) (i j : I) : skew A i j = -skew A j i := by
  rcases lt_trichotomy i j with hij | hij | hij
  · simp [skew, hij, hij.not_gt]
  · simp [skew, hij]
  · simp [skew, hij, hij.not_gt]

def edge (S : Finset I) (j i : I) : Prop := i ∈ S ∧ j ∉ S ∧ j < i

/-- Move entries crossing the cut so that columns outside S, restricted
to S, are ordinary independent sign columns of the original array. -/
def shuffle (S : Finset I) (A : I → I → Bool) (j i : I) : Bool :=
  if edge S j i ∨ edge S i j then !(A i j) else A j i

omit [Fintype I] in
lemma undo (S : Finset I) : Function.Involutive (shuffle S) := by
  intro A
  funext j i
  simp only [shuffle, show edge S i j ∨ edge S j i ↔ edge S j i ∨ edge S i j from or_comm]
  split <;> simp

omit [Fintype I] in
lemma outside {S : Finset I} {j : I} (hj : j ∉ S) (i : S) (A : I → I → Bool) :
    skew (shuffle S A) j i = sign (A j i) := by
  have hn : (i : I) ≠ j := by rintro rfl; exact hj i.2
  rcases lt_or_gt_of_ne hn with h | h
  · simp [skew, h, shuffle, edge, hj, h.not_gt]
  · cases hA : A j i <;> simp [skew, h, h.not_gt, shuffle, edge, hj, i.2, sign, hA]

def extend (R : Finset I) (y : R → I → Bool) (j : I) : I → Bool :=
  if h : j ∈ R then y ⟨j,h⟩ else fun _ => false

def cut (S : Finset I) (A : I → I → Bool) (j : I) (i : S) : ℝ := skew A j i

omit [Fintype I] in
lemma inside {S T : Finset I} {A : I → I → Bool} {y : (S ∪ T : Finset I) → I → Bool}
    (hy : restrict (S ∪ T) A = y) :
    (fun j : T => cut S (shuffle S A) j) =
    (fun j : T => cut S (shuffle S (extend (S ∪ T) y)) j) := by
  subst y
  funext j i
  have hs : (i : I) ∈ S ∪ T := mem_union_left _ i.2
  have ht : (j : I) ∈ S ∪ T := mem_union_right _ j.2
  simp only [cut, skew, shuffle, extend, dite_eq_left hs, dite_eq_left ht, restrict]

def failure (S T : Finset I) (b : ℝ) : Finset (I → I → Bool) :=
  univ.filter (fun A => select (fun j : T => cut S A j) b ∈ feasible (cut S A) b)

theorem one_pair (S T : Finset I) {b : ℝ} (hb : 0 ≤ b) (hb' : b < 1) :
    ((failure S T b).card : ℝ) ≤ Fintype.card (I → I → Bool) *
      exp (-rate S.card b) ^ (Fintype.card I - (S ∪ T).card) := by
  let E := univ.filter fun A => shuffle S A ∈ failure S T b
  have hinj : (failure S T b).card ≤ E.card := by
    refine card_le_card_of_injOn (shuffle S) ?_ (undo S).injective.injOn
    intro A h
    exact mem_filter.mpr ⟨mem_univ _, (undo S A).symm ▸ h⟩
  apply (Nat.cast_le.mpr hinj).trans
  apply after_exposure (S ∪ T) E
  intro y
  let p := select (fun j : T => cut S (shuffle S (extend (S ∪ T) y)) j) b
  have ok (A : I → I → Bool) (hA : A ∈ E) (hy : restrict (S ∪ T) A = y) :
      p ∈ feasible (cut S (shuffle S A)) b := by
    have h := (mem_filter.mp (mem_filter.mp hA).2).2
    rw [inside hy] at h
    exact h
  by_cases hp : p ∈ distSet S
  · let U := univ.filter fun x : I → Bool => dot p (restrict S x) ≤ b
    refine ⟨U, ?_, ?_⟩
    · have hbound := pass_rate hp hb hb'
      rw [Fintype.card_coe] at hbound
      exact cylinder S _ U hbound (fun x hx =>
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
    · intro A hA hy j hj
      have hh := (ok A hA hy).2 j
      have hjs : j ∉ S := fun h => hj (mem_union_left _ h)
      simp only [avg, cut, outside hjs] at hh
      exact mem_filter.mpr ⟨mem_univ _, hh⟩
  · refine ⟨∅, by simp only [card_empty, Nat.cast_zero]; positivity, ?_⟩
    exact fun A hA hy => (hp (ok A hA hy).1).elim

end Skew
end Lemmata.RelativeNash.Exposure

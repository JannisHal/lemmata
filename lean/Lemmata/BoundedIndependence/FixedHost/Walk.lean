module

public import Lemmata.BoundedIndependence.FixedHost.Circuit
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-!
Build the symmetric circuit and all its subtour inequalities directly from
a cyclic list. The intermediate vertices in a walk exclude both endpoints.
-/
namespace FixedHost
open Finset
variable {X : Type}

def walk (a : X) (l : List X) (b : X) : List (X × X) :=
  match l with
  | [] => [(a,b)]
  | c :: t => (a,c) :: walk c t b

lemma walk_join (a c b : X) (l t : List X) :
    walk a (l ++ c :: t) b = walk a l c ++ walk c t b := by
  induction l generalizing a with
  | nil => rfl
  | cons d l ih => simp only [List.cons_append,walk,ih]

lemma walk_from (a b : X) (l : List X) :
    (walk a l b).map Prod.fst = a :: l := by
  induction l generalizing a with
  | nil => rfl
  | cons c l ih => simp only [walk,List.map_cons,ih]

lemma walk_to (a b : X) (l : List X) :
    (walk a l b).map Prod.snd = l ++ [b] := by
  induction l generalizing a with
  | nil => rfl
  | cons c l ih => simp only [walk,List.map_cons,ih,List.cons_append]

lemma walk_const (P : X → Prop) (a b : X) (l : List X)
    (h : ∀ x y, (x,y) ∈ walk a l b → (P x ↔ P y)) :
    ∀ x ∈ a :: l, P a ↔ P x := by
  induction l generalizing a with
  | nil => simp
  | cons c l ih =>
    have he := h a c (by simp [walk])
    have he' := ih c (by
      intro x y hm
      exact h x y (by simp [walk,hm]))
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · rfl
    exact he.trans (he' x hx)

def Pricing.extra (P : Pricing X) (x y : X) : ℕ := if P.cheap x y then 0 else 1

def toll (P : Pricing X) (a : X) (l : List X) (b : X) : ℕ :=
  ((walk a l b).map (fun p => P.extra p.1 p.2)).sum

lemma toll_nil (P : Pricing X) (a b : X) : toll P a [] b = P.extra a b := by
  simp [toll,walk]

lemma toll_cons (P : Pricing X) (a c b : X) (l : List X) :
    toll P a (c :: l) b = P.extra a c + toll P c l b := by
  simp [toll,walk]

lemma toll_join (P : Pricing X) (a c b : X) (l t : List X) :
    toll P a (l ++ c :: t) b = toll P a l c + toll P c t b := by
  simp only [toll,walk_join,List.map_append,List.sum_append]

section Count
variable [DecidableEq X] [Fintype X]

def symCount (E : List (X × X)) (x y : X) :=
  E.count (x,y) + E.count (y,x)

omit [Fintype X] in
lemma symCount_symm (E : List (X × X)) (x y : X) :
    symCount E x y = symCount E y x := Nat.add_comm _ _

omit [Fintype X] in
lemma symCount_pos {E : List (X × X)} {x y : X} (h : (x,y) ∈ E) :
    0 < symCount E x y := by
  have := List.count_pos_iff.mpr h
  unfold symCount
  omega

lemma symCount_sum (E : List (X × X)) (x : X) :
    (∑ y, symCount E x y) = (E.map Prod.fst).count x + (E.map Prod.snd).count x := by
  have h : (∑ y, E.count (x,y)) = (E.map Prod.fst).count x ∧
      (∑ y, E.count (y,x)) = (E.map Prod.snd).count x := by
    induction E with
    | nil => simp
    | cons e l ih =>
      rcases e with ⟨u,v⟩
      simp only [List.count_cons,List.map_cons,beq_iff_eq,Prod.mk.injEq,sum_add_distrib,
        ih.1,ih.2]
      by_cases h : u = x <;> by_cases k : v = x <;> simp [h,k]
  simp only [symCount,sum_add_distrib,h.1,h.2]

lemma symCount_cost (P : Pricing X) (E : List (X × X)) :
    (∑ x, ∑ y, (if P.cheap x y then 1 else 2)*symCount E x y) =
      2 * (E.length + (E.map (fun p => P.extra p.1 p.2)).sum) := by
  let f := fun x y => if P.cheap x y then (1:ℕ) else 2
  have he : (∑ x, ∑ y, f x y * E.count (x,y)) =
      E.length + (E.map (fun p => P.extra p.1 p.2)).sum := by
    induction E with
    | nil => simp
    | cons e l ih =>
      rcases e with ⟨u,v⟩
      have hy : ∀ x, (∑ y, f x y * if u = x ∧ v = y then 1 else 0) =
          if u = x then f u v else 0 := by
        intro x
        by_cases hx : u = x <;> simp [hx]
      simp only [List.count_cons,beq_iff_eq,Prod.mk.injEq,Nat.mul_add,sum_add_distrib,
        ih,hy,List.map_cons,List.sum_cons,List.length_cons]
      rw [sum_ite_eq, ite_eq_left (mem_univ _)]
      unfold Pricing.extra f
      split <;> omega
  have hs : (∑ x, ∑ y, f x y * E.count (y,x)) = ∑ x, ∑ y, f x y * E.count (x,y) := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    simp only [f,P.symm y x]
  change (∑ x, ∑ y, f x y*symCount E x y) = _
  simp only [symCount,Nat.mul_add,sum_add_distrib,hs,he,two_mul]

/-- A symmetric sequence with two ends at each vertex and no proper closed
    component obeys every subtour inequality. -/
lemma symCount_cut (E : List (X × X))
    (hfull : ∀ x, (∑ y, symCount E x y) = 2)
    (hcon : ∀ P : X → Prop, (∀ x y, (x,y) ∈ E → (P x ↔ P y)) →
      ∀ a b, P a ↔ P b) (S : Finset X) (hne : S.Nonempty) (ho : ∃ q, q ∉ S) :
    (∑ x ∈ S, ∑ y ∈ S, symCount E x y) + 2 ≤ 2*S.card := by
  have hcross : ∃ x ∈ S, ∃ y ∉ S, 0 < symCount E x y := by
    by_contra hn
    push Not at hn
    have hc := hcon (· ∈ S) (by
      intro x y hm
      have hp := symCount_pos hm
      have hp' := hp
      rw [symCount_symm] at hp'
      constructor
      · intro hx
        by_contra hy
        exact (not_le_of_gt hp) (hn x hx y hy)
      · intro hy
        by_contra hx
        exact (not_le_of_gt hp') (hn y hy x hx))
    obtain ⟨x,hx⟩ := hne
    obtain ⟨y,hy⟩ := ho
    exact hy ((hc x y).mp hx)
  obtain ⟨x,hx,y,hy,hxy⟩ := hcross
  have hlt : (∑ x ∈ S, ∑ y ∈ S, symCount E x y) < S.card * 2 := by
    rw [← sum_const_nat (m := 2) (fun _ _ => rfl)]
    apply sum_lt_sum
    · intro a _
      exact le_trans (sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)) (hfull a).le
    · refine ⟨x,hx,?_⟩
      have h := sum_le_univ_sum_of_nonneg (s := insert y S) (f := symCount E x)
        (fun _ => Nat.zero_le _)
      rw [sum_insert hy,hfull] at h
      omega
  have he : (∑ x ∈ S, ∑ y ∈ S, symCount E x y) = 2 * (∑ x ∈ S, ∑ y ∈ S, E.count (x,y)) := by
    simp only [symCount,sum_add_distrib,two_mul]
    exact congrArg (_ + ·) (sum_comm (f := fun x y => E.count (y,x)))
  omega

/-- A cyclic listing, with no numerical constraints on its prices. -/
structure Listing (a : X) (l : List X) : Prop where
  once : (a :: l).Nodup
  all : ∀ x, x ∈ a :: l
  three : 3 ≤ Fintype.card X

namespace Listing
variable {a : X} {l : List X} (h : Listing a l)
include h

lemma deg (x : X) : (∑ y, symCount (walk a l a) x y) = 2 := by
  rw [symCount_sum,walk_from,walk_to]
  have hm := List.count_pos_iff.mpr (h.all x)
  have he := List.nodup_iff_count_le_one.mp h.once x
  have hs := (List.perm_append_comm (l₁ := [a]) (l₂ := l)).count_eq x
  change (a :: l).count x = _ at hs
  omega

lemma cut (S : Finset X) (hne : S.Nonempty) (ho : ∃ x, x ∉ S) :
    (∑ x ∈ S, ∑ y ∈ S, symCount (walk a l a) x y) + 2 ≤ 2*S.card := by
  refine symCount_cut _ h.deg ?_ S hne ho
  intro P hc x y
  have he := walk_const P a a l hc
  exact (he _ (h.all x)).symm.trans (he _ (h.all y))

lemma outside (S : Finset X) (hc : S.card ≤ 2) : ∃ x, x ∉ S := by
  by_contra hn
  push Not at hn
  have he := eq_univ_of_forall hn
  rw [he,card_univ] at hc
  have := h.three
  omega

lemma noLoop (x : X) : symCount (walk a l a) x x = 0 := by
  have hc := h.cut {x} (singleton_nonempty _) (h.outside _ (by simp))
  simp at hc
  exact hc

lemma simple (x y : X) : symCount (walk a l a) x y ≤ 1 := by
  by_cases hx : x = y
  · rw [hx,h.noLoop]; decide
  have hc := h.cut {x,y} (by simp) (h.outside _ (by simp [hx]))
  simp [hx,h.noLoop,symCount_symm _ y x] at hc
  omega

def circuit (h : Listing a l) : Circuit X where
  w := symCount (walk a l a)
  symm := symCount_symm _
  zero := h.noLoop
  binary := h.simple
  cap x := (h.deg x).le
  cut := h.cut
  full := h.deg

theorem length : (a :: l).length = Fintype.card X := by
  have he : (a :: l).toFinset = univ := eq_univ_of_forall fun x => List.mem_toFinset.mpr (h.all x)
  rw [← List.toFinset_card_of_nodup h.once,he,card_univ]

theorem cost (P : Pricing X) :
    h.circuit.twiceCost P = 2 * (Fintype.card X + toll P a l a) := by
  have he := congrArg List.length (walk_from a a l)
  rw [List.length_map,h.length] at he
  exact (symCount_cost P (walk a l a)).trans (by rw [he]; rfl)

end Listing
end Count
end FixedHost

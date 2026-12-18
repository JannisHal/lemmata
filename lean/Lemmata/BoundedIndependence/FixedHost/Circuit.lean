module

public import Lemmata.BoundedIndependence.FixedHost.Constants
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! A tour is a symmetric, binary, degree-two adjacency matrix with the
    subtour inequalities. Deleting its expensive edges preserves those
    inequalities. We work with the resulting subgraph. -/
namespace FixedHost
open Finset
variable {X : Type} [Fintype X]

structure SubtourFree (X : Type) [Fintype X] where
  w : X → X → ℕ
  symm : ∀ a b, w a b = w b a
  zero : ∀ a, w a a = 0
  binary : ∀ a b, w a b ≤ 1
  cap : ∀ a, (∑ y, w a y) ≤ 2
  cut : ∀ S : Finset X, S.Nonempty → (∃ q, q ∉ S) →
    (∑ x ∈ S, ∑ y ∈ S, w x y) + 2 ≤ 2*S.card

structure Circuit (X : Type) [Fintype X] extends SubtourFree X where
  full : ∀ a, (∑ y, w a y) = 2

structure Pricing (X : Type) where
  cheap : X → X → Bool
  symm : ∀ a b, cheap a b = cheap b a

namespace SubtourFree
variable (G : SubtourFree X)

def deg (x : X) := ∑ y, G.w x y
def loss (x : X) := 2 - G.deg x
def count (x : X) (S : Finset X) := ∑ y ∈ S, G.w x y

lemma loss_add (x : X) : G.loss x + G.deg x = 2 := by
  exact Nat.sub_add_cancel (G.cap x)

lemma deg_le (x : X) : G.deg x ≤ 2 := G.cap x

lemma count_eq_deg {x : X} {S : Finset X}
    (hs : ∀ y, 0 < G.w x y → y ∈ S) : G.count x S = G.deg x := by
  refine sum_subset (subset_univ S) ?_
  intro y _ hno
  by_contra hn
  exact hno (hs y (Nat.pos_of_ne_zero hn))

lemma count_nonzero {x y : X} {S : Finset X} (hm : y ∈ S) (hy : 0 < G.w x y) :
    0 < G.count x S := by
  exact lt_of_lt_of_le hy (single_le_sum (f := G.w x) (fun _ _ => Nat.zero_le _) hm)

lemma no_closed (P : X → Prop) (h1 : ∃ x, P x) (h2 : ∃ x, ¬ P x)
    (hdeg : ∀ x, P x → G.deg x = 2)
    (hcl : ∀ x, P x → ∀ y, 0 < G.w x y → P y) : False := by
  classical
  let S := univ.filter P
  obtain ⟨a,ha⟩ := h1
  obtain ⟨b,hb⟩ := h2
  have hc := G.cut S ⟨a, by simp [S,ha]⟩ ⟨b, by simp [S,hb]⟩
  have he : (∑ x ∈ S, ∑ y ∈ S, G.w x y) = S.card * 2 := by
    refine sum_const_nat ?_
    intro x hx
    have hp := (mem_filter.mp hx).2
    exact (G.count_eq_deg (S := S) (fun y hy =>
        mem_filter.mpr ⟨mem_univ _, hcl x hp y hy⟩)).trans (hdeg x hp)
  omega

lemma induced_cut {I : Type} (a : I ↪ X) (S : Finset I) (hn : S.Nonempty)
    (hout : ∃ x, ∀ i, x ≠ a i) :
    (∑ i ∈ S, ∑ j ∈ S, G.w (a i) (a j)) + 2 ≤ 2*S.card := by
  classical
  obtain ⟨x,hx⟩ := hout
  have hm : x ∉ S.image a := by
    intro h
    obtain ⟨j,_,hj⟩ := mem_image.mp h
    exact hx j hj.symm
  have hc := G.cut (S.image a) (hn.image _) ⟨x,hm⟩
  simpa only [sum_image a.injective.injOn, card_image_of_injective S a.injective] using hc

/-- Twice the number of internal edges counts the two ends of each. -/
lemma double_edges (S : Finset X) : ∃ k : ℕ, (∑ a ∈ S, G.count a S) = 2*k := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert x S hx ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨k + G.count x S, ?_⟩
    rw [sum_insert hx]
    have h : (∑ a ∈ S, G.count a (insert x S)) =
        G.count x S + (∑ a ∈ S, G.count a S) := by
      unfold count
      simp only [sum_insert hx, sum_add_distrib]
      exact congrArg (· + ∑ a ∈ S, ∑ y ∈ S, G.w a y)
        (sum_congr rfl fun a _ => G.symm a x)
    have h' : G.count x (insert x S) = G.count x S := by
      simp [count,sum_insert hx,G.zero]
    rw [h,h',hk]
    omega

end SubtourFree

namespace Circuit
variable (C : Circuit X) (P : Pricing X)

def retain : SubtourFree X where
  w a b := if P.cheap a b then C.w a b else 0
  symm a b := by rw [P.symm, C.symm]
  zero a := by simp [C.zero]
  binary a b := by split; exact C.binary _ _; decide
  cap a := by
    refine le_trans (sum_le_sum ?_) (C.cap a)
    intro b _
    split <;> omega
  cut S hn ho := by
    refine le_trans (Nat.add_le_add_right (sum_le_sum ?_) 2) (C.cut S hn ho)
    intro x _
    refine sum_le_sum ?_
    intro y _
    split <;> omega

/-- The diagonal has no effect, as a circuit has no loops. -/
def twiceCost : ℕ :=
  ∑ x, ∑ y, (if P.cheap x y then 1 else 2)*C.w x y

lemma payment :
    C.twiceCost P = 2*Fintype.card X + ∑ x, (C.retain P).loss x := by
  have hn : (∑ _ : X, (2:ℕ)) = 2*Fintype.card X := by
    rw [sum_const_nat (m := 2) (fun _ _ => rfl), card_univ, Nat.mul_comm]
  unfold twiceCost
  rw [← hn, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro x _
  have h : (∑ y, (if P.cheap x y then 1 else 2)*C.w x y) +
      (C.retain P).deg x = 2*(∑ y, C.w x y) := by
    unfold SubtourFree.deg
    rw [← sum_add_distrib, Finset.mul_sum]
    refine sum_congr rfl ?_
    intro y _
    simp only [retain]
    split <;> omega
  rw [C.full] at h
  have := (C.retain P).loss_add x
  omega

end Circuit
end FixedHost

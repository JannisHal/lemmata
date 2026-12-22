module

public import Lemmata.TspBounds.Common.Road
public import Mathlib.Algebra.Ring.Parity

@[expose] public section

namespace Lemmata.TspBounds

/-! In an even edge multiset, every cut has even weight. -/
noncomputable section
namespace TspCount.Road
open Finset
variable {V E F : Type}
variable (G : Road V E)

open scoped Classical in
def jump (f : V → Prop) (x y : V) := if f x ↔ f y then 0 else 1

variable [Fintype E]

def cross (m : E → ℕ) (f : V → Prop) :=
  ∑ e, m e * jump f (G.src e) (G.dst e)

lemma jump_zero (f : V → Prop) (x y : V) (h : f x ↔ f y) :
    jump f x y = 0 := ite_eq_left h
lemma jump_one (f : V → Prop) (x y : V) (h : ¬ (f x ↔ f y)) :
    jump f x y = 1 := ite_eq_right h

lemma cross_zero {m : E → ℕ} {f : V → Prop} (h : G.Stable m f) : G.cross m f = 0 := by
  apply sum_eq_zero
  intro e _
  by_cases he : 0 < m e
  · rw [jump_zero _ _ _ (h e he),mul_zero]
  · rw [Nat.eq_zero_of_not_pos he,zero_mul]

lemma cross_join [Fintype F] (H : Road V F) (m : E ⊕ F → ℕ) (f : V → Prop) :
    (G.join H).cross m f = G.cross (m ∘ Sum.inl) f + H.cross (m ∘ Sum.inr) f := by
  rw [cross,Fintype.sum_sum_type]
  rfl

variable [DecidableEq V] [Fintype V] {G}

lemma cross_even {m : E → ℕ} (h : ∀ x, Even (G.deg m x)) (f : V → Prop) :
    Even (G.cross m f) := by
  classical
  let g x := if f x then 1 else 0
  have he : Even (∑ x, G.deg m x * g x) :=
    even_iff_two_dvd.mpr (dvd_sum fun x _ => dvd_mul_of_dvd_left
      (even_iff_two_dvd.mp (h x)) _)
  have heq (x y) : g x + g y = jump f x y + 2 * (g x * g y) := by
    by_cases hx : f x <;> by_cases hy : f y <;> simp [g,jump,hx,hy]
  rw [deg_test] at he
  have ht : ∑ e, m e * (g (G.src e) + g (G.dst e)) =
      G.cross m f + 2 * ∑ e, m e * (g (G.src e) * g (G.dst e)) := by
    rw [cross,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    rw [heq]
    ring
  rw [ht,Nat.even_iff] at he
  rw [Nat.even_iff]
  omega

lemma no_single {m : E → ℕ} (h : ∀ x, Even (G.deg m x)) (f : V → Prop)
    (e : E) (he : m e = 1) (ha : ∀ a, a ≠ e → 0 < m a → (f (G.src a) ↔ f (G.dst a))) :
    f (G.src e) ↔ f (G.dst e) := by
  by_contra hn
  have ht := cross_even h f
  rw [cross,sum_eq_single e] at ht
  · simp [he,jump_one _ _ _ hn] at ht
  · intro a _ hne
    by_cases hp : 0 < m a
    · simp [jump_zero _ _ _ (ha a hne hp)]
    · simp [Nat.eq_zero_of_not_pos hp]
  · simp

end TspCount.Road

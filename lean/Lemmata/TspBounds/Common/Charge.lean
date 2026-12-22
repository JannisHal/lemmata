module

public import Lemmata.TspBounds.Common.Components
public import Mathlib.Algebra.Ring.Parity

@[expose] public section

namespace Lemmata.TspBounds

/-! Lower bound for an expanded tour on a subcubic road. An uncovered
city costs one, every disjoint closed region carrying an odd edge costs
two, and the global tree charge refunds two. -/
noncomputable section
namespace TspCount.Road
open Finset
variable {V E J : Type} [DecidableEq V] [Fintype E] {G : Road V E}
variable {m p : E → ℕ}

def oddPart (m : E → ℕ) (e : E) := m e % 2

omit [Fintype E] in
lemma oddPart_le (m : E → ℕ) (e : E) : oddPart m e ≤ 1 := by unfold oddPart; omega

lemma split_deg (G : Road V E) (m : E → ℕ) (x : V) :
    G.deg m x = G.deg (oddPart m) x + 2 * G.deg (fun e => m e / 2) x := by
  rw [deg,deg,deg,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  rw [← mul_assoc,← add_mul]
  exact congrArg (· * G.inc e x) (Nat.mod_add_div (m e) 2).symm

lemma Spanning.odd_even (h : G.Spanning m) (x : V) : Even (G.deg (oddPart m) x) := by
  have he := h.even x
  rw [G.split_deg m x,Nat.even_iff] at he
  rw [Nat.even_iff]
  omega

def hole (G : Road V E) (p : E → ℕ) (x : V) := if G.deg p x = 0 then 1 else 0

def paid (G : Road V E) (p : E → ℕ) (f : V → Prop) := ∃ x, f x ∧ 0 < G.deg p x

open scoped Classical in
def credit (G : Road V E) (p : E → ℕ) (f : V → Prop) := if G.paid p f then 2 else 0

lemma credit_eq {f : V → Prop} (hp : G.paid p f) : G.credit p f = 2 := ite_eq_left hp

lemma singleton_stable {x : V} (hx : G.deg p x = 0) : G.Stable p (· = x) := by
  intro e he
  exact iff_of_false (fun h => by have := G.deg_at p e x (.inl h); omega)
    (fun h => by have := G.deg_at p e x (.inr h); omega)

variable [Fintype V] [Nonempty V] [Fintype J]

lemma Spanning.part_bound (h : G.Spanning m) :
    #(univ.image (G.part (oddPart m))) ≤ (∑ e, m e / 2) + 1 := by
  refine colour_bound (G := G) _ (fun e => m e / 2) ?_
  intro f hf
  apply h.linked (f ∘ G.part (oddPart m))
  intro e he
  by_cases hq : 0 < m e / 2
  · exact hf e hq
  have hp : 0 < oddPart m e := by unfold oddPart; omega
  simp only [Function.comp_apply,part_edge (G := G) e hp]

omit [Nonempty V] in
lemma tickets (A : J → V → Prop) (hA : ∀ j, G.Stable p (A j))
    (hdis : ∀ j k x, A j x → A k x → j = k) :
    2 * (∑ v, G.hole p v) + (∑ j, G.credit p (A j)) ≤ 2 * #(univ.image (G.part p)) := by
  classical
  let H := univ.filter (fun v => G.deg p v = 0)
  let B := univ.filter (fun j => G.paid p (A j))
  have he (j : ↥B) : ∃ v, A j.val v ∧ 0 < G.deg p v := (mem_filter.mp j.property).2
  choose t ht hp using he
  let f : (↥H ⊕ ↥B) → V := Sum.elim Subtype.val t
  have hv (x : ↥H) : G.deg p x.val = 0 := (mem_filter.mp x.property).2
  have hx (x : ↥H) (y : V) (eq : G.part p x.val = G.part p y) : y = x.val :=
    (part_eq.mp eq _ (singleton_stable (hv x))).mp rfl
  have hno (x : ↥H) (j : ↥B) (eq : G.part p x.val = G.part p (t j)) : False := by
    have := hp j
    rw [hx x _ eq,hv] at this
    omega
  have hi : Function.Injective (G.part p ∘ f) := by
    rintro (x|j) (y|k) eq
    · exact congrArg Sum.inl (Subtype.ext (hx x y.val eq).symm)
    · exact (hno x k eq).elim
    · exact (hno y j eq.symm).elim
    · exact congrArg Sum.inr (Subtype.ext (hdis j.val k.val (t k)
        ((part_eq.mp eq _ (hA j.val)).mp (ht j)) (ht k)))
  have hb : (univ.image (G.part p ∘ f)) ⊆ univ.image (G.part p) := by
    intro a ha
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    exact mem_image_of_mem _ (mem_univ (f x))
  have h := card_le_card hb
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_sum,Fintype.card_coe,
    Fintype.card_coe] at h
  have hh : ∑ v, G.hole p v = H.card := by simp [hole,H]
  have hc : ∑ j, G.credit p (A j) = B.card * 2 := by
    simp [credit,B,← sum_filter]
  omega

theorem Spanning.charge (h : G.Spanning m) (h3 : ∀ v, G.deg (fun _ => 1) v ≤ 3)
    (A : J → V → Prop) (hA : ∀ j, G.Stable (oddPart m) (A j))
    (hdis : ∀ j k x, A j x → A k x → j = k) :
    Fintype.card V + (∑ v, G.hole (oddPart m) v) + (∑ j, G.credit (oddPart m) (A j))
      ≤ (∑ e, m e) + 2 := by
  have hdeg (x : V) : G.deg (oddPart m) x + 2 * G.hole (oddPart m) x = 2 := by
    have hle := (G.deg_mono (n := fun _ => 1) (oddPart_le m) x).trans (h3 x)
    have he := h.odd_even x
    rw [Nat.even_iff] at he
    unfold hole
    split <;> omega
  have hsum := sum_congr (s₁ := univ) rfl (fun x _ => hdeg x)
  rw [sum_add_distrib,sum_deg,← mul_sum,sum_const,card_univ,smul_eq_mul] at hsum
  have hs : ∑ e, m e = (∑ e, oddPart m e) + 2 * (∑ e, m e / 2) := by
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun e _ => (Nat.mod_add_div (m e) 2).symm
  have := tickets A hA hdis
  have := h.part_bound
  omega

end TspCount.Road

module

public import Lemmata.BoundedIndependence.LPPCP.Frontier.Models

/-! Necessity. An arbitrary constant-query dictionary can be guessed and
checked by a common existential circuit with one gate trace per predicate.
The cover consists exactly of simultaneous evaluations on one assignment. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset
open scoped Classical
namespace LPPCP.Frontier
open Near
variable {X Y : Type} {n p q K b : ℕ} {S : X → Y → ℝ} {fixed : Bool} {g : ℝ}
namespace Dictionary
abbrev Var (n p K : ℕ) := Fin n ⊕ Fin p × Fin K

def route (j : Fin p) : Gates.Addr 0 n K → Var n p K
  | .inl a => Fin.elim0 a
  | .inr (.inl a) => .inl a
  | .inr (.inr i) => .inr (j,i)

variable (C : Fin p → Circuit 0 n K)

def check (j : Fin p) (i : Fin K) : Row (Var n p K) :=
  let r := Gates.row (C j) (.inl (some i))
  ⟨route j ∘ r.addr,r.ok⟩

def cover : Cover p where
  X := Var n p K
  E := Fin p × Fin K
  pin j := .inr (j,(C j).out)
  row e := check C e.1 e.2

lemma checked (x : Var n p K → Bool) (j : Fin p) (i : Fin K) :
    (check C j i).eval x = true ↔
    (C j).fail (zeroWord 0) (x ∘ Sum.inl) (fun k => x (.inr (j,k))) (some i) = false := by
  have he : x ∘ route j = Gates.pack (zeroWord 0) (x ∘ Sum.inl) (fun k => x (.inr (j,k))) := by
    funext a; rcases a with a|_|_ <;> try rfl
    exact Fin.elim0 a
  change (Gates.row (C j) (.inl (some i))).eval (x ∘ route j) = true ↔ _
  rw [he,Gates.test_iff]

lemma image (D : Mixture X n p q) (hc : ∀ j z w, (C j).reject z w = (D.test j).reject z w) (v : Cube p) :
    (cover C).accepts v ↔ ∃ w, D.result w = v := by
  have out (w) (j) : D.result w j = (C j).trace (zeroWord 0) w (C j).out := by
    simp [Mixture.result,← hc,Circuit.reject]
  constructor
  · rintro ⟨x,hx,rfl⟩; refine ⟨x ∘ Sum.inl,?_⟩
    funext j; rw [out]
    have he := (C j).trace_unique (zeroWord 0) (x ∘ Sum.inl) (fun i => x (.inr (j,i)))
      (fun i => (checked C x j i).mp (hx (j,i)))
    rw [← he]; rfl
  · rintro ⟨w,rfl⟩
    let x : Var n p K → Bool := Sum.elim w (fun e => (C e.1).trace (zeroWord 0) w e.2)
    refine ⟨x,?_,funext fun j => (out w j).symm⟩
    rintro ⟨j,i⟩; apply (checked C x j i).mpr
    change (C j).fail (zeroWord 0) w ((C j).trace (zeroWord 0) w) (some i) = false
    rw [Circuit.fail,Circuit.trace,Bool.xor_self]
end Dictionary

/-- `K` depends only on the arity, not the matrix, the host or the dimension. -/
theorem necessary (hq : 0 < q) : ∃ K : ℕ, ∀ {X Y : Type} {S : X → Y → ℝ} {fixed scalar b g},
    LocalCosts S fixed scalar q b g → Features S fixed scalar (b+b*K) g := by
  obtain ⟨k,hk⟩ := Compiler.compile hq
  refine ⟨k,?_⟩
  rintro X Y S fixed scalar b g ⟨n,p,D,E,hn,hp,hf,hs,hr⟩
  choose C hc using fun j => hk (D.test j)
  have he := Dictionary.image C D hc
  refine ⟨p,Dictionary.cover C,D.form,D.result ∘ E,?_,?_,fun y => (he _).mpr ⟨E y,rfl⟩,?_,?_⟩
  · change p ≤ _ ∧ Fintype.card (Dictionary.Var n p k) ≤ _ ∧ Fintype.card (Fin p × Fin k) ≤ _
    simp only [Dictionary.Var,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    have := Nat.mul_le_mul_right k hp; omega
  · intro ht x y; funext j; simp [Mixture.form,hf ht x y]
  · intro x v hv; obtain ⟨w,rfl⟩ := (he _).mp hv
    rw [D.identity]; exact hs _ _
  · simp only [Function.comp_apply,D.identity]; exact hr.weaken (by omega)
end LPPCP.Frontier

module

public import Lemmata.BoundedIndependence.LPPCP.Applications.Patterns

/-! From three-query tests to Max-3-SAT. All eight words are present even
if the addresses repeat. The two versions use tautologies or binary weights. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset
open scoped Classical
namespace LPPCP.Conflict

structure Clause (V : Type) where
  addr : Fin 3 → V
  forbidden : Cube 3

def Clause.sat {V : Type} (C : Clause V) (w : V → Bool) : Prop :=
  ∃ i, w (C.addr i) ≠ C.forbidden i

namespace Host
variable {X J V : Type} [Fintype J] (D : Host X J V)

def clause (a : Vertex J) : Clause V := ⟨D.addr a.1,a.2⟩

def formula (x : X) (a : Vertex J) : Clause V :=
  if D.fail x a.1 a.2 then D.clause a else ⟨fun _ => D.addr a.1 0,![false,true,true]⟩

def weight (x : X) (a : Vertex J) := val (D.fail x a.1 a.2)

def sat (x : X) (w : V → Bool) : ℝ := ∑ a, if (D.formula x a).sat w then (1:ℝ) else 0

def weighted (x : X) (w : V → Bool) : ℝ := ∑ a, if (D.clause a).sat w then D.weight x a else 0

omit [Fintype J] in
lemma sat_iff (a : Vertex J) (w : V → Bool) : (D.clause a).sat w ↔ D.view w a.1 ≠ a.2 := by
  simp [Clause.sat,clause,view,funext_iff]

omit [Fintype J] in
lemma term (a : Vertex J) (x : X) (w : V → Bool) :
    (if (D.formula x a).sat w then (1:ℝ) else 0) =
      1 - (if D.view w a.1 = a.2 then D.weight x a else 0) ∧
    (if (D.clause a).sat w then D.weight x a else 0) =
      D.weight x a - (if D.view w a.1 = a.2 then D.weight x a else 0) := by
  have ht : (Clause.mk (fun _ => D.addr a.1 0) ![false,true,true]).sat w := by
    cases h : w (D.addr a.1 0)
    · exact ⟨1,by simp [h]⟩
    · exact ⟨0,by simp [h]⟩
  cases he : D.fail x a.1 a.2 <;> by_cases hw : D.view w a.1 = a.2 <;>
    simp [formula,weight,he,ht,D.sat_iff,val,hw]

variable [Nonempty J]
lemma values (x : X) (w : V → Bool) : D.sat x w = (Fintype.card J:ℝ)*(8-D.bad x w) ∧
    D.weighted x w = (∑ a, D.weight x a) - Fintype.card J * D.bad x w := by
  have he : (∑ a : Vertex J, if D.view w a.1 = a.2 then D.weight x a else 0) =
      (Fintype.card J:ℝ)*D.bad x w := by
    rw [Fintype.sum_prod_type,← D.count_bad,D.count]; simp [weight]
  constructor
  · simp only [sat,fun a => (D.term a x w).1,sum_sub_distrib,he,sum_const,card_univ,vertices,nsmul_eq_mul]
    push_cast; ring
  · simp only [weighted,fun a => (D.term a x w).2,sum_sub_distrib,he]

def Clauses (u v H : ℝ) : Prop :=
  let α := (8-u)/(8-v)
  1 < α ∧
  (∀ x w, α*D.sat x w ≤ Fintype.card J*(8-u)) ∧
  (∀ x w, α*D.weighted x w ≤ (∑ a, D.weight x a) - Fintype.card J*u) ∧
  Requires (fun x w => Fintype.card J*(8-u)-D.sat x w) H ∧
  Requires (fun x w => (∑ a, D.weight x a) - Fintype.card J*u - D.weighted x w) H

theorem clauses {u v H : ℝ} (h : Requires (fun x w => D.bad x w-u) H)
    (hs : ∀ x w, v ≤ D.bad x w) (hu : u < v) (hv : v < 1) : D.Clauses u v H := by
  let α := (8-u)/(8-v)
  have hd : 0 < 8-v := by linarith
  have ha : 1 < α := (one_lt_div hd).mpr (by linarith)
  have he : α*(8-v) = 8-u := div_mul_cancel₀ _ hd.ne'
  have lower (x w) : α*D.sat x w ≤ Fintype.card J*(8-u) := by
    rw [(D.values x w).1,mul_left_comm,← he]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sub_le_sub_left (hs x w) _) (by linarith)) (by positivity)
  refine ⟨ha,lower,?_,Bases.RS.rescale h id (by positivity : 0 < (Fintype.card J:ℝ)) ?_,
    Bases.RS.rescale h id (by positivity : 0 < (Fintype.card J:ℝ)) ?_⟩
  · intro x w
    have hl : (∑ a, D.weight x a) ≤ 8*(Fintype.card J:ℝ) := by
      have := sum_le_sum (s := (univ : Finset (Vertex J))) (fun a _ => val_le (D.fail x a.1 a.2))
      simpa [weight,mul_comm] using this
    have hh := lower x w; rw [(D.values x w).1] at hh
    change α * _ ≤ _; rw [(D.values x w).2]
    linarith only [hh,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ha.le)]
  · intro x w; rw [id,(D.values x w).1]; ring
  · intro x w; rw [id,(D.values x w).2]; ring
end Host
end LPPCP.Conflict

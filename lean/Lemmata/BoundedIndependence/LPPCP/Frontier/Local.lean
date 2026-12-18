module

public import Lemmata.BoundedIndependence.LPPCP.Frontier.Compile
public import Lemmata.BoundedIndependence.LPPCP.Applications.Amplified

/-! Return to bounded-arity costs. Group by left side without paying one
dictionary entry per objective. A zero left side uses a repeated dummy
address and the identically false local function. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset
open scoped Classical
namespace LPPCP.Frontier
open Quadratic
variable {X Y V J : Type} {S : X → Y → ℝ} {fixed scalar : Bool} {b : ℕ} {g c : ℝ}
namespace Catalog

abbrev Key (V : Type) := Option (V ⊕ V × V × V)

def codes (V : Type) : LHS V ≃ Key V where
  toFun
    | .zero => none
    | .unary i => some (.inl i)
    | .quadratic i j k => some (.inr (i,j,k))
  invFun
    | none => .zero
    | some (.inl i) => .unary i
    | some (.inr (i,j,k)) => .quadratic i j k
  left_inv l := by cases l <;> rfl
  right_inv k := by rcases k with _|i|⟨i,j,k⟩ <;> rfl

variable [Fintype V] [Fintype J] [Nonempty V] [Nonempty J]

abbrev total (V : Type) [Fintype V] := Fintype.card (Key V)
def index (V : Type) [Fintype V] : LHS V ≃ Fin (total V) := (codes V).trans (Fintype.equivFin _)

def test (l : LHS V) : LocalTest 0 (Fintype.card V) 3 :=
  ⟨fun i => .inr (Fintype.equivFin V (Conflict.address (Classical.arbitrary V) l i)),Conflict.read l⟩

variable (T : X → J → Equation V)

def tag (x : X) (j : J) := index V (T x j).1

def weight (x : X) (i : Fin (total V)) (a : Bool) :=
  (∑ j, if tag T x j = i ∧ (T x j).2 = a then (1:ℝ) else 0)/(Fintype.card J:ℝ)

omit [Nonempty V] [Nonempty J] in
lemma mass (x : X) (i : Fin (total V)) : weight T x i true + weight T x i false =
    (∑ j, if tag T x j = i then (1:ℝ) else 0)/(Fintype.card J:ℝ) := by
  rw [weight,weight,← add_div,← sum_add_distrib]; congr 1; apply sum_congr rfl; intro j _
  cases (T x j).2 <;> simp

def mixture (hc : 0 ≤ c ∧ c ≤ 1) : Mixture X (Fintype.card V) (total V) 3 where
  test i := test ((index V).symm i)
  weight := weight T
  nonneg := by intro x j a; unfold weight; apply div_nonneg _ (by positivity); apply sum_nonneg; intros; split <;> norm_num
  unit := by
    intro x; simp only [mass,← sum_div]; rw [sum_comm]; simp [ne_of_gt (Fintype.card_pos (α := J))]
  cut _ := c
  valid _ := hc

omit [Nonempty J] in
lemma read (l : LHS V) (w : Cube (Fintype.card V)) :
    (!((test l).reject (zeroWord 0) w)) = l.value (w ∘ Fintype.equivFin V) := by
  rw [LocalTest.reject,Bool.not_not]
  exact Conflict.read_eq (Classical.arbitrary V) l (w ∘ Fintype.equivFin V)

lemma evaluation (hc : 0 ≤ c ∧ c ≤ 1) (x : X) (w : Cube (Fintype.card V)) :
    (mixture T hc).failure x w = average (T x) (w ∘ Fintype.equivFin V) := by
  simp only [Mixture.failure,Mixture.result,mixture,weight,read,div_mul_eq_mul_div,sum_mul,← sum_div]
  congr 1
  conv => lhs; enter [2,i]; rw [sum_comm]
  rw [sum_comm]; apply sum_congr rfl; intro j _
  rw [sum_eq_single_of_mem (tag T x j) (mem_univ _)]
  · cases h : (T x j).2 <;> simp [h,tag,loss]
  · intro i _ hi; simp [Ne.symm hi]
end Catalog

/-- The catalog size is at most `1+b+b³`, even for row-dependent hosts. -/
theorem localize (h : Unweighted S fixed scalar b g c) : LocalCosts S fixed scalar 3 (b+b*b*b+1) g := by
  obtain ⟨V,J,_,_,_,_,T,E,hv,_,hc,hc',hf,hs,hr⟩ := h
  have hle : b ≤ b+b*b*b+1 := by omega
  let D := Catalog.mixture T ⟨hc,hc'⟩
  let e (y : Y) := E y ∘ (Fintype.equivFin V).symm
  refine ⟨_,_,D,e,hv.trans hle,?_,?_,?_,?_⟩
  · simp only [Catalog.total,Catalog.Key,Fintype.card_option,Fintype.card_sum,Fintype.card_prod]
    rw [← mul_assoc]; gcongr
  · intro ht x y; funext i; unfold D Mixture.mass
    simp only [Catalog.mixture,Catalog.mass,Catalog.tag,fun j => (hf ht x y j).1]; rfl
  · intro x w; rw [show D.failure x w = _ from Catalog.evaluation T _ x w]; exact hs _ _
  · have he (x y) : D.failure x (e y) = average (T x) (E y) := by
      rw [show D.failure x (e y) = _ from Catalog.evaluation T _ x _]
      simp [e,Function.comp_assoc]
    simp only [he]; exact hr.weaken hle
end LPPCP.Frontier

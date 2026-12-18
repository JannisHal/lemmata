module

public import Lemmata.BoundedIndependence.FixedHost.SplitMatroid.Levels
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.SplitMatroid
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
An explicit common LP of 2N+2 inequalities for the full elementary
split class. The same inequalities work for arbitrary nonnegative
real weights with the ordinary linear objective.
-/
variable {E X : Type} [DecidableEq E] [Fintype E]

abbrev Rows (E : Type) := (E × Bool) ⊕ Bool

omit [DecidableEq E] in
lemma row_count (E : Type) [Fintype E] :
    Fintype.card (Rows E) = 2*Fintype.card E+2 := by simp [Rows,mul_comm]

def massForm (W : Finset E) : Form (E → ℝ) :=
  ⟨weighted (point W),0⟩

@[simp] lemma mass_at (W : Finset E) (p : E → ℝ) :
    (massForm W).atPt p = ∑ i ∈ W, p i := by
  change (∑ i, p i * point W i) + 0 = _
  rw [point_weight,add_zero]

def upper (S : Finset E) (b : ℕ) : Form (E → ℝ) :=
  ⟨-(massForm S).lin,b⟩

@[simp] lemma upper_at (S : Finset E) (b : ℕ) (p : E → ℝ) :
    0 ≤ (upper S b).atPt p ↔ ∑ i ∈ S, p i ≤ b := by
  have he := mass_at S p
  simp only [Form.atPt,upper,LinearMap.neg_apply] at he ⊢
  change (massForm S).lin p + 0 = _ at he
  rw [add_zero] at he
  rw [he]
  constructor <;> intro hh <;> linarith

namespace Rules.Keep
variable {G : Rules E X} (K : G.Keep)

def constraints : Rows E → Form (E → ℝ)
  | .inl (i,false) => massForm {i}
  | .inl (i,true) => upper {i} 1
  | .inr false => upper univ G.rank
  | .inr true => upper K.S K.b

lemma feasible_iff (p : E → ℝ) : Feasible K.constraints p ↔ K.Relax p := by
  constructor
  · intro h
    exact ⟨fun i => by simpa [constraints] using h (.inl (i,false)),
      fun i => by simpa [constraints] using h (.inl (i,true)),
      by simpa [constraints] using h (.inr false),
      by simpa [constraints] using h (.inr true)⟩
  · rintro ⟨hn,hb,ht,hs⟩ (⟨i,_|_⟩|(_|_))
    · simpa [constraints] using hn i
    · simpa [constraints] using hb i
    · simpa [constraints] using ht
    · simpa [constraints] using hs

lemma embedded {B : Finset E} (hb : G.Base B) : Feasible K.constraints (point B) := by
  rw [feasible_iff]
  refine ⟨fun i => ?_,fun i => ?_,?_,?_⟩
  · unfold point; split <;> norm_num
  · unfold point; split <;> norm_num
  · simp [point_sum,hb.1]
  · rw [point_sum,inter_comm]
    exact_mod_cast K.ok B hb

theorem upper_all (hG : ∃ B, G.Base B) (p : E → ℝ) (hp : Feasible K.constraints p)
    (w : E → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ B : Finset E, (G.realize hG).IsBase B ∧ ∑ i, w i*p i ≤ 2*(∑ i ∈ B, w i) := by
  obtain ⟨B,hB,h⟩ := weighted ((K.feasible_iff p).mp hp) hG w hw
  exact ⟨B,(G.isBase _ _).mpr hB,h⟩

def lp (h : ∃ B, G.Base B) : BaseLP (G.realize h) (E → ℝ) (Rows E) 2 where
  H := K.constraints
  data := {
    point := point
    price := massForm
    feasible := fun B hb => K.embedded ((G.isBase _ B).mp hb)
    exact_on := fun W B _ => by rw [mass_at,point_sum]
    guarantee := by
      intro W p hp
      obtain ⟨B,hB,he⟩ := K.upper_all h p hp (point W) (fun i => by
        unfold point; split <;> norm_num)
      refine ⟨B,hB,?_⟩
      rw [mass_at]
      simp only [mul_comm (point W _) _,point_weight,point_sum,inter_comm B W] at he
      exact he
  }

end Rules.Keep

theorem upper_two {M : Matroid E} (h : UniformCaps M) :
    Fintype.card (Rows E) = 2*Fintype.card E + 2 ∧
    Nonempty (BaseLP M (E → ℝ) (Rows E) 2) := by
  obtain ⟨X,_,G,hG,_,rfl,_⟩ := h
  exact ⟨row_count E,⟨G.keep.lp hG⟩⟩

end FixedHost.Rank.SplitMatroid

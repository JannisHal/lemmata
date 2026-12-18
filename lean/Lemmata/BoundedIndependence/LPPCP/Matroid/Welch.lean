module

public import Lemmata.BoundedIndependence.LPPCP.Matroid.Eliminate
public import Lemmata.BoundedIndependence.LPPCP.Matroid.Symbol
public import Mathlib.RingTheory.Polynomial.DegreeLT

/-! Berlekamp--Welch with repeated or missing positions. Solve the equations
`Q(vᵢ) = z(vᵢ^d + e(vᵢ))` for all input pairs `(i,z)` by row elimination.
There are `k+2d` unknowns. This includes ordinary decoding and, separately,
a direct independence test on arbitrary sets of position/symbol pairs. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset Polynomial
namespace LPPCP.Bases.RS
variable {F R : Type} [Field F] [Fintype R] {k d n : ℕ}

def equation (a b : F) : (Msg F d × Msg F (k+d)) →ₗ[F] F where
  toFun p := p.2.val.eval a - b * p.1.val.eval a
  map_add' x y := by simp; ring
  map_smul' c x := by simp; ring

variable (v : Fin n ↪ F) (j : R → Fin n) (z : R → F)

def solution (k d : ℕ) :=
  Eliminate.solve (fun i => equation (k := k) (d := d) (v (j i)) (z i))
    (fun i => z i * (v (j i))^d) (degreeLT.basisProd F d (k+d))

omit [Fintype R] in
private lemma product_deg (x : Msg F k) (e : Msg F d) :
    (x.val * (X^d + e.val)).degree < (↑(k+d) : WithBot ℕ) := by
  rw [degree_mul,top_deg,Nat.cast_add]
  exact WithBot.add_lt_add_right (by simp) (msg_deg x)

omit [Fintype R] in
private lemma consistent (x : Msg F k) (s : Finset (Fin n)) (hs : s.card ≤ d)
    (bad : ∀ i, z i ≠ code v x (j i) → j i ∈ s) :
    ∃ p, ∀ i, equation (k := k) (d := d) (v (j i)) (z i) p = z i * (v (j i))^d := by
  let r := fun i => -(v i)^d
  let e : Msg F d := ⟨Lagrange.interpolate s v r,mem_degreeLT.mpr
    ((Lagrange.degree_interpolate_lt r v.injective.injOn).trans_le (by exact_mod_cast hs))⟩
  refine ⟨(e,⟨_,mem_degreeLT.mpr (product_deg x e)⟩),fun i => ?_⟩
  change (x.val * (X^d + e.val)).eval (v (j i)) - z i * e.val.eval (v (j i)) = _
  rw [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_X]
  by_cases hi : z i = code v x (j i)
  · change z i = x.val.eval (v (j i)) at hi; rw [hi]; ring
  · have he : e.val.eval (v (j i)) = -(v (j i))^d :=
      Lagrange.eval_interpolate_at_node r v.injective.injOn (bad i hi)
    rw [he]; ring

private lemma key (x : Msg F k) (s t : Finset (Fin n)) (hs : s.card ≤ d) (ht : k+d ≤ t.card)
    (bad : ∀ i, z i ≠ code v x (j i) → j i ∈ s)
    (good : ∀ a ∈ t, ∃ i, j i = a ∧ z i = code v x a) :
    x.val * (X^d + (solution v j z k d).1.val) = (solution v j z k d).2.val := by
  have hw := Eliminate.correct _ _ (degreeLT.basisProd F d (k+d)) (consistent v j z x s hs bad)
  refine eq_of_degrees_lt_of_eval_index_eq t v.injective.injOn
    ((product_deg ..).trans_le (by exact_mod_cast ht)) ((msg_deg _).trans_le (by exact_mod_cast ht)) ?_
  intro a ha
  obtain ⟨i,rfl,he⟩ := good a ha
  change z i = x.val.eval (v (j i)) at he
  have hu : (solution v j z k d).2.val.eval (v (j i)) - z i * (solution v j z k d).1.val.eval (v (j i)) =
      z i * (v (j i))^d := hw i
  rw [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_X,← he,sub_eq_iff_eq_add.mp hu]
  ring

/-- Always returns a message. The locator is monic even on inconsistent input. -/
def recover (k d : ℕ) : Msg F k := by
  classical
  let q := (solution v j z k d).2.val / (X^d + (solution v j z k d).1.val)
  exact if h : q ∈ degreeLT F k then ⟨q,h⟩ else 0

theorem recover_correct (x : Msg F k) (s t : Finset (Fin n)) (hs : s.card ≤ d) (ht : k+d ≤ t.card)
    (bad : ∀ i, z i ≠ code v x (j i) → j i ∈ s)
    (good : ∀ a ∈ t, ∃ i, j i = a ∧ z i = code v x a) : recover v j z k d = x := by
  have hn : X^d + (solution v j z k d).1.val ≠ 0 := by
    intro ha; have he := top_deg (solution v j z k d).1; rw [ha,degree_zero] at he; simp at he
  have he := EuclideanDomain.eq_div_of_mul_eq_left hn (key v j z x s t hs ht bad good)
  unfold recover; simp [← he,x.property]

def welch (v : Fin (3*k) ↪ F) (z : Fin (3*k) → F) := recover v id z k k

theorem welch_correct [DecidableEq F] (v : Fin (3*k) ↪ F) (z : Fin (3*k) → F)
    (x : Msg F k) (h : (errors z (code v x)).card ≤ k) : welch v z = x := by
  refine recover_correct v id z x _ (univ.filter fun i => z i = code v x i) h ?_
    (fun i hi => mem_filter.mpr ⟨mem_univ _,hi⟩) (fun a ha => ⟨a,rfl,(mem_filter.mp ha).2⟩)
  have he := agreements z (code v x); omega

end LPPCP.Bases.RS

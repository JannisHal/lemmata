module

public import Lemmata.BoundedIndependence.LPPCP.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-! Hamiltonian tours as single-cycle permutations. Rotation is invisible and either
orientation is allowed. Insertion splices one new vertex after each distinct anchor. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset Equiv
namespace LPPCP.TSP
variable {V W : Type}

abbrev Tour (V : Type) := {f : Equiv.Perm V // f.IsCycleOn Set.univ}

namespace Tour
variable [Fintype V] [Fintype W]

def someTour (V : Type) [Fintype V] : Tour V := Classical.choice (by
  classical
  obtain ⟨f,hf,_⟩ := Finset.exists_cycleOn (univ : Finset V)
  exact ⟨⟨f,by simpa using hf⟩⟩)

lemma all (T : Tour V) (P : V → Prop) (h : ∀ i, P i → P (T.val i)) (x y : V) (hx : P x) : P y := by
  obtain ⟨n,rfl⟩ := T.property.exists_pow_eq' (Set.finite_univ) (Set.mem_univ x) (Set.mem_univ y)
  induction n with
  | zero => exact hx
  | succ n ih => rw [pow_succ',Perm.mul_apply]; exact h _ ih

lemma same (T : Tour V) (P : V → Prop) (h : ∀ i, P i ↔ P (T.val i)) (x y : V) : P x ↔ P y :=
  ⟨T.all P (fun i => (h i).mp) x y,T.all P (fun i => (h i).mp) y x⟩

def ofNext (f : V → V) (hs : Function.Surjective f)
    (hc : ∀ P : V → Prop, (∀ i, P i ↔ P (f i)) → ∀ i j, P i ↔ P j) : Tour V := by
  let e : Equiv.Perm V := Equiv.ofBijective f ⟨hs.injective_of_finite (Equiv.refl V),hs⟩
  refine ⟨e, e.bijective.bijOn_univ,?_⟩
  intro x _ y _
  exact (hc (e.SameCycle x) (fun _ => Perm.sameCycle_apply_right.symm) x y).mp Perm.SameCycle.rfl

omit [Fintype V] in
def Adj (T : Tour V) (x y : V) : Prop := T.val x = y ∨ T.val y = x

omit [Fintype V] in
lemma Adj.rev {T : Tour V} {x y : V} (h : Adj T x y) : Adj T y x := h.symm

lemma distinct (T : Tour V) (h : 3 ≤ Fintype.card V) (x : V) :
    T.val x ≠ T.val.symm x := by
  have ht : T.val.IsCycleOn (↑(univ : Finset V) : Set V) := by simpa using T.property
  intro he
  have h₂ : (T.val ^ 2) x = (T.val ^ 0) x := by
    rw [sq,Perm.mul_apply,he,Equiv.apply_symm_apply,pow_zero]; rfl
  have := ht.injOn_pow_apply (mem_univ x) (x₁ := 2) (x₂ := 0)
  have he' : (2:ℕ) = 0 := this (by simp; omega) (by simp; omega) h₂
  omega

omit [Fintype V] in
lemma Adj.two {T : Tour V} {x i j : V} (hi : Adj T x i) (hj : Adj T x j) (hne : i ≠ j)
    {z : V} (hz : Adj T x z) : z = i ∨ z = j := by
  have h (y) (hy : Adj T x y) : y = T.val x ∨ y = T.val.symm x :=
    hy.imp Eq.symm (fun e => (Equiv.eq_symm_apply _).mpr e)
  rcases h i hi with rfl|rfl <;> rcases h j hj with h'|h' <;> rcases h z hz with rfl|rfl <;> grind

/-- A vertex all of whose neighbors lie in a two-element set uses both. -/
lemma force (T : Tour V) (h : 3 ≤ Fintype.card V) (x i j : V)
    (hh : ∀ z, Adj T x z → z = i ∨ z = j) : Adj T x i ∧ Adj T x j := by
  have hn := T.distinct h x
  have ha : Adj T x (T.val x) := .inl rfl
  have hb : Adj T x (T.val.symm x) := .inr (T.val.apply_symm_apply x)
  rcases hh _ ha with e|e <;> rcases hh _ hb with e'|e' <;> grind

/-- A tour can be transported without any change of cost. -/
def relabel (T : Tour V) (e : V ≃ W) : Tour W :=
  ofNext (fun w => e (T.val (e.symm w)))
    (e.surjective.comp (T.val.surjective.comp e.symm.surjective)) (by
      intro P h x y
      simpa using T.same (fun v => P (e v)) (by intro v; simpa using h (e v)) (e.symm x) (e.symm y))

/-- Simultaneous insertion of `W` after the distinct anchors `a`. -/
theorem insert (T : Tour V) (a : W → V) (ha : Function.Injective a) :
    ∃ U : Tour (V ⊕ W),
      (∀ w, U.val (.inl (a w)) = .inr w) ∧
      (∀ w, U.val (.inr w) = .inl (T.val (a w))) ∧
      ∀ v, v ∉ Set.range a → U.val (.inl v) = .inl (T.val v) := by
  classical
  let f : V ⊕ W → V ⊕ W := Sum.elim
    (fun v => if h : v ∈ Set.range a then .inr h.choose else .inl (T.val v))
    (fun w => .inl (T.val (a w)))
  have hin (w) : f (.inl (a w)) = .inr w := by
    have h : a w ∈ Set.range a := ⟨w,rfl⟩
    simp only [f,Sum.elim_inl,dite_eq_left h,ha h.choose_spec]
  have hout (w) : f (.inr w) = .inl (T.val (a w)) := rfl
  have hskip (v) (hv : v ∉ Set.range a) : f (.inl v) = .inl (T.val v) := by
    simp only [f,Sum.elim_inl,dite_eq_right hv]
  have hs : Function.Surjective f := by
    rintro (v|w)
    · obtain ⟨x,rfl⟩ := T.val.surjective v
      by_cases h : x ∈ Set.range a
      · obtain ⟨w,rfl⟩ := h; exact ⟨_,hout w⟩
      · exact ⟨_,hskip x h⟩
    · exact ⟨_,hin w⟩
  refine ⟨ofNext f hs ?_,hin,hout,hskip⟩
  intro P hp x y
  have h (v) : P (.inl v) ↔ P (.inl (T.val v)) := by
    by_cases hv : v ∈ Set.range a
    · obtain ⟨w,rfl⟩ := hv
      exact (by rw [hp (.inl (a w)),hin,hp (.inr w),hout])
    · rw [hp (.inl v),hskip v hv]
  have he := T.same (fun v => P (.inl v)) h
  have he' (w) : P (.inr w) ↔ P (.inl (a w)) := by rw [hp (.inl (a w)),hin]
  cases x <;> cases y <;> (try simp only [he']) <;> exact he _ _
end Tour

open Classical in
def penalty (p : Prop) : ℕ := if p then 0 else 1

@[simp] lemma penalty_yes {p : Prop} (hp : p) : penalty p = 0 := by simp [penalty,hp]
@[simp] lemma penalty_no {p : Prop} (hp : ¬p) : penalty p = 1 := by simp [penalty,hp]

def defects [Fintype V] (A : V → V → Prop) (T : Tour V) := ∑ x, penalty (A x (T.val x))
end LPPCP.TSP

module

public import Lemmata.TspBounds.Common.Swap

@[expose] public section

namespace Lemmata.TspBounds

/-! Add any number of unit pendant cities at one fixed city. A selected
cyclic order extends with an exact additive cost of twice their number. -/
noncomputable section
namespace TspCount.Pad
open Finset Merge
variable {V : Type} {q : ℕ}

abbrev More (V : Type) (q : ℕ) := V ⊕ Fin q

def project (v : V) : More V q → V := Sum.elim id (fun _ => v)
def fee : More V q → ℝ := Sum.elim (fun _ => 0) (fun _ => 1)
lemma fee_nn (x : More V q) : 0 ≤ fee x := by cases x <;> simp [fee]

variable [DecidableEq V]
def extend (v : V) (D : V → V → ℝ) (x y : More V q) : ℝ :=
  D (project v x) (project v y) + if x = y then 0 else fee x + fee y

lemma projected (v : V) (D : V → V → ℝ) (x y : More V q) :
    D (project v x) (project v y) ≤ extend v D x y := by
  refine le_add_of_nonneg_right ?_
  split
  · exact le_rfl
  · exact add_nonneg (fee_nn _) (fee_nn _)

theorem metric (v : V) {D : V → V → ℝ} (hd : Metric D) : Metric (extend (q := q) v D) := by
  constructor
  · intro x; simp [extend,hd.self]
  · intro x y
    rw [extend,extend,hd.symm,add_comm (fee x)]
    by_cases h : x = y
    · simp [h]
    · simp [h,Ne.symm h]
  · intro x y hn
    rw [extend,ite_eq_right hn]
    by_cases h : project v x = project v y
    · rw [h,hd.self]
      cases x <;> cases y <;> simp [project,fee] at h hn ⊢
      all_goals contradiction
    exact add_pos_of_pos_of_nonneg (hd.positive _ _ h) (add_nonneg (fee_nn _) (fee_nn _))
  · intro x y z
    by_cases ha : x = y
    · subst y; simp [extend,hd.self]
    by_cases hb : y = z
    · subst z; simp [extend,hd.self]
    rw [extend,extend,extend,ite_eq_right ha,ite_eq_right hb]
    have ht := hd.triangle (project v x) (project v y) (project v z)
    split <;> linarith [fee_nn x,fee_nn y,fee_nn z]

variable [Fintype V]

lemma more_cost (v : V) (D : V → V → ℝ) (C : Tour (More V q)) [Nontrivial V] :
    C.cost (extend v D) = (∑ x, D (project v x) (project v (C.visit x))) + 2*q := by
  have hh (x) : x ≠ C.visit x := (C.ne x).symm
  have hf : (∑ x : More V q, fee x) = q := by rw [Fintype.sum_sum_type]; simp [fee]
  simp only [Tour.cost,extend,ite_eq_right (hh _),sum_add_distrib,Equiv.sum_comp C.visit fee,hf]
  ring

def parallel (q : ℕ) (C : Tour V) : Equiv.Perm (More V q) :=
  Equiv.sumCongr C.visit (finRotate q)

omit [Fintype V] [DecidableEq V] in
lemma halves (C : Tour V) (f : More V q → Prop) (h : Fixed (parallel q C) f) :
    (∀ x y, f (.inl x) ↔ f (.inl y)) ∧ ∀ x y, f (.inr x) ↔ f (.inr y) := by
  exact ⟨C.single (fun x => f (.inl x)) (fun v => (h (.inl v)).symm),
    single_fin q (fun x => f (.inr x)) (fun v => (h (.inr v)).symm)⟩

lemma extend_order (q : ℕ) (v : V) (C : Tour V) :
    ∃ T : Tour (More V q), ∀ D : V → V → ℝ, (∀ a, D a a = 0) →
      (∑ x, D (project v x) (project v (T.visit x))) = C.cost D := by
  classical
  let p := parallel q C
  have ht (D : V → V → ℝ) (hs : ∀ a, D a a = 0) :
      (∑ x, D (project v x) (project v (p x))) = C.cost D := by
    rw [Fintype.sum_sum_type]
    simp [p,parallel,project,hs,Tour.cost]
  by_cases hn : Nonempty (Fin q)
  · obtain ⟨i⟩ := hn
    have ne : cell p (.inl v) ≠ cell p (.inr i) := by
      intro h
      let g : More V q → Prop := Sum.elim (fun _ => True) (fun _ => False)
      have hg : Fixed p g := by rintro (a|a) <;> rfl
      exact (cell_eq.mp h g hg).mp trivial
    have hu : Single (swap p (.inl v) (.inr i)) := by
      intro f hf
      obtain ⟨h,he⟩ := inherit_fixed ne (f := f) fun x => (hf x).symm
      obtain ⟨hl,hr⟩ := halves C f h
      rintro (a|a) (b|b)
      · exact hl a b
      · exact (hl a v).trans (he.trans (hr _ _))
      · exact (hr a i).trans (he.symm.trans (hl _ _))
      · exact hr a b
    refine ⟨⟨_,hu⟩,fun D hs => ?_⟩
    let e := Equiv.swap (.inl v) (.inr i) (α := More V q)
    have he (x) : project v (e x) = project v x := by
      by_cases ha : x = .inl v
      · subst x; simp [e,project]
      by_cases hb : x = .inr i
      · subst x; simp [e,project]
      rw [show e x = x from Equiv.swap_apply_of_ne_of_ne ha hb]
    refine Eq.trans ?_ ((Equiv.sum_comp e (fun x => D (project v x) (project v (p x)))).trans (ht D hs))
    exact sum_congr rfl fun x _ => by rw [he]; rfl
  · have hu : Single p := by
      intro f hf
      obtain ⟨hl,_⟩ := halves C f (fun x => (hf x).symm)
      rintro (a|a) (b|b)
      · exact hl a b
      · exact (hn ⟨b⟩).elim
      · exact (hn ⟨a⟩).elim
      · exact (hn ⟨a⟩).elim
    exact ⟨⟨p,hu⟩,ht⟩

theorem order [Nontrivial V] (q : ℕ) (v : V) (C : Tour V) :
    ∃ T : Tour (More V q), ∀ D : V → V → ℝ, Metric D →
      T.cost (extend v D) = C.cost D + 2*q := by
  obtain ⟨T,ht⟩ := extend_order q v C
  exact ⟨T,fun D hd => (more_cost v D T).trans (congrArg (· + 2*(q:ℝ)) (ht D hd.self))⟩

end TspCount.Pad

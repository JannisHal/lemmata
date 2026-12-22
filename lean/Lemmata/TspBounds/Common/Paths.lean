module

public import Lemmata.TspBounds.Common.Expand
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

namespace Lemmata.TspBounds

/-! Shortest-path metrics for positive edge prices. Edges may be
specified as a relation, so parallel links cause no ambiguity. -/
noncomputable section
namespace TspCount
open Finset
variable {V : Type}

structure Metric (D : V → V → ℝ) : Prop where
  self : ∀ x, D x x = 0
  symm : ∀ x y, D x y = D y x
  positive : ∀ x y, x ≠ y → 0 < D x y
  triangle : ∀ x y z, D x z ≤ D x y + D y z

abbrev Links (V : Type) := V → V → ℝ → Prop

inductive Path (W : Links V) : Links V
  | nil (x) : Path W x x 0
  | edge {x y d} : W x y d → Path W x y d
  | append {x y z a b} : Path W x y a → Path W y z b → Path W x z (a+b)

def shortest (W : Links V) (x y : V) := sInf {c | Path W x y c}

structure Routes (W : Links V) : Prop where
  connected : ∀ x y, ∃ d, Path W x y d
  symm : ∀ {x y d}, W x y d → W y x d
  unit : ∀ {x y d}, W x y d → 1 ≤ d

namespace Routes
variable {W : Links V} {x y z : V} {d : ℝ} (h : Routes W)
include h

lemma bounds (p : Path W x y d) : 0 ≤ d ∧ (x ≠ y → 1 ≤ d) := by
  induction p with
  | nil => simp
  | edge e => have := h.unit e; constructor <;> intros <;> linarith
  | @append x y z a b p q ih jh =>
    refine ⟨add_nonneg ih.1 jh.1,fun hn => ?_⟩
    by_cases he : x = y
    · exact (jh.2 (he ▸ hn)).trans (le_add_of_nonneg_left ih.1)
    · exact (ih.2 he).trans (le_add_of_nonneg_right jh.1)

lemma reverse (p : Path W x y d) : Path W y x d := by
  induction p with
  | nil => exact .nil _
  | edge e => exact .edge (h.symm e)
  | append _ _ ih jh => rw [add_comm]; exact .append jh ih

lemma upper (p : Path W x y d) : shortest W x y ≤ d :=
  csInf_le ⟨0,fun _ hp => (h.bounds hp).1⟩ p

lemma lower (p : ∀ a, Path W x y a → d ≤ a) : d ≤ shortest W x y :=
  le_csInf (h.connected x y) (fun a ha => p a ha)

lemma comm_le (x y : V) : shortest W x y ≤ shortest W y x :=
  h.lower fun _ p => h.upper (h.reverse p)

lemma metric : Metric (shortest W) where
  self x := le_antisymm (h.upper (.nil _)) (h.lower fun _ p => (h.bounds p).1)
  symm x y := le_antisymm (h.comm_le x y) (h.comm_le y x)
  positive x y hn := zero_lt_one.trans_le (h.lower fun _ p => (h.bounds p).2 hn)
  triangle x y z := by
    rw [← sub_le_iff_le_add]
    refine h.lower fun b hb => ?_
    rw [sub_le_iff_le_add,add_comm,← sub_le_iff_le_add]
    exact h.lower fun a ha => sub_le_iff_le_add.mpr (by rw [add_comm]; exact h.upper (.append hb ha))

lemma dominate (D : V → V → ℝ) (self : ∀ x, D x x ≤ 0)
    (tri : ∀ x y z, D x z ≤ D x y + D y z)
    (step : ∀ x y a, W x y a → D x y ≤ a) (x y) : D x y ≤ shortest W x y := by
  refine h.lower fun a ha => ?_
  induction ha with
  | nil => exact self _
  | edge e => exact step _ _ _ e
  | append _ _ ih jh => exact (tri _ _ _).trans (add_le_add ih jh)

end Routes

lemma path_of_graph {W : Links V} {G : SimpleGraph V} (h : G.Connected)
    (he : ∀ x y, G.Adj x y → ∃ d, W x y d) (x y) : ∃ d, Path W x y d := by
  obtain ⟨p⟩ := h x y
  induction p with
  | nil => exact ⟨_,.nil _⟩
  | cons e _ ih =>
    obtain ⟨_,hd⟩ := he _ _ e
    obtain ⟨_,hp⟩ := ih
    exact ⟨_,.append (.edge hd) hp⟩

end TspCount

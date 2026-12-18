module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.Prices
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Graphic
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Allow arbitrary labels for the instances. A formulation on a larger
promise can be restricted to the labels of the hard rows by composition.
-/
open Local
variable {I V P R X Y Z : Type} [Fintype V] [AddCommGroup P] [Module ℝ P]
    {α β γ M : ℝ} {k : ℕ}

structure Data (L : X → Distance V) (ok : P → Prop) (α : ℝ) where
  point : Circuit V → P
  price : X → Form P
  feasible : ∀ C, ok (point C)
  exact_on : ∀ x C, 2 * (price x).atPt (point C) = twice (L x) C
  guarantee : ∀ x p, ok p → ∃ C, twice (L x) C ≤ 2*α*(price x).atPt p

structure LP (L : X → Distance V) (P R : Type) [AddCommGroup P] [Module ℝ P] (α : ℝ) where
  H : R → Form P
  data : Data L (Feasible H) α

structure SDP (L : X → Distance V) (P R : Type) [AddCommGroup P] [Module ℝ P] (α : ℝ) where
  pencil : PSD.Pencil P R
  data : Data L pencil.ok α

variable {L : Z → Distance V} {ok : P → Prop}

def Data.restrict (F : Data L ok α) (f : X → Z) : Data (L ∘ f) ok α :=
  ⟨F.point,F.price ∘ f,F.feasible,fun x => F.exact_on (f x),fun x => F.guarantee (f x)⟩

def LP.restrict (F : LP L P R α) (f : X → Z) : LP (L ∘ f) P R α :=
  ⟨F.H,F.data.restrict f⟩

def SDP.restrict (F : SDP L P R α) (f : X → Z) : SDP (L ∘ f) P R α :=
  ⟨F.pencil,F.data.restrict f⟩

structure Gap (D : Cube I → Distance V) (φ : X → Cube I) (ψ : Y → Cube I)
    (k : ℕ) (α β γ M : ℝ) : Prop where
  factor : 1 ≤ α
  threshold : 0 ≤ β
  positive : 0 < M
  no : ∀ x, ∀ C : Circuit V, 2*Fintype.card V*α*β ≤ twice (D (φ x)) C
  yes : ∀ y, ∃ C : Circuit V, Selected D C k M ∧ twice (D (ψ y)) C ≤ 2*Fintype.card V*γ

namespace Gap
variable [Nonempty V] {D : Cube I → Distance V} {φ : X → Cube I} {ψ : Y → Cube I}
    (h : Gap D φ ψ k α β γ M) (F : Data (D ∘ φ) ok α)

def objective (V : Type) [Fintype V] (M β : ℝ) (g : Form P) :=
  Local.TourGap.normalize (Fintype.card V) (β/M)
    {lin := M⁻¹ • g.lin, offset := M⁻¹*g.offset}

omit [Nonempty V] in
lemma value (g : Form P) (p : P) :
    (objective V M β g).atPt p = (Fintype.card V:ℝ)⁻¹ * (M⁻¹*g.atPt p) - β/M := by
  rw [objective,Local.TourGap.eval]
  simp [Form.atPt,mul_add]

omit [Nonempty V] in
lemma column (x : X) (C : Circuit V) :
    (objective V M β (F.price x)).atPt (F.point C) = extend D M β C (φ x) := by
  have he : 2 * (F.price x).atPt (F.point C) = twice (D (φ x)) C := F.exact_on x C
  rw [value,extend,← he,mul_inv,mul_inv]
  ring

include h in
lemma valid (x : X) (p : P) (hp : ok p) : 0 ≤ (objective V M β (F.price x)).atPt p := by
  obtain ⟨C,hC⟩ := F.guarantee x p hp
  have ha : 0 < 2*α := by linarith [h.factor]
  have hh := (h.no x C).trans hC
  have hm := h.positive
  rw [value,sub_nonneg,le_inv_mul_iff₀ (by positivity),le_inv_mul_iff₀ hm]
  apply le_of_mul_le_mul_left _ ha
  exact le_trans (le_of_eq (by field_simp)) hh

end Gap

end FixedHost.Rank.Graphic

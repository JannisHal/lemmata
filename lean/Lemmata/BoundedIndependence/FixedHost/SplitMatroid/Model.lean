module

public import Lemmata.BoundedIndependence.FixedHost.SplitMatroid.Margin
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.SplitMatroid
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Approximate maximum-weight basis with zero-one weights. A base is
encoded once. A weight vector is the indicator of an arbitrary set
W. At every feasible point its affine objective must be at most
alpha times the maximum number of elements of W in a base.
-/

variable {E P R : Type} [DecidableEq E] [AddCommGroup P] [Module ℝ P]
  {m h k a r : ℕ} {α β : ℝ}

structure Model (M : Matroid E) (ok : P → Prop) (α : ℝ) where
  point : Finset E → P
  price : Finset E → Form P
  feasible : ∀ B : Finset E, M.IsBase B → ok (point B)
  exact_on : ∀ W B : Finset E, M.IsBase B →
    (price W).atPt (point B) = ((W ∩ B).card:ℝ)
  guarantee : ∀ W p, ok p → ∃ B : Finset E, M.IsBase B ∧
    (price W).atPt p ≤ α * (W ∩ B).card

structure BaseLP (M : Matroid E) (P R : Type) [AddCommGroup P] [Module ℝ P] (α : ℝ) where
  H : R → Form P
  data : Model M (Feasible H) α

structure BaseSDP (M : Matroid E) (P R : Type) [AddCommGroup P] [Module ℝ P] (α : ℝ) where
  pencil : PSD.Pencil P R
  data : Model M pencil.ok α

def normalize (m : ℕ) (β : ℝ) (g : Form P) : Form P where
  lin := (-(m:ℝ)⁻¹) • g.lin
  offset := 1 - β - (m:ℝ)⁻¹ * g.offset

lemma eval (m : ℕ) (β : ℝ) (g : Form P) (p : P) :
    (normalize m β g).atPt p = 1 - β - (m:ℝ)⁻¹ * g.atPt p := by
  simp only [normalize,Form.atPt,LinearMap.smul_apply,smul_eq_mul]
  ring

namespace Good
variable [Fintype E] {A : Family m h} (G : Good A k a)
  (e : Grid m h ↪ E) (hr : a+m ≤ r+r) (ha : a ≤ r)

def matroid : Matroid E := (G.rules e hr).realize (G.exists_base e hr ha)

@[simp] lemma all_elements : (G.matroid e hr ha).E = Set.univ := rfl

lemma exact_base (B : Finset E) : (G.matroid e hr ha).IsBase B ↔
    B.card = m ∧ ∀ x, (B ∩ row e (low A x)).card ≤ r :=
  (G.rules e hr).isBase _ _

lemma feasible (y : Input m) : (G.matroid e hr ha).IsBase (row e (high A y)) :=
  (G.exact_base e hr ha _).mpr (G.basis e hr ha y)

variable {ok : P → Prop} (F : Model (G.matroid e hr ha) ok α)

lemma column (β : ℝ) (x y : Input m) :
    (normalize m β (F.price (row e (low A x)))).atPt (F.point (row e (high A y))) =
      matrix A β x y := by
  rw [eval,F.exact_on _ _ (G.feasible e hr ha y),row_inter]
  rfl

lemma valid (hm : 0 < m) (hα : 0 ≤ α) (hc : α*r ≤ (1-β)*m)
    (x : Input m) (p : P) (hp : ok p) :
    0 ≤ (normalize m β (F.price (row e (low A x)))).atPt p := by
  obtain ⟨B,hB,hv⟩ := F.guarantee (row e (low A x)) p hp
  have hh := ((G.exact_base e hr ha B).mp hB).2 x
  rw [inter_comm] at hh
  rw [eval,sub_nonneg,inv_mul_le_iff₀ (by positivity),mul_comm (m:ℝ)]
  exact hv.trans ((mul_le_mul_of_nonneg_left (by exact_mod_cast hh) hα).trans hc)

end Good

end FixedHost.Rank.SplitMatroid

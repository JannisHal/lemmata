module

public import Lemmata.BoundedIndependence.FixedHost.SplitMatroid.Stage
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.SplitMatroid
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Minimize the number of selected elements of a priced set. This uses
the same points and ambient vectors as the maximization model. The
direction of the approximation guarantee is reversed.
-/
open Local
variable {E P R X Y : Type} [DecidableEq E] [AddCommGroup P] [Module ℝ P]
    {M : Matroid E} {α β : ℝ} {m h r d : ℕ}

structure MinModel (M : Matroid E) (ok : P → Prop) (α : ℝ) where
  point : Finset E → P
  price : Finset E → Form P
  feasible : ∀ B : Finset E, M.IsBase B → ok (point B)
  exact_on : ∀ W B : Finset E, M.IsBase B →
    (price W).atPt (point B) = ((W ∩ B).card:ℝ)
  guarantee : ∀ W p, ok p → ∃ B : Finset E, M.IsBase B ∧
    ((W ∩ B).card:ℝ) ≤ α * (price W).atPt p

structure MinLP (M : Matroid E) (P R : Type) [AddCommGroup P] [Module ℝ P] (α : ℝ) where
  H : R → Form P
  data : MinModel M (Feasible H) α

structure MinSDP (M : Matroid E) (P R : Type) [AddCommGroup P] [Module ℝ P] (α : ℝ) where
  pencil : PSD.Pencil P R
  data : MinModel M pencil.ok α

def rescale (m : ℕ) (β : ℝ) (g : Form P) : Form P where
  lin := (m:ℝ)⁻¹ • g.lin
  offset := (m:ℝ)⁻¹ * g.offset - β

lemma rescale_at (m : ℕ) (β : ℝ) (g : Form P) (p : P) :
    (rescale m β g).atPt p = (m:ℝ)⁻¹ * g.atPt p - β := by
  simp only [rescale,Form.atPt,LinearMap.smul_apply,smul_eq_mul]
  ring

variable [Fintype E] {e : Grid m h ↪ E}
    {φ : X → Cube (Bits m h)} {ψ : Y → Cube (Bits m h)}

lemma outside_count (B W : Finset E) :
    ((Wᶜ ∩ B).card:ℝ) = (B.card:ℝ) - (B ∩ W).card := by
  have he : Wᶜ ∩ B = B \ W := by ext; simp [and_comm]
  rw [he,eq_sub_iff_add_eq]
  exact_mod_cast card_sdiff_add_card_inter B W

structure CapsOn (M : Matroid E) (e : Grid m h ↪ E)
    (φ : X → Cube (Bits m h)) (ψ : Y → Cube (Bits m h)) (r : ℕ) : Prop where
  rank : ∀ B : Finset E, M.IsBase B → B.card = m
  cap : ∀ B : Finset E, M.IsBase B → ∀ x, (B ∩ row e (φ x)).card ≤ r
  bases : ∀ y, M.IsBase (row e (ψ y))

namespace CapsOn
variable (H : CapsOn M e φ ψ r) {ok : P → Prop} (F : MinModel M ok α)
    (hm : 0 < m)
include H hm

lemma column (β : ℝ) (x : X) (y : Y) :
    (rescale m β (F.price (row e (φ x))ᶜ)).atPt (F.point (row e (ψ y))) =
      gap β (ψ y) (φ x) := by
  rw [rescale_at,F.exact_on _ _ (H.bases y),outside_count,row_card,
    inter_comm,row_inter,mul_sub,inv_mul_cancel₀ (by positivity),gap]
  ring

lemma valid (hα : 0 < α) (hc : α*(β*m) ≤ (m:ℝ)-r)
    (x : X) (p : P) (hp : ok p) :
    0 ≤ (rescale m β (F.price (row e (φ x))ᶜ)).atPt p := by
  obtain ⟨B,hB,hv⟩ := F.guarantee (row e (φ x))ᶜ p hp
  rw [outside_count,H.rank B hB] at hv
  rw [rescale_at,sub_nonneg,le_inv_mul_iff₀ (by positivity),mul_comm]
  apply le_of_mul_le_mul_left _ hα
  exact hc.trans ((sub_le_sub_left (by exact_mod_cast H.cap B hB x) _).trans hv)

end CapsOn

end FixedHost.Rank.SplitMatroid

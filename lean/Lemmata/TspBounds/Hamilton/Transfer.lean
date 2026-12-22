module

public import Lemmata.TspBounds.Hamilton.Columns
public import Lemmata.TspBounds.Hamilton.Sound
public import Lemmata.TspBounds.Common.Formulation

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! Transfer from expanded tours to the exact cost model of Joint.
The lower bound holds for every smaller approximation factor as well. -/
noncomputable section
namespace Hamilton
open Finset TspCount TspCount.Road
open FixedHost.Rank (Cube)
set_option synthInstance.maxSize 512

namespace Layout
variable {n d K : ℕ} [NeZero n] (A : Layout n d K)
variable {s : Tie (Place steps n) → Strip} {u : Word n} {J : Finset (Place steps n)}

lemma city_nontrivial {I : Type} [Nonempty I] (s : Tie I → Strip) : Nontrivial (City s) :=
  ⟨.inl (Classical.arbitrary I,0),.inl (Classical.arbitrary I,1),by simp⟩

lemma no_cost (h : (A.net.before u s).Marks (A.net.factor u s) (Network.tip s) J)
    (hj : J.card ≤ n) (v : Word n) {θ : ℝ} (hp : 0 < θ) (hu : θ ≤ 1) (C : Tour (City s)) :
    Fintype.card (City s) + θ*0.38053*Fintype.card (Place steps n) ≤
      C.cost (priceDist (A.net.host (Network.spliceAt J) s)
        (A.net.graph (A.net.no v) (Network.spliceAt J) s) θ) := by
  have : Nontrivial (City s) := city_nontrivial s
  have g := Network.geometry h (A.net.no v)
  obtain ⟨m,hm,he⟩ := Road.expand C g.connected
  have hn := A.expanded v J (Network.fixes J) hj (spanning_change _ _ hm)
  change Fintype.card (City s) + target*n < (∑ e, m e) + 2 + 40*n at hn
  have hc : 100000 * Fintype.card (City s) + 38053 * Fintype.card (Place steps n)
      ≤ 100000 * (∑ e, m e) := by
    rw [places_card]
    unfold target full steps tails at *
    have := NeZero.pos n
    omega
  have hr : 100000 * (Fintype.card (City s):ℝ) + 38053 * Fintype.card (Place steps n)
      ≤ 100000 * ((∑ e, m e : ℕ) : ℝ) := by exact_mod_cast hc
  refine le_trans ?_ (g.tour_lower hp hu C)
  rw [Network.graph,← he]
  linarith [mul_le_mul_of_nonneg_left hr hp.le]

end Layout

section
variable {X Y W U E : Type} [Fintype W] [AddCommGroup E] [Module ℝ E]
variable {D : X → W → W → ℝ} {T : Y → Tour W} {A : U → Y → ℝ}
variable {α β B k r : ℝ} {ok : E → Prop}

def toModel (φ : U → X) (hcost : ∀ x y, (T y).cost (D (φ x)) = A x y)
    (hexp : ∀ x (C : Tour W), B ≤ C.cost (D (φ x))) (hB : 0 < B) (ha : 1 ≤ α) (hb : α ≤ β)
    (M : Represents D T α ok) : Model A B β ok where
  point := M.point
  objective x := M.objective (φ x)
  feasible := M.feasible
  exact_on x y := (M.exact_on _ _).trans (hcost x y)
  sound x p hp := by
    obtain ⟨C,hC⟩ := M.guarantee (φ x) p hp
    have hh := (hexp x C).trans hC
    have ho : 0 ≤ (M.objective (φ x)).atPt p := by
      by_contra! h
      exact (mul_neg_of_pos_of_neg (by linarith : 0 < α) h).not_ge (hB.le.trans hh)
    exact hh.trans (mul_le_mul_of_nonneg_right hb ho)

theorem transfer (φ : U → X) (hcost : ∀ x y, (T y).cost (D (φ x)) = A x y)
    (hexp : ∀ x (C : Tour W), B ≤ C.cost (D (φ x))) (hB : 0 < B) (ha : 1 ≤ α) (hb : α ≤ β)
    (hh : Both A B β k) (hsize : ∀ R : Type, ∀ [Fintype R], Large k R → r ≤ Fintype.card R) :
    Lower D T α r := by
  intro E R _ _ _
  have h := hh E R
  exact ⟨fun H M => hsize R (h.1 H (toModel φ hcost hexp hB ha hb M)),
    fun Q M => hsize R (h.2 Q (toModel φ hcost hexp hB ha hb M))⟩

end
end Hamilton

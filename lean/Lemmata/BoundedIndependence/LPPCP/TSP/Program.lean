module

public import Lemmata.BoundedIndependence.LPPCP.TSP.Padding
public import Lemmata.BoundedIndependence.LPPCP.Source
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-! The common minimization LP model, with arbitrary affine objectives, arbitrary
common realizations, and free affine equations. No continuity, efficiency, or
incidence-vector condition on the tour encoding is imposed. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

namespace LPPCP.TSP

/-- `ineq i ≥ 0` and `eqn j = 0` define the one feasible region. Every tour is
realized exactly. `approx` says that at every feasible point the objective is at
least OPT/α (written without division or an infimum). It is only required for
symmetric metrics with distances in {1,2} off the diagonal. -/
structure ApproxLP (V : Type) [Fintype V] (α : ℝ) (I J E : Type)
    [AddCommGroup E] [Module ℝ E] where
  ineq : I → E →ᵃ[ℝ] ℝ
  eqn : J → E →ᵃ[ℝ] ℝ
  point : Tour V → E
  obj : Metric12 V → E →ᵃ[ℝ] ℝ
  feasible : ∀ i T, 0 ≤ ineq i (point T)
  satisfies : ∀ j T, eqn j (point T) = 0
  realize : ∀ d T, obj d (point T) = length d T
  approx : ∀ d z, (∀ i, 0 ≤ ineq i z) → (∀ j, eqn j z = 0) →
    ∃ T : Tour V, length d T ≤ α * obj d z

/-- The city count and approximation factor are outside the quantifiers over
inequalities, equations, ambient spaces and formulations. -/
def Needs (N : ℕ) (α B : ℝ) : Prop :=
  ∀ (I J E : Type) [Fintype I] [AddCommGroup E] [Module ℝ E],
    ApproxLP (Fin N) α I J E → B ≤ Fintype.card I

variable {X Y V I J E : Type} [Fintype V] [AddCommGroup E] [Module ℝ E]
  {F : X → Y → ℝ} {α s B H : ℝ}

private def lin (f : E →ᵃ[ℝ] ℝ) : (ℝ × E) →ₗ[ℝ] ℝ :=
  f.linear.comp (LinearMap.snd ℝ ℝ E) + f 0 • LinearMap.fst ℝ ℝ E

private lemma lin_apply (f : E →ᵃ[ℝ] ℝ) (x : E) : lin f (1,x) = f x := by
  have h : f (x+0) = f.linear x + f 0 := f.map_vadd 0 x
  simpa [lin] using h.symm

/-- Homogenize and restrict to the common kernel of the free equations. Any
simulation with `α*(number of cities + s) ≤ B` transfers the rank lower bound
for `F-s` with no shortcut cost. -/
theorem Simulates.lower [Fintype I] [Fintype Y] [Nonempty Y]
    (h : Simulates V F B) (hα : 0 < α) (hg : α*(Fintype.card V + s) ≤ B)
    (hr : RankLB (fun x y => F x y - s) H) (P : ApproxLP V α I J E) :
    H ≤ (Fintype.card I:ℝ) + 1 := by
  obtain ⟨D,hs,he⟩ := h
  choose T z hT using he
  let C := (Fintype.card V : ℝ) + s
  let S : Submodule ℝ (ℝ × E) := ⨅ j, LinearMap.ker (lin (P.eqn j))
  have hS (x : ℝ × E) : x ∈ S ↔ ∀ j, lin (P.eqn j) x = 0 := by
    simp only [S,Submodule.mem_iInf,LinearMap.mem_ker]
  let point : Y → S := fun y => ⟨(1,P.point (T y)),(hS _).mpr (fun j => by rw [lin_apply,P.satisfies])⟩
  let ht := (LinearMap.fst ℝ ℝ E).comp S.subtype
  suffices Nonempty (Formulation (fun x y => F x y - s) I S) by
    obtain ⟨Q⟩ := this; exact Q.size hr
  refine ⟨{ height := ht
            ineq := fun i => (lin (P.ineq i)).comp S.subtype
            obj := fun x => (lin (P.obj (D x))).comp S.subtype - C • ht
            point := point
            normalized := fun _ => rfl
            feasible := ?_
            realize := ?_
            valid := ?_ }⟩
  · intro i y
    change 0 ≤ lin (P.ineq i) (1,P.point (T y)); rw [lin_apply]; exact P.feasible _ _
  · intro x y
    change lin (P.obj (D x)) (1,P.point (T y)) - C*1 = _
    rw [lin_apply,P.realize,(hT y x).1]; unfold C; ring
  · intro x u hu hz
    have hu' : u.val = (1,u.val.2) := Prod.ext hu rfl
    have hlin (f : E →ᵃ[ℝ] ℝ) : lin f u.val = f u.val.2 := by
      exact (congrArg (lin f) hu').trans (lin_apply _ _)
    obtain ⟨U,hU⟩ := P.approx (D x) u.val.2
      (fun i => (hlin (P.ineq i)) ▸ (show 0 ≤ lin (P.ineq i) u.val from hz i))
      (fun j => (hlin (P.eqn j)).symm.trans ((hS _).mp u.property j))
    change 0 ≤ lin (P.obj (D x)) u.val - C * ht u
    rw [hlin,hu,mul_one,sub_nonneg]
    exact le_of_mul_le_mul_left (hg.trans ((hs x U).trans hU)) hα
end LPPCP.TSP

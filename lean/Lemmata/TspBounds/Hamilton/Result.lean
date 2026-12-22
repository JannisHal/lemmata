module

public import Lemmata.TspBounds.Hamilton.Scale

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! A common subfamily of graph metrics for all discounts. Equality on
the selected tours alone suffices. The common affine model may have an
arbitrary real vector space of variables. -/
noncomputable section
namespace Hamilton
open Finset Filter TspCount FixedHost.Rank
open Real (exp)
set_option synthInstance.maxSize 512

def Graphic (N : ℕ) (regular : Bool) (κ c : ℝ) : Prop :=
  ∃ (W X Y : Type) (_ : Fintype W) (_ : Fintype X) (_ : Fintype Y)
      (_ : Nonempty X) (_ : Nonempty Y)
      (H : SimpleGraph W) (G : X → SimpleGraph W) (T : Y → Tour W),
    Fintype.card W = N ∧
    (∀ v, valency H v ≤ 4) ∧
    (∀ x, G x ≤ H ∧ Robust (G x) ∧ (∀ v, valency (G x) v ≤ 3) ∧
      (regular = true → ∀ v, valency (G x) v = 3)) ∧
    (∀ x u v, H.Adj u v → ¬(G x).Adj u v → (G x).dist u v = 3) ∧
    (∀ y, ∃ x, ∀ v, (G x).Adj v ((T y).visit v)) ∧
    (∀ x v w, priceDist H (G x) 1 v w = (G x).dist v w) ∧
    ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
      (∀ x, TspCount.Metric (priceDist H (G x) θ)) ∧
      ∀ α : ℝ, 1 ≤ α → α ≤ 1+θ*κ →
        Lower (fun x => priceDist H (G x) θ) T α (exp (c*N))

namespace Layout
variable {n d K N : ℕ} [NeZero n] (A : Layout n d K)

include A in
theorem instance_of_layout (a : Scale n d K) (s : Tie (Place steps n) → Strip)
    (regular : Bool) (κ : ℝ) (hr : regular = true → ∀ h, (s h).chords ≠ 0)
    (hc : Fintype.card (City s) = N) (hn : n ≤ N)
    (hu : N ≤ 37 * Fintype.card (Place steps n))
    (hbudget : ((N:ℝ) ≤ 24.000001 * Fintype.card (Place steps n) ∧ κ = 0.015855) ∨
       ((N:ℝ) ≤ 36.000001 * Fintype.card (Place steps n) ∧ κ = 0.01057)) :
    Graphic N regular κ rate := by
  choose J hj hs hb using A.sparse_marks a s
  let F := univ.image J
  have hf : F.Nonempty := univ_nonempty.image J
  have hcount (S) (hS : S ∈ F) : (K:ℝ) * S.card ≤ 2*Fintype.card (Place steps n) := by
    obtain ⟨u,_,rfl⟩ := mem_image.mp hS
    exact hb u
  let cls : Word n → ↥F := fun u => ⟨J u,mem_image_of_mem _ (mem_univ _)⟩
  have onto : Function.Surjective cls := by
    rintro ⟨j,h⟩
    obtain ⟨u,_,rfl⟩ := mem_image.mp h
    exact ⟨u,rfl⟩
  have : Nonempty ↥F := ⟨cls (fun _ => false)⟩
  obtain ⟨hno,hyes⟩ := A.net.uniform A.independent
  obtain ⟨j,hard⟩ := one_for_all_prices cls onto hno hyes le_rfl a.positive
  obtain ⟨u,hu'⟩ := onto j
  have hj' : J u = j.val := congrArg Subtype.val hu'
  let Y := {y // cls y = j}
  let σ := Network.spliceAt j.val
  let H := A.net.host σ s
  let G := fun b => A.net.graph b σ s
  have hmarks (y : Y) : (A.net.before y.val s).Marks (A.net.factor y.val s)
      (Network.tip s) j.val := by rw [← show J y.val = j.val from congrArg Subtype.val y.property]; exact hj _
  choose T hT hprice using fun y : Y => Network.column (hmarks y)
  let y₀ : Y := ⟨u,hu'⟩
  have hg (b) : Geometry H (G b) := Network.geometry (hmarks y₀) b
  refine ⟨City s,Cube (Place steps n),Y,inferInstance,inferInstance,inferInstance,
    ⟨fun _ => false⟩,⟨y₀⟩,H,G,T,hc,A.net.host_degree σ s,
    fun b => ⟨(hg b).sub,Network.robust (hmarks y₀) b,fun v => (A.net.degrees_physical b σ s v).1,
      fun h v => (A.net.degrees_physical b σ s v).2 (hr h)⟩,
    fun b _ _ => (hg b).detour,fun y => ⟨A.net.yes y.val,hT y⟩,fun b => (hg b).full,?_⟩
  intro θ hp ht
  refine ⟨fun b => (hg b).metric hp,?_⟩
  intro α ha hα
  have hd := hard N θ κ hp ht hbudget
  have he (v : Word n) (y : Y) : (T y).cost (priceDist H (G (A.net.no v)) θ) =
      piece (cost N (4*θ) A.net.no A.net.yes) cls j v y := by
    have := hprice y (A.net.no v) θ hp ht
    rw [hc] at this
    exact this
  have hlow (v : Word n) (C : Tour (City s)) :
      N + θ*0.38053*Fintype.card (Place steps n) ≤ C.cost (priceDist H (G (A.net.no v)) θ) := by
    have hl := A.no_cost (hmarks y₀) (hj' ▸ hs u) v hp ht C
    rw [hc] at hl
    exact hl
  exact transfer A.net.no he hlow (by positivity) ha hα hd (a.size hn hu hcount hf)

end Layout
end Hamilton

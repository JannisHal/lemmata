module

public import Lemmata.TspBounds.Hamilton.Host

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-!
Cost normalization for arbitrary common affine models. The same host works
for a continuum of edge prices, including arbitrarily small perturbations.
-/
noncomputable section
namespace Hamilton
open FixedHost FixedHost.Rank FixedHost.Rank.PSD
open Finset
open scoped BigOperators
open Real (exp)

variable {E X Y R I J : Type} [AddCommGroup E] [Module ℝ E]
variable [Fintype I] [Nonempty I] [Fintype Y] [Nonempty Y] [Fintype R]

def cost (N β : ℝ) (φ : X → Cube I) (ψ : Y → Cube I) :=
  fun x y => N + β * (Fintype.card I:ℝ) * gap 0 (φ x) (ψ y)

/-- No extension to columns outside the chosen class is required. -/
structure Model (A : X → Y → ℝ) (B α : ℝ) (ok : E → Prop) where
  point : Y → E
  objective : X → Form E
  feasible : ∀ y, ok (point y)
  exact_on : ∀ x y, (objective x).atPt (point y) = A x y
  sound : ∀ x p, ok p → B ≤ α * (objective x).atPt p

def normalize (N b η : ℝ) (f : Form E) : Form E :=
  ⟨b⁻¹ • f.lin,b⁻¹*(f.offset-N)-η⟩

lemma normalized_value (N b η : ℝ) (f : Form E) (p : E) :
    (normalize N b η f).atPt p = (f.atPt p - N)/b - η := by
  simp [normalize,Form.atPt,div_eq_mul_inv]
  ring

variable {N β η B α κ : ℝ} {φ : X → Cube I} {ψ : Y → Cube I} {ok : E → Prop}

structure Budget (N β η B α m : ℝ) : Prop where
  price : 0 < β
  ratio : 0 < α
  bound : α * (N + β*m*η) ≤ B

variable (budget : Budget N β η B α (Fintype.card I))
variable (P : Model (cost N β φ ψ) B α ok)

omit [Fintype Y] [Nonempty Y] in
lemma positive_cost (h : 0 < β) : 0 < β * (Fintype.card I : ℝ) := by positivity

include budget in
omit [Fintype Y] [Nonempty Y] in
lemma on_columns (x : X) (y : Y) :
    (normalize N (β * (Fintype.card I)) η (P.objective x)).atPt (P.point y) =
      distance φ ψ η x y := by
  rw [normalized_value,P.exact_on]
  unfold cost distance
  rw [add_sub_cancel_left,mul_div_cancel_left₀ _ (positive_cost (I := I) budget.price).ne']
  simp [gap]

include budget in
omit [Fintype Y] [Nonempty Y] in
lemma valid_form (x : X) (p : E) (hp : ok p) :
    0 ≤ (normalize N (β * (Fintype.card I)) η (P.objective x)).atPt p := by
  rw [normalized_value,sub_nonneg,le_div_iff₀ (positive_cost (I := I) budget.price)]
  have he := le_of_mul_le_mul_left (budget.bound.trans (P.sound x p hp)) budget.ratio
  linarith

def Large (κ : ℝ) (R : Type) [Fintype R] :=
  κ ≤ 108 * ((Fintype.card R : ℝ)+1)^2

variable {H : R → Form E} {Q : Pencil E R}
include budget in
lemma large_LP (h : Hard (distance φ ψ η) κ)
    (F : Model (cost N β φ ψ) B α (Feasible H)) : Large κ R := by
  let L : AffineLP (distance φ ψ η) E R :=
    ⟨H,F.point,fun x => normalize N (β*(Fintype.card I)) η (F.objective x),
      F.feasible,on_columns budget F,valid_form budget F⟩
  simpa [Large] using h (Option R) (asPSD _ L.factor)

include budget in
lemma large_SDP (h : Hard (distance φ ψ η) κ)
    (F : Model (cost N β φ ψ) B α Q.ok) : Large κ R := by
  let S : AffineSDP (distance φ ψ η) E R :=
    ⟨Q,F.point,fun x => normalize N (β*(Fintype.card I)) η (F.objective x),
      F.feasible,on_columns budget F,valid_form budget F⟩
  simpa [Large] using h (Option R) S.factor

theorem continuum {θ m : ℝ} (hθ : 0 < θ) (h1 : θ ≤ 1) (hm : 0 ≤ m)
    (graph : (N ≤ 24.000001*m ∧ κ = 0.015855) ∨ (N ≤ 36.000001*m ∧ κ = 0.01057)) :
    Budget N (4*θ) 0.000001 (N+θ*0.38053*m) (1+θ*κ) m := by
  have hk : 0 < κ := by rcases graph with ⟨_,rfl⟩|⟨_,rfl⟩ <;> norm_num
  refine ⟨by positivity,by positivity,?_⟩
  have base : κ*N + 4*(1+θ*κ)*m*0.000001 ≤ 0.38053*m := by
    rcases graph with ⟨h,rfl⟩|⟨h,rfl⟩ <;> nlinarith [mul_le_mul_of_nonneg_right h1 hm]
  linarith [mul_le_mul_of_nonneg_left base hθ.le]

end Hamilton

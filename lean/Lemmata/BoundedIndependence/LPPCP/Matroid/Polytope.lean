module

public import Lemmata.BoundedIndependence.LPPCP.Matroid.Two
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-! Ordinary extension complexity. The polytope here is the actual convex hull
of incidence vectors. The lift and the affine projection are arbitrary, and
there is no charge for affine equations. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset Filter
open Real (exp)
open scoped Classical
namespace LPPCP.Bases
variable {E X Y : Type} {L : ℝ}

/-- Every affine projection onto `P` of a system with inequalities `a` and
free equations `b` needs at least `L` inequalities. -/
def ExtensionLB (P : Set (E → ℝ)) (L : ℝ) : Prop :=
  ∀ (I J V : Type) [Fintype I] [AddCommGroup V] [Module ℝ V]
    (a : I → V →ᵃ[ℝ] ℝ) (b : J → V →ᵃ[ℝ] ℝ) (π : V →ᵃ[ℝ] (E → ℝ)),
    π '' {z | (∀ i, 0 ≤ a i z) ∧ (∀ j, b j z = 0)} = P → L ≤ Fintype.card I

private def hom {V : Type} [AddCommGroup V] [Module ℝ V] (f : V →ᵃ[ℝ] ℝ) : (ℝ × V) →ₗ[ℝ] ℝ :=
  f.linear.comp (LinearMap.snd ℝ ℝ V) + f 0 • LinearMap.fst ℝ ℝ V

private lemma hom_one {V : Type} [AddCommGroup V] [Module ℝ V] (f : V →ᵃ[ℝ] ℝ) (z : V) :
    hom f (1,z) = f z := by
  have h : f (z+0) = f.linear z + f 0 := f.map_vadd 0 z
  simpa [hom] using h.symm

/-- Any collection of valid linear inequalities on the generators suffices.
No list of facets, full dimensionality, or designated lifts are assumed. -/
theorem projected_lower (v : Y → E → ℝ) (f : X → (E → ℝ) →ₗ[ℝ] ℝ) (c : X → ℝ)
    (hu : ∀ x y, f x (v y) ≤ c x) (h : Requires (fun x y => c x - f x (v y)) L) :
    ExtensionLB (convexHull ℝ (Set.range v)) L := by
  intro I J V _ _ _ a b π hπ
  have pick (y : Y) : ∃ z, ((∀ i, 0 ≤ a i z) ∧ (∀ j, b j z = 0)) ∧ π z = v y := by
    change v y ∈ π '' {z | (∀ i, 0 ≤ a i z) ∧ (∀ j, b j z = 0)}
    rw [hπ]; exact subset_convexHull ℝ _ (Set.mem_range_self y)
  choose p hp he using pick
  have valid (x : X) : convexHull ℝ (Set.range v) ⊆ {w | f x w ≤ c x} := by
    apply convexHull_min _ (convex_halfSpace_le (f x).isLinear _)
    rintro _ ⟨y,rfl⟩; exact hu x y
  let S : Submodule ℝ (ℝ × V) := ⨅ j, LinearMap.ker (hom (b j))
  have hs (z : ℝ × V) : z ∈ S ↔ ∀ j, hom (b j) z = 0 := by
    simp only [S,Submodule.mem_iInf,LinearMap.mem_ker]
  let t := (LinearMap.fst ℝ ℝ V).comp S.subtype
  let lift : Y → S := fun y => ⟨(1,p y),(hs _).mpr (fun j => (hom_one _ _).trans ((hp y).2 j))⟩
  let F (x : X) := (f x).toAffineMap.comp π
  apply h I S
  refine {height := t, ineq := fun i => (hom (a i)).comp S.subtype,
          obj := fun x => c x • t - (hom (F x)).comp S.subtype, point := lift,
          normalized := fun _ => rfl, feasible := ?_, realize := ?_, valid := ?_}
  · intro i y
    change 0 ≤ hom (a i) (1,p y); rw [hom_one]; exact (hp y).1 i
  · intro x y
    change c x * 1 - hom (F x) (1,p y) = _
    rw [mul_one,hom_one]; change c x - f x (π (p y)) = _; rw [he]
  · intro x z ht hz
    have hl (g : V →ᵃ[ℝ] ℝ) : hom g z.val = g z.val.2 :=
      (congrArg (hom g) (show z.val = (1,z.val.2) from Prod.ext ht rfl)).trans (hom_one _ _)
    have hmem : π z.val.2 ∈ convexHull ℝ (Set.range v) := by
      rw [← hπ]
      refine ⟨z.val.2,⟨fun i => ?_,fun j => ?_⟩,rfl⟩
      · rw [← hl]; exact hz i
      · rw [← hl]; exact (hs _).mp z.property j
    change 0 ≤ c x * t z - hom (F x) z.val
    rw [ht,mul_one,hl,sub_nonneg]; exact valid x hmem

variable [DecidableEq E]

def incidence (B : Finset E) (e : E) : ℝ := if e ∈ B then 1 else 0

abbrev Independent (M : Matroid E) := {I : Finset E // M.Indep (I : Set E)}

def basePolytope (M : Matroid E) := convexHull ℝ (Set.range (fun B : Base M => incidence B.val))

def independencePolytope (M : Matroid E) :=
  convexHull ℝ (Set.range (fun I : Independent M => incidence I.val))

private lemma cap_lower (A : X → Finset E) (v : Y → Finset E) (c : ℝ)
    (hu : ∀ x y, ((v y ∩ A x).card:ℝ) ≤ c)
    (h : Requires (fun x y => c - (v y ∩ A x).card) L) :
    ExtensionLB (convexHull ℝ (Set.range (fun y => incidence (v y)))) L := by
  let f (x : X) : (E → ℝ) →ₗ[ℝ] ℝ := ∑ e ∈ A x, LinearMap.proj e
  have he (x : X) (y : Y) : f x (incidence (v y)) = (v y ∩ A x).card := by
    simp [f,LinearMap.sum_apply,incidence,inter_comm]
  apply projected_lower (fun y => incidence (v y)) f (fun _ => c)
  · intro x y; rw [he]; exact hu x y
  · simpa only [he] using h

namespace RS

/-- The first sequence has exactly `2*M n` ground elements. Both exact
projection bounds hold for the same matroid and any fixed power below 1/6. -/
theorem polytopes {r : ℝ} (hr : r < 1/6) : ∀ᶠ n : ℕ in atTop,
    let L := exp (((Fintype.card (Ground (M n)):ℝ)/2)^r/8192)
    ExtensionLB (basePolytope (family n).M) L ∧ ExtensionLB (independencePolytope (family n).M) L := by
  filter_upwards [maximum (α := 1) le_rfl (by norm_num) hr] with n hn
  have hu (x : RowAt n) (I : SetAt n) : (reward n x I:ℝ) ≤ (M n:ℝ)-D n := by
    rw [← Nat.cast_sub (show D n ≤ M n by rw [size]; omega)]
    exact_mod_cast (optima n x).2.1 I
  have hc : (Fintype.card (Ground (M n)):ℝ)/2 = M n := by simp [Ground]
  dsimp only; rw [hc]
  constructor
  · apply cap_lower (price n) (fun B : BasisAt n => B.val) ((M n:ℝ)-D n) (fun x B => hu x (forget n B))
    simpa only [maxSlack,one_mul,reward,forget] using hn.1
  · apply cap_lower (price n) (fun I : SetAt n => I.val) ((M n:ℝ)-D n) hu
    have hi := hn.2; unfold maxSlack at hi; simp only [one_mul] at hi; exact hi

namespace Large

/-- The second sequence with the sharp maximization threshold, at factor one. -/
theorem polytopes : ∀ᶠ n : ℕ in atTop,
    let L := exp ((Fintype.card (Point (GF n) (rank n)):ℝ)^(1/14:ℝ)/16384)
    ExtensionLB (basePolytope (family n)) L ∧ ExtensionLB (independencePolytope (family n)) L := by
  filter_upwards [below_two (α := 1) le_rfl (by norm_num)] with n hn
  have hu (x : Msg (GF n) (dim n)) (I : Free (locations n) (shape n)) :
      (payoff (locations n) (shape n) x I:ℝ) ≤ (rank n:ℝ)-K n := by
    rw [← Nat.cast_sub (show K n ≤ rank n by unfold rank; omega)]
    exact_mod_cast upper (locations n) (shape n) x I
  have weaken {P : Set (Point (GF n) (rank n) → ℝ)} (h : ExtensionLB P (amount n)) :
      ExtensionLB P (exp ((Fintype.card (Point (GF n) (rank n)):ℝ)^(1/14:ℝ)/16384)) :=
    fun I J V _ _ _ a b π hπ => (in_elements n).trans (h I J V a b π hπ)
  constructor
  · apply weaken
    apply cap_lower (center (k := dim n) (locations n)) (fun B : Base (family n) => B.val)
      ((rank n:ℝ)-K n) (fun x B => hu x (forget _ (shape n) B))
    have hb := hn.1; unfold onBases certificate at hb; simp only [one_mul] at hb; exact hb
  · apply weaken
    apply cap_lower (center (k := dim n) (locations n)) (fun I : Independent (family n) => I.val)
      ((rank n:ℝ)-K n) hu
    have hi := hn.2; unfold certificate at hi; simp only [one_mul] at hi; exact hi

end Large
end RS
end LPPCP.Bases

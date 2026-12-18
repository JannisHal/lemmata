module

public import Lemmata.BoundedIndependence.LPPCP.Rank
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.LinearAlgebra.Isomorphisms

/-! From a common LP to a factorization, without assuming Farkas certificates.
Restrict first to the span of the encoded points. A homogeneous inequality vanishing
on every encoded point can be ignored there; the sum of the encoded points is strict
on all remaining coordinates. This is the order unit for M. Riesz extension. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset LinearMap
namespace LPPCP
variable {X Y I V : Type} [Fintype I] [Fintype Y]

private lemma positive_extension (T : (Y → ℝ) →ₗ[ℝ] (I → ℝ)) (b : (Y → ℝ) →ₗ[ℝ] ℝ)
    (hT : ∀ c, (∀ y, 0 ≤ c y) → ∀ i, 0 ≤ T c i)
    (hb : ∀ c, (∀ i, 0 ≤ T c i) → 0 ≤ b c) :
    ∃ g : (I → ℝ) →ₗ[ℝ] ℝ, (∀ c, g (T c) = b c) ∧ (∀ z, (∀ i, 0 ≤ z i) → 0 ≤ g z) := by
  let u := T (fun _ => 1)
  have hu : ∀ i, 0 ≤ u i := hT _ (by simp)
  have hz (c : Y → ℝ) (i : I) (hi : ¬ 0 < u i) : 0 ≤ T c i := by
    have h0 := le_antisymm (not_lt.mp hi) (hu i)
    let t := ∑ y, |c y|
    have ht (y : Y) : 0 ≤ c y + t := by
      have h : |c y| ≤ t := single_le_sum (f := fun z => |c z|) (fun _ _ => abs_nonneg _) (mem_univ y)
      linarith [neg_le_abs (c y)]
    have h := hT (c + t • (fun _ => (1:ℝ))) (by simpa using ht) i
    unfold u at h0
    rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0, mul_zero, add_zero] at h
    exact h
  let C : PointedCone ℝ (I → ℝ) := {
    carrier := {z | ∀ i, 0 < u i → 0 ≤ z i}
    zero_mem' := fun _ _ => le_rfl
    add_mem' := fun ha hb i hi => add_nonneg (ha i hi) (hb i hi)
    smul_mem' := fun r _ hx i hi => mul_nonneg r.property (hx i hi) }
  have hk : T.rangeRestrict.ker ≤ b.ker := by
    rw [ker_rangeRestrict]
    intro c hc
    have h := mem_ker.mp hc
    have h₁ := hb c (by simp [h])
    have h₂ := hb (-c) (by simp [h])
    rw [map_neg] at h₂
    exact mem_ker.mpr (by linarith)
  have hs : Function.Surjective T.rangeRestrict := range_eq_top.mp T.range_rangeRestrict
  let f : (I → ℝ) →ₗ.[ℝ] ℝ := ⟨T.range, T.rangeRestrict.liftOfSurjective hs ⟨b,hk⟩⟩
  have hf (c : Y → ℝ) : f (T.rangeRestrict c) = b c := equivOfSurjective_apply hs hk
  have hp : ∀ x : f.domain, (x : I → ℝ) ∈ C → 0 ≤ f x := by
    intro x
    obtain ⟨c,rfl⟩ := hs x
    intro hx; rw [hf]
    exact hb c fun i => if hi : 0 < u i then hx i hi else hz c i hi
  have hd : ∀ y, ∃ x : f.domain, (x : I → ℝ) + y ∈ C := by
    intro y
    let r := fun i => |y i| / u i
    let t := ∑ i, r i
    refine ⟨T.rangeRestrict (t • (fun _ => 1)), ?_⟩
    intro i hi
    have h : r i ≤ t := single_le_sum (f := r)
      (fun j _ => div_nonneg (abs_nonneg _) (hu j)) (mem_univ i)
    change 0 ≤ T (t • (fun _ => 1)) i + y i
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    change 0 ≤ t * u i + y i
    linarith [(div_le_iff₀ hi).mp h, neg_le_abs (y i)]
  obtain ⟨g, hg, hg'⟩ := riesz_extension C f hp hd
  exact ⟨g, fun c => (hg (T.rangeRestrict c)).trans (hf c), fun z h => hg' z (fun i _ => h i)⟩

/-- Homogeneous Farkas on a nonnegative array. `c` ranges over signed combinations. -/
theorem array_farkas (A : I → Y → ℝ) (b : Y → ℝ) (hA : ∀ i y, 0 ≤ A i y)
    (hb : ∀ c : Y → ℝ, (∀ i, 0 ≤ ∑ y, c y * A i y) → 0 ≤ ∑ y, c y * b y) :
    ∃ p : I → ℝ, (∀ i, 0 ≤ p i) ∧ ∀ y, b y = ∑ i, p i * A i y := by
  classical
  let dot (a : Y → ℝ) : (Y → ℝ) →ₗ[ℝ] ℝ := {
    toFun c := ∑ y, c y * a y
    map_add' c d := by simp [add_mul, sum_add_distrib]
    map_smul' t c := by simp [mul_sum, mul_assoc] }
  let T : (Y → ℝ) →ₗ[ℝ] (I → ℝ) := LinearMap.pi (fun i => dot (A i))
  obtain ⟨g,hg,hp⟩ := positive_extension T (dot b)
    (fun c hc i => sum_nonneg fun y _ => mul_nonneg (hc y) (hA i y)) hb
  refine ⟨fun i => g (Pi.single i 1), fun i => hp _ (fun j => by simp [Pi.single_apply]; split <;> simp), ?_⟩
  intro y
  have he : T (Pi.single y 1) = ∑ i, (A i y) • (Pi.single i (1:ℝ) : I → ℝ) := by
    funext j
    change ∑ z, (Pi.single y 1 : Y → ℝ) z * A j z = _
    simp [Pi.single_apply, Finset.sum_apply, ite_mul, mul_ite]
  have h := hg (Pi.single y 1)
  rw [he, map_sum] at h
  simpa [dot, Pi.single_apply, ite_mul, mul_comm] using h.symm

/-- A common polyhedron in homogeneous coordinates. The affine slice is `height z = 1`.
Additional equations can be absorbed in `V` by restricting to their homogeneous kernel.
The objective slack is `obj x`; the same point `point y` is used for every row. -/
structure Formulation (M : X → Y → ℝ) (I V : Type) [AddCommGroup V] [Module ℝ V] where
  height : V →ₗ[ℝ] ℝ
  ineq : I → V →ₗ[ℝ] ℝ
  obj : X → V →ₗ[ℝ] ℝ
  point : Y → V
  normalized : ∀ y, height (point y) = 1
  feasible : ∀ i y, 0 ≤ ineq i (point y)
  realize : ∀ x y, obj x (point y) = M x y
  valid : ∀ x z, height z = 1 → (∀ i, 0 ≤ ineq i z) → 0 ≤ obj x z

namespace Formulation
variable [AddCommGroup V] [Module ℝ V] {M : X → Y → ℝ} (P : Formulation M I V)

omit [Fintype I] [Fintype Y] in
lemma homogeneous [Nonempty Y] (x : X) (z : V) (ht : 0 ≤ P.height z)
    (hz : ∀ i, 0 ≤ P.ineq i z) : 0 ≤ P.obj x z := by
  rcases ht.eq_or_lt with he|hp
  · obtain ⟨y⟩ := ‹Nonempty Y›
    let w := P.point y
    have hw := P.valid x w (P.normalized y) (fun i => P.feasible i y)
    by_contra! h
    let a := (P.obj x w + 1) / (-P.obj x z)
    have ha : 0 ≤ a := div_nonneg (by linarith) (by linarith)
    have hv := P.valid x (w + a • z) (by simp [w, P.normalized, ← he])
      (fun i => by rw [map_add, map_smul, smul_eq_mul]; exact add_nonneg (P.feasible i y) (mul_nonneg ha (hz i)))
    rw [map_add, map_smul, smul_eq_mul] at hv
    have ht' : a * (-P.obj x z) = P.obj x w + 1 := div_mul_cancel₀ _ (by linarith)
    linarith
  · have hv := P.valid x ((P.height z)⁻¹ • z) (by simp [hp.ne'])
      (fun i => by rw [map_smul, smul_eq_mul]; exact mul_nonneg (by positivity) (hz i))
    rw [map_smul, smul_eq_mul] at hv
    exact nonneg_of_mul_nonneg_right hv (by positivity)

include P in
theorem factorize [Nonempty Y] : RankLE M (Fintype.card I + 1) := by
  let L : Option I → V →ₗ[ℝ] ℝ := fun i => Option.elim i P.height P.ineq
  let A := fun i y => L i (P.point y)
  have ha (i : Option I) (y : Y) : 0 ≤ A i y := by
    cases i with
    | none => change 0 ≤ P.height (P.point y); rw [P.normalized]; norm_num
    | some i => exact P.feasible i y
  have h (x : X) (c : Y → ℝ) (hc : ∀ i, 0 ≤ ∑ y, c y * A i y) : 0 ≤ ∑ y, c y * M x y := by
    let z := ∑ y, (c y) • P.point y
    have hl (i) : 0 ≤ L i z := by simpa [z, A, map_sum] using hc i
    simpa [z, map_sum, P.realize] using P.homogeneous x z (hl none) (fun i => hl (some i))
  choose p hp he using fun x => array_farkas A (M x) ha (h x)
  exact ⟨Option I, inferInstance, by simp, ⟨⟨fun i x => p x i, A, fun i x => hp x i, ha, he⟩⟩⟩

include P in
theorem size [Nonempty Y] {B : ℝ} (h : RankLB M B) : B ≤ (Fintype.card I : ℝ) + 1 := by
  simpa using h _ P.factorize
end Formulation

omit [Fintype I] [Fintype Y] in
/-- Pull a target LP back along an exact reduction. One new nonnegative variable
per residual term suffices; a nonnegative constant offset uses the height for free.
In particular the new point `(P.point (E y), fun j => F.right j y)` is independent
of the instance. Unlike the rank argument this construction has no extra `+1`. -/
theorem Formulation.pullback {Z J : Type} [Fintype J] [AddCommGroup V] [Module ℝ V]
    {S N : X → Y → ℝ} {T : X → Z → ℝ} (P : Formulation T I V) (E : Y → Z)
    (F : Factorization N J) {a b k : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hk : 0 ≤ k)
    (he : ∀ x y, a * S x y = b * T x (E y) + N x y + k) :
    Nonempty (Formulation S (I ⊕ J) (V × (J → ℝ))) := by
  let fst := LinearMap.fst ℝ V (J → ℝ)
  let coord := fun j : J => (LinearMap.proj j : (J → ℝ) →ₗ[ℝ] ℝ).comp (LinearMap.snd ℝ V (J → ℝ))
  refine ⟨{ height := P.height.comp fst
            ineq := Sum.elim (fun i => (P.ineq i).comp fst) coord
            obj := fun x => a⁻¹ • (b • (P.obj x).comp fst +
              (∑ j, F.left j x • coord j) + k • P.height.comp fst)
            point := fun y => (P.point (E y), fun j => F.right j y)
            normalized := fun y => P.normalized _
            feasible := ?_
            realize := ?_
            valid := ?_ }⟩
  · rintro (i|j) y
    · exact P.feasible i _
    · exact F.right_nn j y
  · intro x y
    simp only [fst, coord, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply,
      fst_apply, snd_apply, proj_apply, LinearMap.sum_apply, smul_eq_mul, P.realize,
      P.normalized, mul_one, ← F.expand, ← he, inv_mul_cancel_left₀ ha.ne']
  · intro x z hh hz
    have ho := P.valid x z.1 hh (fun i => hz (.inl i))
    have hj (j : J) : 0 ≤ coord j z := hz (.inr j)
    simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sum_apply, smul_eq_mul, hh]
    exact mul_nonneg (by positivity) (add_nonneg (add_nonneg (mul_nonneg hb ho)
      (sum_nonneg fun j _ => mul_nonneg (F.left_nn j x) (hj j))) (by simpa using hk))
end LPPCP

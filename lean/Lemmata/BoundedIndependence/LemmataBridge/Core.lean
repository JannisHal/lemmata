module

public import Lemmata.ExtendedFormulations.Main
public import Lemmata.BoundedIndependence.LPPCP.Source
public import Lemmata.BoundedIndependence.LPPCP.Frontier.Models

/-! Optional compatibility with the Lemmata extended-formulation core.
`RankLE` counts nonnegative summands. `Requires` counts inequalities,
so its exact counterpart is `lpRank`, not `nonnegRank`. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open LPPCP Lemmata.ExtendedFormulations
namespace LemmataBridge
variable {X Y I V : Type} {M : Matrix X Y ℝ} {a : ℝ} {r : ℕ}

/-- The witness and infimum versions include the same boundary cases,
including a zero budget and a matrix with no finite factorization. -/
theorem rankLE_iff : RankLE M r ↔ nonnegRank M ≤ r := by
  constructor
  · rintro ⟨J,inst,hj,⟨F⟩⟩
    have hf : IsNonnegFactorization M (fun x i => F.left i x) F.right :=
      ⟨fun x i => F.left_nn i x,F.right_nn,F.expand⟩
    exact hf.nonnegRank_le.trans (ENat.natCast_le_natCast.mpr hj)
  · intro h
    obtain ⟨T,U,ht,hu,he⟩ := nonnegRank_le_iff.mp h
    exact ⟨Fin r,inferInstance,by simp,⟨⟨fun i x => T x i,U,fun i x => ht x i,hu,he⟩⟩⟩

theorem rankLB_iff : RankLB M a ↔ (⌈a⌉₊ : ℕ∞) ≤ nonnegRank M := by
  constructor
  · intro h
    exact enat_le_of_forall_nat fun r hr => ENat.natCast_le_natCast.mpr
      (Nat.ceil_le.mpr (h r (rankLE_iff.mpr hr)))
  · intro h r hr
    exact Nat.ceil_le.mp (ENat.natCast_le_natCast.mp (h.trans (rankLE_iff.mp hr)))

/-- The height slice becomes a free affine equation, without an extra inequality. -/
theorem formulation_rank [Fintype I] [AddCommGroup V] [Module ℝ V]
    (P : Formulation M I V) : lpRank M ≤ Fintype.card I := by
  let L := zeroLocus (fun _ : Unit => P.height.toAffineMap - AffineMap.const ℝ V 1)
  have height (z : V) : z ∈ L ↔ P.height z = 1 := by
    change (∀ _ : Unit, P.height z - 1 = 0) ↔ _
    simp [sub_eq_zero]
  have hw : IsLPFormulation M L (fun i => (P.ineq i).toAffineMap) P.point
      (fun x => (P.obj x).toAffineMap) := by
    exact ⟨fun y => ⟨(height _).mpr (P.normalized y),fun i => P.feasible i y⟩,
      fun x z hz => P.valid x z ((height _).mp hz.1) hz.2,P.realize⟩
  obtain ⟨_,_,hf⟩ := formulation_factorization _ _ _ _ _ hw
  exact hf.lpRank_le

/-- The free nonnegative shift in a Lemmata factorization multiplies height. -/
theorem of_lpRank (h : lpRank M ≤ r) :
    Nonempty (Formulation M (Fin r) (ℝ × (Fin r → ℝ))) := by
  obtain ⟨T,U,μ,ht,hu,hm,he⟩ := lpRank_le_iff.mp h
  let t := LinearMap.fst ℝ ℝ (Fin r → ℝ)
  let z (i : Fin r) := (LinearMap.proj i : (Fin r → ℝ) →ₗ[ℝ] ℝ).comp
    (LinearMap.snd ℝ ℝ (Fin r → ℝ))
  refine ⟨{
    height := t
    ineq := z
    obj := fun x => (∑ i, T x i • z i) + μ x • t
    point := fun y => (1,fun i => U i y)
    normalized := fun _ => rfl
    feasible := hu
    realize := ?_
    valid := ?_}⟩
  · intro x y
    simp [LinearMap.sum_apply,z,t,he]
  · intro x v hv hn
    simp only [LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,hv,mul_one]
    exact add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (ht x i) (hn i)) (hm x)

/-- Exact compatibility, even for arbitrary vector spaces in the local model. -/
theorem requires_iff : Requires M a ↔ (⌈a⌉₊ : ℕ∞) ≤ lpRank M := by
  constructor
  · intro h
    apply enat_le_of_forall_nat
    intro r hr
    obtain ⟨P⟩ := of_lpRank hr
    apply ENat.natCast_le_natCast.mpr
    exact Nat.ceil_le.mpr (by simpa using h _ _ P)
  · intro h I V _ _ _ P
    exact Nat.ceil_le.mp (ENat.natCast_le_natCast.mp (h.trans (formulation_rank P)))

/-- Rows are precisely the sound instances, not all instances. -/
theorem fcLP_iff {τ : ℝ} (hτ : τ ≠ 0) (f : X → Y → ℝ) (C Sd : X → ℝ) :
    Requires (problemSlack τ f C Sd) a ↔ (⌈a⌉₊ : ℕ∞) ≤ fcLP τ f C Sd := by
  rw [(problem_factorization τ hτ f C Sd).1, requires_iff]

/-- When every row is sound, selecting the original row names recovers
all local slacks. Both minimization and maximization use this map. -/
theorem allRows_fcLP {τ : ℝ} (hτ : τ ≠ 0) (f : X → Y → ℝ) (C Sd : X → ℝ)
    (sound : ∀ x, IsSoundInstance τ f Sd x)
    (h : Requires (fun x y => τ * (C x - f x y)) a) :
    (⌈a⌉₊ : ℕ∞) ≤ fcLP τ f C Sd := by
  let row : X → {x // IsSoundInstance τ f Sd x} := fun x => ⟨x,sound x⟩
  rw [(problem_factorization τ hτ f C Sd).1]
  exact ((requires_iff (M := (problemSlack τ f C Sd).submatrix row id)).mp h).trans
    (rank_submatrix _ row id).2

/-- The exact strong-reduction interface also transfers a PSD rank bound.
The two factor budgets can use different finite witness types. -/
theorem represents_psd {S G : Matrix X Y ℝ} {scalar : Bool}
    (h : Frontier.Represents S G scalar r) : psdRank S ≤ r * psdRank G + r := by
  obtain ⟨P,R,hp,hr,_,he⟩ := h
  have hp' := (semidefinite_le_linear (P : Matrix X Y ℝ)).1.trans (rankLE_iff.mp hp)
  have hr' := (semidefinite_le_linear (R : Matrix X Y ℝ)).1.trans (rankLE_iff.mp hr)
  have hs : S = Matrix.hadamard (Matrix.of P) G + Matrix.of R := by ext x y; exact he x y
  rw [hs]
  exact (psdRank_add _ _).1.trans (add_le_add ((psdRank_hadamard _ _).trans
    (mul_le_mul_of_nonneg_right hp' zero_le)) hr')

/-- In particular, a low PSD rank target limits the source's real SDP size. -/
theorem represents_fcSDP {τ : ℝ} (hτ : τ ≠ 0) (f : X → Y → ℝ) (C Sd : X → ℝ)
    {G : Matrix {x // IsSoundInstance τ f Sd x} Y ℝ} {scalar : Bool}
    (h : Frontier.Represents (problemSlack τ f C Sd) G scalar r) :
    fcSDP τ f C Sd ≤ r * psdRank G + r := by
  rw [(problem_factorization τ hτ f C Sd).2]
  exact (sdpRank_bounds _).1.trans (represents_psd h)

end LemmataBridge

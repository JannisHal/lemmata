module

public import Lemmata.RLModelMismatch.Proof.Nonlinear

@[expose] public section

namespace Lemmata.RLModelMismatch
open scoped RealInnerProductSpace
noncomputable section

namespace Exploration
variable {S : Type*} [Fintype S] (E : Exploration S)

lemma scale_inner (x y : StateValues S) :
    ⟪E.scale x, E.scale y⟫ = ∑ i, E.weight i * (x i * y i) := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  change ⟪Real.sqrt (E.weight i) * x i, Real.sqrt (E.weight i) * y i⟫ = _
  change Real.sqrt (E.weight i) * y i * (Real.sqrt (E.weight i) * x i) = _
  linear_combination x i * y i * Real.sq_sqrt (E.pos i).le

/-- Finite-law identities for the corrected nonlinear GTD2 and TDC directions.
`r` is the mean residual, `dv` the current feature in a parameter direction, `z`
the derivative of the discounted target, `g` the fitted residual, and `dg` the
change in the features applied to the frozen weight. The next-state random
quantities `d` (TD error) and `b` (target derivative) may be dependent. -/
theorem corrected_directions (K : Submodule ℝ (StateValues S)) (r dv z g dg : StateValues S)
    (hfit : E.project K r = g) (htan : dv ∈ K) (P d b : S → StateValues S)
    (hp : ∀ i, IsProbabilityRow (P i)) (hd : ∀ i, rowDot (P i) (d i) = r i)
    (hb : ∀ i, rowDot (P i) (b i) = z i) : (
    let L := -(⟪E.scale (z - dv), E.scale g⟫ + ⟪E.scale (r - g), E.scale dg⟫)
    (∑ i, E.weight i * ∑ j, P i j * ((dv i - b i j) * g i - (d i j - g i) * dg i)) = L ∧
    (∑ i, E.weight i * ∑ j, P i j * (d i j * dv i - b i j * g i - (d i j - g i) * dg i)) = L) := by
  have ho : ⟪E.scale (r - g), E.scale dv⟫ = 0 := by
    rw [map_sub, ← hfit, project, LinearEquiv.apply_symm_apply]
    exact Submodule.starProjection_inner_eq_zero _ _ ⟨dv, htan, rfl⟩
  rw [E.scale_inner] at ho
  have hm (i : S) (x y u : ℝ) :
      (∑ j, P i j * (x + y * d i j + u * b i j)) = x + y * r i + u * z i := by
    calc
      _ = ∑ j, (P i j * x + y * (P i j * d i j) + u * (P i j * b i j)) := by
        apply Finset.sum_congr rfl; intros; ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
          ← Finset.mul_sum, (hp i).2, one_mul, ← hd i, ← hb i]
        rfl
  dsimp only
  rw [E.scale_inner, E.scale_inner, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  constructor
  · apply Finset.sum_congr rfl
    intro i _
    rw [show (fun j => P i j * ((dv i - b i j) * g i - (d i j - g i) * dg i)) =
        fun j => P i j * ((dv i * g i + g i * dg i) + (-dg i) * d i j + (-g i) * b i j) by
          funext j; ring, hm, Pi.sub_apply, Pi.sub_apply]
    ring
  · refine (show _ = _ + ∑ i, E.weight i * ((r - g) i * dv i) from ?_).trans
      (by rw [ho, add_zero])
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [show (fun j => P i j * (d i j * dv i - b i j * g i - (d i j - g i) * dg i)) =
        fun j => P i j * (g i * dg i + (dv i - dg i) * d i j + (-g i) * b i j) by
          funext j; ring, hm, Pi.sub_apply, Pi.sub_apply]
    ring

end Exploration

namespace NonlinearExample

/- Two uniform transition rows, uniform weights, costs (0, 1/2), discount 1/2,
no uncertainty. Tangent vector (2t,1). `coeff` projects the target, not the residual. -/
def v₁ (t : ℝ) := 1 + t^2
def v₂ (t : ℝ) := 1 + t
def nextTerm (t : ℝ) := (v₁ t + v₂ t) / 4
def coeff (t : ℝ) := (2*t * nextTerm t + (1/2 + nextTerm t)) / ((2*t)^2 + 1)
def shownLoss (t : ℝ) := ((v₁ t - 2*t * coeff t)^2 + (v₂ t - coeff t)^2) / 2
def gram (t : ℝ) := ((2*t)^2 + 1)/2
def moment (t : ℝ) := ((nextTerm t - v₁ t)*(2*t) + (1/2 + nextTerm t - v₂ t)) / 2

/-- Equations (119) and (120) disagree at zero even with an everywhere positive Gram scalar. -/
theorem losses : (∀ t, 0 < gram t) ∧ shownLoss 0 = 1/2 ∧ moment 0 ^ 2 / gram 0 = 0 := by
  refine ⟨fun _ => by unfold gram; positivity, ?_⟩
  norm_num [shownLoss, moment, gram, coeff, nextTerm, v₁, v₂]

/-- Scalar fast update and unprojected nonlinear GTD2 update from (124)-(125).
The support and its derivative vanish. A projection fixing 0 has no effect here. -/
def step (a b t w : ℝ) (i j : Bool) : ℝ × ℝ :=
  let val (k : Bool) := if k then v₂ t else v₁ t
  let φ (k : Bool) := if k then 1 else 2*t
  let hess : ℝ := if i then 0 else 2
  let td : ℝ := (if i then 1/2 else 0) + val j / 2 - val i
  let h := (td - φ i * w) * hess * w
  (t + a * ((φ i - φ j / 2) * (φ i * w) - h), w + b * (td - φ i*w)*φ i)

/-- A nonstationary point for (119) where both updates freeze for every sample. -/
theorem frozen : HasDerivAt shownLoss (-2) 0 ∧ ∀ a b i j, step a b 0 0 i j = (0,0) := by
  refine ⟨?_, fun a b i j => ?_⟩
  · have ht := hasDerivAt_id' (0 : ℝ)
    have ha : HasDerivAt v₁ 0 0 := by
      have h := (ht.pow 2).const_add 1
      change HasDerivAt v₁ _ 0 at h
      norm_num at h
      exact h
    have hb : HasDerivAt v₂ 1 0 := ht.const_add 1
    have hc : HasDerivAt nextTerm (1/4) 0 := by simpa only [zero_add] using! (ha.add hb).div_const 4
    have hd := ht.const_mul 2
    have he := ((hd.mul hc).add (hc.const_add (1/2))).div ((hd.pow 2).add_const 1) (by norm_num)
    have hf := (((ha.sub (hd.mul he)).pow 2).add ((hb.sub he).pow 2)).div_const 2
    change HasDerivAt shownLoss _ 0 at hf
    norm_num [nextTerm, v₁, v₂] at hf
    exact hf
  · cases i <;> cases j <;> norm_num [step, v₁, v₂]

/-- Corollary 4.7. One state, cost and discount 1/2, identity parametrization,
no uncertainty. At parameter 0 the linear GTD2 (115) and nonlinear TDC (126)
directions both vanish for any fast weight; the actual loss derivative is -1/2. -/
theorem printed_updates (w : ℝ) :
    ((1 : ℝ) - 1/2 * 0 - 1) * (1*w) = 0 ∧
    (1/2 : ℝ) * 1 - 1/2 * 1 - 1/2 * 0 * (1*w) - 0 = 0 ∧
    HasDerivAt (fun t : ℝ => (t - (1/2 + t/2))^2) (-(1/2)) 0 := by
  have ht := hasDerivAt_id' (0 : ℝ)
  have he := (ht.sub ((ht.div_const 2).const_add (1/2))).pow 2
  refine ⟨by ring, by ring, ?_⟩
  norm_num at he
  exact he

end NonlinearExample
end
end Lemmata.RLModelMismatch

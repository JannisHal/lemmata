module

public import Lemmata.RiemannianMinMax.Proof.Ramma.FirstOrder
public import Mathlib.Probability.Distributions.Uniform

@[expose] public section

namespace Lemmata.RiemannianMinMax.Ramma

open Lemmata.Riemannian Lemmata.RiemannianGD Lemmata.RiemannianAcceleration MeasureTheory
open scoped ENNReal

noncomputable section Uniform

private theorem uniform {n : ℕ} (hn : 0 < n) {bad : ℕ → Prop} [DecidablePred bad]
    (hc : 3 * ((Finset.range n).filter bad).card ≤ n) {S : Set ℕ}
    (hs : ∀ i < n, ¬bad i → i ∈ S) : (
    let P := Measure.uniformOfFinset (Finset.range n)
    IsProbabilityMeasure P ∧ 2/3 ≤ P S) := by
  classical
  intro P
  have hn' : (n : ℝ≥0∞) ≠ 0 := by positivity
  constructor
  · rw [isProbabilityMeasure_iff,Measure.uniformOfFinset_apply]
    simp [ENNReal.div_self hn' (ENNReal.natCast_ne_top n)]
  rw [Measure.uniformOfFinset_apply,Finset.card_range]
  have he := Finset.card_filter_add_card_filter_not (s := Finset.range n) bad
  rw [Finset.card_range] at he
  have hh : ((Finset.range n).filter (fun k => ¬bad k)).card ≤ ((Finset.range n).filter (· ∈ S)).card :=
    Finset.card_le_card (fun i hi => by
      obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨h₁,hs i (Finset.mem_range.mp h₁) h₂⟩)
  have h : 2*n ≤ ((Finset.range n).filter (· ∈ S)).card * 3 := by omega
  rw [ENNReal.le_div_iff_mul_le (.inl hn') (.inl (ENNReal.natCast_ne_top _)),
    div_eq_mul_inv,mul_right_comm,← div_eq_mul_inv,ENNReal.div_le_iff (by norm_num) (by norm_num)]
  exact_mod_cast h

variable {M N : Type*} [MetricSpace M] [MetricSpace N]
  {T : M → Type*} [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)]
  [GeodesicSpace M T] {S : N → Type*} [∀ y, NormedAddCommGroup (S y)]
  [∀ y, InnerProductSpace ℝ (S y)] [GeodesicSpace N S] {D ξ : ℝ}

private theorem sample_of_count {A : Domain M D ξ} {f : M → ℝ} {γ ρ ε : ℝ}
    (hγ : 0 < γ) (hν : 0 < γ⁻¹-ρ) (hf : StronglyGeodesicallyConvexOn A.X f (-ρ))
    (hl : LowerSemicontinuousOn f A.X) {n : ℕ} (hn : 0 < n) {x p : ℕ → M}
    (hx : ∀ k ≤ n, x k ∈ A.X) (hp : ∀ k < n, IsProximalPoint A.X f γ (x k) (p k))
    (hc : 3 * ((Finset.range n).filter (fun k => ε < ‖-(γ⁻¹ • logMap (x k) (p k))‖)).card ≤ n) : (
    let P := Measure.uniformOfFinset (Finset.range n)
    let m := moreauEnvelope A.X f γ
    IsProbabilityMeasure P ∧ 2/3 ≤ P {k | k < n ∧ x k ∈ A.X ∧ ∃ g : T (x k), LogGradient m (x k) g ∧ ‖g‖ ≤ ε}) := by
  refine uniform hn hc (fun k hk hgood => ?_)
  have hmem := hx k hk.le
  exact ⟨hk,hmem,_,log_gradient (A := A) hγ hν hf hl hmem (hp k hk),le_of_not_gt hgood⟩

/-- **Theorem 34.** A nonempty inexact proximal run with a comparison
against each feasible point suffices. Exact minimizers are not inputs. -/
theorem prox_sample {A : Domain M D ξ} {f : M → ℝ} {γ ρ σ ε lower : ℝ}
    (hγ : 0 < γ) (hν : 0 < γ⁻¹-ρ) (hε : 0 < ε) (hf : StronglyGeodesicallyConvexOn A.X f (-ρ))
    (hl : LowerSemicontinuousOn f A.X) (hfloor : ∀ y ∈ A.X, lower ≤ f y)
    {n : ℕ} (hn : 0 < n) {x : ℕ → M} (hx : x 0 ∈ A.X)
    (hrun : ∀ k < n, x (k+1) ∈ A.X ∧ ∀ y ∈ A.X, proxValue f γ (x k) (x (k+1)) ≤ proxValue f γ (x k) y + σ)
    (hN : 24*(f (x 0)-lower) ≤ γ*n*ε^2) (hσ : 24*σ*(γ+(γ⁻¹-ρ)⁻¹) ≤ (γ*ε)^2) : (
    let P := Measure.uniformOfFinset (Finset.range n)
    let m := moreauEnvelope A.X f γ
    IsProbabilityMeasure P ∧ 2/3 ≤ P {k | k < n ∧ x k ∈ A.X ∧ ∃ g : T (x k), LogGradient m (x k) g ∧ ‖g‖ ≤ ε}) := by
  choose p hp using fun k => lower_prox (A := A) hl ⟨_,hx⟩ γ (x k)
  have hm (k : ℕ) (hk : k ≤ n) : x k ∈ A.X := by
    cases k with
    | zero => exact hx
    | succ k => exact (hrun _ (Nat.lt_of_succ_le hk)).1
  refine sample_of_count (A := A) hγ hν hf hl hn hm (fun k _ => hp k) ?_
  rw [weak_prox_count_log_norm hγ]
  exact weak_prox_stationarity_budget A.geom.2.1 le_rfl A.cvx hγ hν hε hf hfloor hx
    (fun k hk => ⟨hp k,(hrun k hk).1,(hrun k hk).2 _ (hp k).1⟩) hN hσ

/-- The uniform law on indices of the actual weak run gives a small first-order
vector of the Moreau envelope with probability at least two thirds. The path
and its charge are independent of the selected index. -/
theorem weak_sample [HasExpMap M T] [HasExpMap N S] {A : Domain M D ξ} {B : Domain N D ξ}
    {F : Game T S} (h : Regular A B F) {ρ : ℝ} (ha : F.a.μ = -ρ) (hb : 0 < F.b.μ)
    {γ η Δ ε : ℝ} (hγ : 0 < γ) (hη : 0 < η) (hν : 0 < γ⁻¹ - ρ)
    (hw : 4*F.cross^2 ≤ (-ρ+γ⁻¹)*(F.b.μ+η⁻¹)) (hε : 0 < ε)
    {s : M} {t : N} (hs : s ∈ A.X) (ht : t ∈ B.X)
    (hΔ : ∀ x ∈ A.X, upperValue B.X F.f s - upperValue B.X F.f x ≤ Δ) : (
    let n := weakRounds γ Δ ε
    let r := weakPath A B F hγ hη ρ ε s t
    let x := fun k => (r k).1
    let P := Measure.uniformOfFinset (Finset.range n)
    let m := moreauEnvelope A.X (upperValue B.X F.f) γ
    (r n).2 = weakCost A B F hγ hη ρ Δ ε ∧ IsProbabilityMeasure P ∧
      2/3 ≤ P {k | k < n ∧ x k ∈ A.X ∧ ∃ g : T (x k), LogGradient m (x k) g ∧ ‖g‖ ≤ ε}) := by
  intro n r x P m
  obtain ⟨hn,hcost,hx,p,hp,hcard⟩ := weakPath_spec h ha hb hγ hη hν hw hε hs ht hΔ
  have hsc := Proof.upper_value_strongly_convex A.X B.X F.f F.a.μ ⟨_,ht⟩ h.upper
    (fun _ hv => (h.x _ hv).strong.stronglyGeodesicallyConvexOn A.cvx)
  rw [ha] at hsc
  exact ⟨hcost,sample_of_count (A := A) hγ hν hsc (h.lower ⟨_,ht⟩) hn hx hp hcard⟩

end Uniform
end Lemmata.RiemannianMinMax.Ramma

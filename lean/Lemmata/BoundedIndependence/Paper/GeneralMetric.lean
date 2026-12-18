module

public import Lemmata.BoundedIndependence.Paper.TourSDP
public import Mathlib

/-!
# Theorem 9.1 of the companion paper for general symmetric metrics

A common formulation for all symmetric metrics restricts to one for the `(1,2)`-metrics: the
`(1,2)`-metrics are metrics, a tour has the same length in both, and the shortest tour is the
same. So the lower bounds of `Paper.pcp_tsp_sdp` hold for general symmetric metric TSP. For the
restriction we use a general lemma: formulation complexity can only drop when the instances are
pulled back along a map that preserves the objective and the guarantees.
-/

@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence
open Finset Lemmata.ExtendedFormulations
open Real (exp)

namespace Paper

section Comap
variable {Inst Inst' Sol : Type} {τ : ℝ} {val : Inst → Sol → ℝ} {val' : Inst' → Sol → ℝ}
  {C Sd : Inst → ℝ} {C' Sd' : Inst' → ℝ} (g : Inst → Inst')

lemma sound_comap (hv : ∀ f s, val' (g f) s = val f s) (hS : ∀ f, Sd' (g f) = Sd f) {f : Inst}
    (h : IsSoundInstance τ val Sd f) : IsSoundInstance τ val' Sd' (g f) := by
  intro s; rw [hv, hS]; exact h s

/-- Linear formulation complexity does not increase under pulling back the instances. -/
theorem fcLP_comap (hv : ∀ f s, val' (g f) s = val f s) (hC : ∀ f, C' (g f) = C f)
    (hS : ∀ f, Sd' (g f) = Sd f) : fcLP τ val C Sd ≤ fcLP τ val' C' Sd' := by
  unfold fcLP
  refine le_iInf₂ fun r ⟨d, L, s, p, w, h⟩ => iInf₂_le r ⟨d, L, s, p, fun f => w (g f), h.1,
    fun f hf => ?_⟩
  obtain ⟨h1, h2⟩ := h.2 (g f) (sound_comap g hv hS hf)
  exact ⟨fun t => (h1 t).trans (hv f t), fun x hx => (h2 x hx).trans_eq (by rw [hC])⟩

/-- Semidefinite formulation complexity does not increase under pulling back the instances. -/
theorem fcSDP_comap (hv : ∀ f s, val' (g f) s = val f s) (hC : ∀ f, C' (g f) = C f)
    (hS : ∀ f, Sd' (g f) = Sd f) : fcSDP τ val C Sd ≤ fcSDP τ val' C' Sd' := by
  unfold fcSDP
  refine le_iInf₂ fun r ⟨d, L, G, p, w, h⟩ => iInf₂_le r ⟨d, L, G, p, fun f => w (g f), h.1,
    fun f hf => ?_⟩
  obtain ⟨h1, h2⟩ := h.2 (g f) (sound_comap g hv hS hf)
  exact ⟨fun t => (h1 t).trans (hv f t), fun x hx => (h2 x hx).trans_eq (by rw [hC])⟩
end Comap

/-- A symmetric metric on the cities. -/
structure Metric (V : Type) where
  d : V → V → ℝ
  diag : ∀ x, d x x = 0
  nonneg : ∀ x y, 0 ≤ d x y
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z

namespace Metric
variable {V : Type}

/-- A `(1,2)`-metric is a metric. -/
def ofMetric12 (d : LPPCP.TSP.Metric12 V) : Metric V where
  d := d.d
  diag := d.diag
  nonneg x y := by
    by_cases h : x = y
    · rw [h, d.diag]
    · exact (d.pos x y h).le
  symm := d.symm
  triangle := d.triangle

variable [Fintype V]

/-- The length of a tour. -/
def length (d : Metric V) (T : LPPCP.TSP.Tour V) : ℝ := ∑ x, d.d x (T.val x)

/-- The length of a shortest tour. -/
def opt (d : Metric V) : ℝ := ⨅ T : LPPCP.TSP.Tour V, length d T

lemma length_ofMetric12 (d : LPPCP.TSP.Metric12 V) (T : LPPCP.TSP.Tour V) :
    length (ofMetric12 d) T = LPPCP.TSP.length d T := rfl

lemma opt_ofMetric12 (d : LPPCP.TSP.Metric12 (Fin N)) :
    opt (ofMetric12 d) = tourOpt d := rfl

end Metric

/-- A common `α`-approximate linear program for symmetric metric TSP on the cities `V`, in the
format of `LPPCP.TSP.ApproxLP`. -/
structure MetricLP (V : Type) [Fintype V] (α : ℝ) (I J E : Type)
    [AddCommGroup E] [Module ℝ E] where
  ineq : I → E →ᵃ[ℝ] ℝ
  eqn : J → E →ᵃ[ℝ] ℝ
  point : LPPCP.TSP.Tour V → E
  obj : Metric V → E →ᵃ[ℝ] ℝ
  feasible : ∀ i T, 0 ≤ ineq i (point T)
  satisfies : ∀ j T, eqn j (point T) = 0
  realize : ∀ d T, obj d (point T) = Metric.length d T
  approx : ∀ d z, (∀ i, 0 ≤ ineq i z) → (∀ j, eqn j z = 0) →
    ∃ T : LPPCP.TSP.Tour V, Metric.length d T ≤ α * obj d z

/-- Every common `α`-approximate linear program for metric TSP on `N` cities has at least `B`
inequalities. -/
def MetricNeeds (N : ℕ) (α B : ℝ) : Prop :=
  ∀ (I J E : Type) [Fintype I] [AddCommGroup E] [Module ℝ E],
    MetricLP (Fin N) α I J E → B ≤ Fintype.card I

lemma MetricNeeds.of_needs {N : ℕ} {α B : ℝ} (h : LPPCP.TSP.Needs N α B) : MetricNeeds N α B := by
  intro I J E _ _ _ P
  exact h I J E
    { ineq := P.ineq, eqn := P.eqn, point := P.point,
      obj := fun d => P.obj (Metric.ofMetric12 d), feasible := P.feasible,
      satisfies := P.satisfies, realize := fun d T => P.realize _ T,
      approx := fun d z hz hz' => P.approx (Metric.ofMetric12 d) z hz hz' }

/-- **Theorem 9.1 of the companion paper, with general symmetric metric TSP.** For symmetric
`(1,2)`-TSP (the bounds of `Paper.pcp_tsp_sdp`) and for TSP on all symmetric metrics, common
`α`-approximate linear programs have at least `exp(κ m^(41/44))` inequalities and `α`-approximate
semidefinite formulations have size at least `exp(κ' m^(41/44))`, on `N` cities with
`m ≤ N ≤ poly(m)`, for every `1 ≤ α ≤ α₀`. -/
theorem pcp_tsp_metric : ∃ (L K d t B : ℕ) (α₀ κ κ' : ℝ), 0 < L ∧ 1 < α₀ ∧ 0 < κ ∧ 0 < κ' ∧
    ∀ᶠ n : ℕ in Filter.atTop,
      let m := L*n
      let M := LPPCP.sampleSize m (1/16)
      ∃ N : ℕ, m ≤ N ∧ N ≤ B*((1+d)*M*(M+1)^t*(K+1)) ∧
        ∀ α : ℝ, 1 ≤ α → α ≤ α₀ →
          LPPCP.TSP.Needs N α (exp (κ*(m:ℝ)^(41/44:ℝ))) ∧
          (⌈exp (κ'*(m:ℝ)^(41/44:ℝ))⌉₊ : ℕ∞) ≤
            fcSDP (-1) (fun (d : LPPCP.TSP.Metric12 (Fin N)) (T : LPPCP.TSP.Tour (Fin N)) =>
              LPPCP.TSP.length d T) (fun d => tourOpt d / α) tourOpt ∧
          MetricNeeds N α (exp (κ*(m:ℝ)^(41/44:ℝ))) ∧
          (⌈exp (κ'*(m:ℝ)^(41/44:ℝ))⌉₊ : ℕ∞) ≤
            fcSDP (-1) (fun (d : Metric (Fin N)) (T : LPPCP.TSP.Tour (Fin N)) => Metric.length d T)
              (fun d => Metric.opt d / α) Metric.opt := by
  obtain ⟨L, K, d, t, B, α₀, κ, κ', hL, hα₀, hκ, hκ', h⟩ := pcp_tsp_sdp
  refine ⟨L, K, d, t, B, α₀, κ, κ', hL, hα₀, hκ, hκ', ?_⟩
  filter_upwards [h] with n hn
  obtain ⟨N, h1, h2, h3⟩ := hn
  refine ⟨N, h1, h2, fun α hα hα' => ⟨(h3 α hα hα').1, (h3 α hα hα').2,
    MetricNeeds.of_needs (h3 α hα hα').1, ?_⟩⟩
  refine (h3 α hα hα').2.trans ?_
  exact fcSDP_comap Metric.ofMetric12 (fun f s => rfl) (fun f => rfl) (fun f => rfl)

end Paper

end Lemmata.BoundedIndependence

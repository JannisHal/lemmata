module

public import Lemmata.RLModelMismatch.Proof.Responses
public import Lemmata.RLModelMismatch.Proof.SampledQ

@[expose] public section

namespace Lemmata.RLModelMismatch.Uncertainty
open MeasureTheory Filter

variable {S A K : Type*} [Fintype S] [Fintype A] [Nonempty A] [Countable K]
  [MeasurableSpace S] [MeasurableSingletonClass S] {M : Simulator S A}
  (C : Uncertainty M) (b : S × K → K)

/-- The supersolution sandwich holds even for a policy that switches among
greedy actions according to its memory, including the entire past. -/
theorem supersolution_game {u : QTable S A} (hu : M.bellmanQ C.trueOffsets u ≤ u)
    (π : S × K → A) (hπ : ∀ h, u (h.1, π h) = greedyValues u h.1) (h : S × K) :
    greedyValues C.robustQ h.1 ≤ ⨆ τ, C.game b π τ h ∧
      (⨆ τ, C.game b π τ h) ≤ greedyValues u h.1 := by
  let v : S × K → ℝ := greedyValues u ∘ Prod.fst
  have hb (i) : |v i| ≤ ‖greedyValues u‖ := norm_le_pi_norm (greedyValues u) i.1
  obtain ⟨σ,hσ⟩ := exists_greedy C.robustQ
  obtain ⟨P,hP⟩ := C.trajectory_saddle b hσ
  obtain ⟨τ,hτ⟩ := C.nature_response b π
  rw [iSup, (hτ h).1.csSup_eq]
  refine ⟨((hP h).2 π).trans ((hτ h).1.2 ⟨fun _ => P, rfl⟩), ?_⟩
  apply (C.game_comparison b π τ v hb).1 _ h
  intro i
  exact (C.kernel_le (greedyValues u) _ _).trans ((hu (i.1, π i)).trans (hπ i).le)

/-- After almost every training run, every policy using actions greedy for any
sufficiently late tables has the same value guarantee on fresh trajectories.
The choice of table may depend on the state and on deployment history. -/
theorem sampled_q_deployment {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → S × A → S} {a : ℕ → ℝ}
    (hX : RowSampling μ ℱ M.nominal X) (ha : RobbinsMonro a) (q₀ : QTable S A)
    {β : ℝ} (hβ : 0 ≤ β) (hnear : C.MismatchBound β) (hk : M.discount * (1 + β) < 1) : (
    let q := (M.qOracle C.proxyOffsets).run a q₀ X
    let e := M.discount * β * ‖C.robustQ‖ / (1 - M.discount * (1 + β))
    ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ π : S × K → A,
      (∀ h, ∃ n ≥ N, q n ω (h.1, π h) = greedyValues (q n ω) h.1) →
      ∀ h, greedyValues C.robustQ h.1 ≤ (⨆ τ, C.game b π τ h) ∧
        (⨆ τ, C.game b π τ h) ≤ greedyValues C.robustQ h.1 + e) := by
  classical
  let u := C.proxyQ hβ hnear hk
  have hu : M.bellmanQ C.trueOffsets u ≤ u := by
    intro i
    exact (sub_nonneg.mp (C.bellmanQ_gap hβ hnear u i).1).trans
      (congrFun (C.proxyQ_fixed hβ hnear hk).eq i).le
  obtain ⟨he, ht⟩ := C.sampled_q_limit hX ha q₀ hβ hnear hk
  filter_upwards [ht] with ω hw
  obtain ⟨N,hN⟩ := eventually_atTop.mp hw.2
  refine ⟨N, fun π hπ h => ?_⟩
  have hg (i : S × K) : u (i.1, π i) = greedyValues u i.1 := by
    obtain ⟨n,hn,hi⟩ := hπ i
    obtain ⟨σ,hσ⟩ := exists_greedy ((M.qOracle C.proxyOffsets).run a q₀ X n ω)
    let ψ := fun s => if s = i.1 then π i else σ s
    have hψ : IsGreedy ψ ((M.qOracle C.proxyOffsets).run a q₀ X n ω) := by
      intro s
      by_cases hs : s = i.1
      · subst s; simpa [ψ] using hi
      · simpa [ψ,hs] using hσ s
    simpa [ψ] using (hN n hn ψ hψ).1 i.1
  obtain ⟨hl,hh⟩ := C.supersolution_game b hu π hg h
  refine ⟨hl, hh.trans ?_⟩
  rw [add_comm, ← sub_le_iff_le_add]
  apply (le_abs_self _).trans
  have hnorm := norm_le_pi_norm (greedyValues u - greedyValues C.robustQ) h.1
  rw [Pi.sub_apply, Real.norm_eq_abs] at hnorm
  exact hnorm.trans ((greedyValues_nonexpansive u C.robustQ).trans he)

end Lemmata.RLModelMismatch.Uncertainty

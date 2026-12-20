module

public import Lemmata.RLModelMismatch.Proof.Game
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

@[expose] public section

namespace Lemmata.RLModelMismatch.Uncertainty
open Function
open scoped BoundedContinuousFunction
noncomputable section

variable {S A K : Type*} [Fintype S] [Fintype A] {M : Simulator S A}

/-- The two response operators on the possibly infinite memory space satisfy the
same comparison: compare the two values at one common action and probability row. -/
private lemma bounded_solution (M : Simulator S A) (b : S × K → K) (T : (S × K → ℝ) → S × K → ℝ)
    (hc : ∀ u v h, ∃ a p, IsProbabilityRow p ∧
      T u h ≤ M.cost (h.1,a) + M.discount * rowDot p (u ∘ advance b h) ∧
      M.cost (h.1,a) + M.discount * rowDot p (v ∘ advance b h) ≤ T v h) :
    ∃ v B, (∀ h, |v h| ≤ B) ∧ T v = v := by
  let _ : TopologicalSpace (S × K) := ⊥
  let _ : DiscreteTopology (S × K) := ⟨rfl⟩
  have hd := M.discount_nonneg
  have gap (u v : S × K →ᵇ ℝ) (h) : T u h - T v h ≤ M.discount * dist u v := by
    obtain ⟨a,p,hp,h₁,h₂⟩ := hc u v h
    apply (sub_le_sub h₁ h₂).trans
    rw [add_sub_add_left_eq_sub, ← mul_sub, ← rowDot_sub_right]
    apply mul_le_mul_of_nonneg_left _ hd
    refine (le_abs_self _).trans ((abs_rowDot_le _ _).trans ?_)
    rw [rowL1_eq_one hp, one_mul]
    apply (pi_norm_le_iff_of_nonneg dist_nonneg).mpr
    intro j
    simpa only [Real.dist_eq, Pi.sub_apply, Real.norm_eq_abs, comp_apply] using
      (BoundedContinuousFunction.dist_coe_le_dist (f := u) (g := v) (advance b h j))
  have lip (u v : S × K →ᵇ ℝ) (h) : dist (T u h) (T v h) ≤ M.discount * dist u v := by
    rw [Real.dist_eq, abs_sub_le_iff]
    exact ⟨gap u v h, by rw [dist_comm]; exact gap v u h⟩
  have bound (u : S × K →ᵇ ℝ) (h) : ‖T u h‖ ≤ M.discount * ‖u‖ + ‖M.cost‖ := by
    have hl := lip u 0 h
    rw [dist_zero_right] at hl
    have he := dist_triangle (T u h) (T 0 h) 0
    rw [dist_zero_right, dist_zero_right] at he
    apply he.trans
    refine add_le_add hl ?_
    obtain ⟨a,p,_,h₁,h₂⟩ := hc 0 0 h
    rw [le_antisymm h₁ h₂]
    simpa [rowDot] using (norm_le_pi_norm M.cost (h.1,a))
  let F : (S × K →ᵇ ℝ) → S × K →ᵇ ℝ := fun u =>
    BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (T u) _ (bound u)
  have hF : ContractingWith (⟨M.discount,hd⟩ : NNReal) F := by
    refine ⟨M.discount_lt_one, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    exact (BoundedContinuousFunction.dist_le (mul_nonneg hd dist_nonneg)).mpr (lip u v)
  let v := hF.fixedPoint F
  exact ⟨v, ‖v‖, fun h => v.norm_coe_le_norm h, congrArg (fun w : S × K →ᵇ ℝ =>
    (w : S × K → ℝ)) hF.fixedPoint_isFixedPt.eq⟩

variable [Countable K] [MeasurableSpace S] [MeasurableSingletonClass S]
  (C : Uncertainty M) (b : S × K → K)

/-- With nonstationary strategies the continuation starts with updated memory,
not with a reset clock. The value here is the integral of the infinite return. -/
theorem game_recursion (π : S × K → A) (τ : K → C.Kernel) (h : S × K) :
    C.game b π τ h = M.cost (h.1, π h) + M.discount *
      rowDot (τ h.2 (h.1, π h)).val (C.game b π τ ∘ advance b h) := by
  let T := fun (v : S × K → ℝ) (i : S × K) => M.cost (i.1, π i) + M.discount *
    rowDot (τ i.2 (i.1, π i)).val (v ∘ advance b i)
  obtain ⟨v,B,hb,hv⟩ := bounded_solution M b T fun _ _ i =>
    ⟨π i, _, C.kernel_prob (τ i.2) (i.1,π i), le_rfl, le_rfl⟩
  have hc := C.game_comparison b π τ v hb
  have he : C.game b π τ = v := le_antisymm (hc.1 hv.le) (hc.2 hv.ge)
  rw [he]
  exact (congrFun hv h).symm

/-- The maximizing response to a fixed agent is simultaneous across starts.
Its expected cost satisfies the robust recursion with updated memory. -/
theorem nature_response (π : S × K → A) :
    ∃ τ : K → C.Kernel, ∀ h,
      IsGreatest (Set.range fun ρ => C.game b π ρ h) (C.game b π τ h) ∧
      C.game b π τ h = M.bellmanRows C.trueOffsets (C.game b π τ ∘ advance b h) (h.1, π h) := by
  let T := fun (v : S × K → ℝ) h => M.bellmanRows C.trueOffsets (v ∘ advance b h) (h.1, π h)
  have hc := bounded_solution M b T (by
    intro u v h
    obtain ⟨P,hP⟩ := C.worst_rows (u ∘ advance b h)
    exact ⟨π h, _, C.kernel_prob P (h.1,π h), (hP _).le, C.kernel_le _ _ _⟩)
  obtain ⟨v,B,hb,hv⟩ := hc
  choose P hP using fun h => C.worst_rows (v ∘ advance b h)
  let τ : K → C.Kernel := fun l i => P (i.1,l) i
  have hl : v ≤ C.game b π τ := by
    apply (C.game_comparison b _ _ v hb).2
    intro h
    exact ((congrFun hv h).symm.trans (hP h (h.1,π h))).le
  have hu (ρ) : C.game b π ρ ≤ v := by
    apply (C.game_comparison b π ρ v hb).1
    intro i
    exact (C.kernel_le _ _ _).trans (congrFun hv i).le
  refine ⟨τ, fun h => ⟨⟨⟨τ, rfl⟩, ?_⟩, ?_⟩⟩
  · rintro _ ⟨ρ,rfl⟩
    exact (hu ρ h).trans (hl h)
  · rw [le_antisymm (hu τ) hl]
    exact (congrFun hv h).symm

variable [Nonempty A]

/-- A minimizing response to an arbitrary strategy of nature, also simultaneous
across starting states and memories. -/
theorem agent_response (τ : K → C.Kernel) :
    ∃ π : S × K → A, ∀ h, IsLeast (Set.range fun σ => C.game b σ τ h) (C.game b π τ h) := by
  let Q : (S × K → ℝ) → QTable (S × K) A := fun v i =>
    M.cost (i.1.1,i.2) + M.discount * rowDot (τ i.1.2 (i.1.1,i.2)).val (v ∘ advance b i.1)
  let T := fun v => greedyValues (Q v)
  have hc := bounded_solution M b T (by
    intro u v h
    obtain ⟨a,ha⟩ := exists_greedy_action (Q v) h
    exact ⟨a, _, C.kernel_prob (τ h.2) (h.1,a), greedyValues_le (Q u) h a, ha.le⟩)
  obtain ⟨v,B,hb,hv⟩ := hc
  obtain ⟨π,hπ⟩ := exists_greedy (Q v)
  have hu : C.game b π τ ≤ v := by
    apply (C.game_comparison b _ _ v hb).1
    intro h
    exact ((hπ h).trans (congrFun hv h)).le
  refine ⟨π, fun h => ⟨⟨π, rfl⟩, ?_⟩⟩
  rintro _ ⟨σ,rfl⟩
  apply (hu h).trans
  apply (C.game_comparison b σ τ v hb).2 _ h
  intro i
  exact (congrFun hv i).ge.trans (greedyValues_le (Q v) i _)

/-- Theorem 2.2 under rectangular uncertainty, including both time-dependent
Markov policies and full state histories. Both optimizations are attained. -/
theorem trajectory_minimax (h : S × K) :
    (⨅ π, ⨆ τ, C.game b π τ h) = greedyValues C.robustQ h.1 ∧
    (⨆ τ, ⨅ π, C.game b π τ h) = greedyValues C.robustQ h.1 := by
  obtain ⟨π,hπ⟩ := exists_greedy C.robustQ
  obtain ⟨P,hP⟩ := C.trajectory_saddle b hπ
  let τ : K → C.Kernel := fun _ => P
  let σ : S × K → A := π ∘ Prod.fst
  let v := greedyValues C.robustQ h.1
  have hu (ρ) : C.game b σ ρ h ≤ v := (hP h).1 ρ
  have hl (η) : v ≤ C.game b η τ h := (hP h).2 η
  have he := le_antisymm (hu τ) (hl σ)
  have hmax : IsGreatest (Set.range fun ρ => C.game b σ ρ h) v := by
    refine ⟨⟨τ,he⟩, ?_⟩
    rintro _ ⟨ρ,rfl⟩
    exact hu ρ
  have hmin : IsLeast (Set.range fun η => C.game b η τ h) v := by
    refine ⟨⟨σ,he⟩, ?_⟩
    rintro _ ⟨η,rfl⟩
    exact hl η
  constructor
  · apply IsLeast.csInf_eq
    refine ⟨⟨σ,hmax.csSup_eq⟩, ?_⟩
    rintro _ ⟨η,rfl⟩
    obtain ⟨ρ,hr⟩ := C.nature_response b η
    exact (hl η).trans (le_csSup (hr h).1.bddAbove ⟨τ, rfl⟩)
  · apply IsGreatest.csSup_eq
    refine ⟨⟨τ,hmin.csInf_eq⟩, ?_⟩
    rintro _ ⟨ρ,rfl⟩
    obtain ⟨η,hr⟩ := C.agent_response b ρ
    exact (csInf_le (hr h).bddBelow ⟨σ, rfl⟩).trans (hu ρ)

/-- The state-action Bellman evaluations of the trajectory minimax value are
exactly the optimal Q-table; their action minimum recovers the trajectory value. -/
theorem trajectory_bellman (k : K) : (
    let v := fun s => ⨅ π, ⨆ τ, C.game b π τ (s,k)
    M.bellmanRows C.trueOffsets v = C.robustQ ∧
      greedyValues (M.bellmanRows C.trueOffsets v) = v) := by
  intro v
  have he : v = greedyValues C.robustQ := funext fun s => (C.trajectory_minimax b (s,k)).1
  rw [he]
  have hf : M.bellmanRows C.trueOffsets (greedyValues C.robustQ) = C.robustQ := C.robustQ_fixed.eq
  exact ⟨hf, congrArg greedyValues hf⟩

end
end Lemmata.RLModelMismatch.Uncertainty

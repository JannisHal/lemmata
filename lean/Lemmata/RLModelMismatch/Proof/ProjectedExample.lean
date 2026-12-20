module

public import Lemmata.RLModelMismatch.Proof.ProjectedSample
public import Lemmata.RLModelMismatch.Proof.Example
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace Lemmata.RLModelMismatch.ProjectedExample
open MeasureTheory Filter SignedExample
open scoped Topology
noncomputable section

/-- The moving kernel jumps from zero to one and splits evenly from one.
The absorbing kernel has the same stationary weights. -/
def reference (move : Bool) : Exploration (Fin 2) where
  kernel := if move then (fun i => if i = 0 then two 0 1 else two (1/2) (1/2)) else nominal
  prob := by
    intro i
    constructor
    · intro j
      cases move <;> fin_cases i <;> fin_cases j <;> norm_num [nominal, two]
    · cases move <;> fin_cases i <;> norm_num [nominal, two, Fin.sum_univ_two]
  weight := two (1/3) (2/3)
  pos := by intro i; fin_cases i <;> norm_num [two]
  total := by norm_num [two, Fin.sum_univ_two]
  stationary := by intro i; cases move <;> fin_cases i <;> norm_num [nominal, two, Fin.sum_univ_two]

/-- The evaluated policy always takes the absorbing action. The exploration
policy takes the second action, which uses the corresponding reference kernel. -/
def simulator (move : Bool) : Simulator (Fin 2) Bool where
  discount := 1/2
  discount_nonneg := by norm_num
  discount_lt_one := by norm_num
  cost := fun i => two 1 2 i.1
  nominal := fun i => (reference (move && i.2)).kernel i.1
  nominal_prob := fun i => (reference _).prob i.1

def exact (move : Bool) : Uncertainty (simulator move) where
  trueOffsets := fun _ => zeroRows
  proxyOffsets := fun _ => zeroRows
  true_subset_proxy := fun _ => Set.Subset.rfl
  true_prob := by
    intro i p hp
    have he : p = 0 := hp
    rw [he, add_zero]; exact (simulator move).nominal_prob i

def policy : Fin 2 → Bool := fun _ => false

lemma row_bounds (move : Bool) : (reference move).RowBounds (exact move) policy 0 := by
  intro i
  apply ((reference move).discrepancy_le_iff _ _ _).mpr
  intro y hy
  exact ⟨y,hy, by simp [Exploration.wNorm]⟩

lemma columns (move : Bool) : (reference move).ColumnBound (exact move) policy (1/2) := by
  intro P hp j
  have he (i) : P i = nominal i := by
    obtain ⟨u,hu,he⟩ := hp i
    have hz : u = 0 := hu
    rw [← he,hz]
    simp [simulator, policy, reference]
  fin_cases j <;> norm_num [he, reference, simulator, two, nominal, Fin.sum_univ_two]

/-- Even a missing exploration edge does not preclude strict contraction in the
positive stationary norm, for every linear feature space. -/
theorem domination_not_necessary :
    (∀ α, ¬ (reference true).Dominates (exact true) policy α) ∧
    (reference true).ColumnBound (exact true) policy (1/2) ∧
    ∀ K x y, (reference true).wNorm ((reference true).projectedStep (exact true) policy K x -
      (reference true).projectedStep (exact true) policy K y) ≤ (1/2) * (reference true).wNorm (x-y) := by
  refine ⟨?_, columns true, ?_⟩
  · intro α h
    have he := h 0 0 (by exact rfl) 0
    norm_num [reference, simulator, policy, nominal, two] at he
  · intro K x y
    apply ((reference true).project_nonexpansive K _ _).trans
    simpa [Exploration.wNorm] using (reference true).column_lipschitz (by norm_num : (0:ℝ) ≤ 1/2)
      (columns true) (row_bounds true) x y

/-- The geometric-mean coefficient is optimal even without mismatch. All rows
of the first action lead to zero, all rows of the second equal the stationary law. -/
theorem geometric_sharp {d α : ℝ} (hd : 0 < d) (hlt : d < α) (ha : α < 1) :
    ∃ (M : Simulator (Fin 2) Bool) (C : Uncertainty M) (E : Exploration (Fin 2)),
      M.discount = d ∧ E.weight = two (d / α) (1 - d / α) ∧
      (∀ i, M.nominal (i,false) = two 1 0 ∧ M.nominal (i,true) = E.kernel i ∧ E.kernel i = E.weight) ∧
      (∀ π, E.Dominates C π α) ∧ E.RowBounds C policy 0 ∧
      ∃ x, 0 < E.wNorm x ∧ E.wNorm (M.bellmanPolicy C.proxyOffsets policy x -
        M.bellmanPolicy C.proxyOffsets policy 0) = Real.sqrt (d * α) * E.wNorm x := by
  have ha₀ := hd.trans hlt
  have h₀ := div_pos hd ha₀
  have h₁ := sub_pos.mpr ((div_lt_one ha₀).mpr hlt)
  let p := two (d / α) (1 - d / α)
  have hp (i) : 0 < p i := by fin_cases i <;> simp [p, two, h₀, h₁]
  have ht : ∑ i, p i = 1 := by simp [p, two, Fin.sum_univ_two]
  let E : Exploration (Fin 2) := {
    kernel := fun _ => p
    prob := fun _ => ⟨fun i => (hp i).le, ht⟩
    weight := p
    pos := hp
    total := ht
    stationary := fun j => by rw [← Finset.sum_mul, ht, one_mul] }
  let M : Simulator (Fin 2) Bool := {
    discount := d
    discount_nonneg := hd.le
    discount_lt_one := hlt.trans ha
    cost := 0
    nominal := fun i => if i.2 then p else two 1 0
    nominal_prob := by
      rintro ⟨i,a⟩
      cases a
      · constructor
        · intro j; fin_cases j <;> norm_num [two]
        · norm_num [two, Fin.sum_univ_two]
      · exact ⟨fun j => (hp j).le, ht⟩ }
  let C : Uncertainty M := {
    trueOffsets := fun _ => zeroRows
    proxyOffsets := fun _ => zeroRows
    true_subset_proxy := fun _ => Set.Subset.rfl
    true_prob := fun i u hu => by
      rw [show u = 0 from hu, add_zero]; exact M.nominal_prob i }
  have hx : E.wNorm (two 1 0) ^ 2 = d / α := by
    rw [E.wNorm_sq]; simp [two, E, p]
  refine ⟨M,C,E,rfl,rfl,fun _ => ⟨rfl,rfl,rfl⟩,?_,?_,two 1 0,?_,?_⟩
  · intro π i u hu j
    rw [show u = 0 from hu, add_zero]
    change d * (if π i then p else two 1 0) j ≤ α * p j
    cases π i
    · fin_cases j
      · simp [two, p, mul_div_cancel₀ _ ha₀.ne']
      · simpa [two] using mul_nonneg ha₀.le (hp 1).le
    · exact mul_le_mul_of_nonneg_right hlt.le (hp j).le
  · intro i
    apply (E.discrepancy_le_iff _ _ _).mpr
    exact fun y hy => ⟨y,hy,by simp [Exploration.wNorm]⟩
  · exact lt_of_le_of_ne (E.wNorm_nonneg _) (fun he => by
      rw [← he, zero_pow (by decide)] at hx; exact h₀.ne hx)
  · have he : M.bellmanPolicy C.proxyOffsets policy (two 1 0) -
        M.bellmanPolicy C.proxyOffsets policy 0 = fun _ => d := by
      funext i
      simp [Simulator.bellmanPolicy, Simulator.bellmanRows_apply, M, C, policy, support_zero,
        rowDot, two]
    rw [he, E.wNorm_const hd.le, ← sq_eq_sq₀ hd.le (mul_nonneg (Real.sqrt_nonneg _) (E.wNorm_nonneg _)),
      mul_pow, Real.sq_sqrt (mul_pos hd ha₀).le, hx]
    field_simp

/-- Unbalanced positive weights for the signed two-state model. -/
def skew : Exploration (Fin 2) where
  kernel := nominal
  prob := fun i => model.nominal_prob (i, ())
  weight := two (1/8) (7/8)
  pos := by intro i; fin_cases i <;> norm_num [two]
  total := by norm_num [two, Fin.sum_univ_two]
  stationary := by intro i; fin_cases i <;> norm_num [nominal, two, Fin.sum_univ_two]

/-- Corollary 4.4 without the smallness test: the displayed general bound is
negative even though the true, proxy and projected fixed points exist. -/
theorem negative_bound : (
    let π : Fin 2 → Unit := fun _ => ()
    let B := skew.maxError confidence π
    let v := confidence.policyValue π
    let u := greedyValues proxyTable
    let D := 1 - Real.sqrt (2 * ((1/4) ^ 2 + model.discount ^ 2 * B ^ 2))
    skew.Dominates confidence π (1/4) ∧ 4 ≤ B ∧
      Function.IsFixedPt (model.bellmanPolicy confidence.proxyOffsets π) u ∧
      Function.IsFixedPt (skew.projectedStep confidence π ⊤) u ∧ D < 0 ∧
      (model.discount * B * skew.wNorm v + skew.wNorm (v - skew.project ⊤ v)) / D <
        skew.wNorm (u - v)) := by
  intro π B v u D
  obtain ⟨_,_,_,ht,hp,_⟩ := signed_proxy_example
  have hg (q : QTable (Fin 2) Unit) : IsGreedy π q := by
    intro i
    obtain ⟨⟨⟩,h⟩ := exists_greedy_action q i
    exact h
  have hv : v = greedyValues trueTable := confidence.greedy_policy_value ht (hg _)
  have hu : model.bellmanPolicy confidence.proxyOffsets π u = u := by
    funext i
    exact (congrFun hp.eq (i,())).trans (hg proxyTable i)
  have hB : 4 ≤ B := by
    have hb : skew.discrepancy (confidence.trueOffsets (0, ())) (confidence.proxyOffsets (0, ())) ≤ B :=
      Finset.le_sup' (skew.rowErrors confidence π) (Finset.mem_univ 0)
    obtain ⟨x,hx,h⟩ := (skew.discrepancy_le_iff _ _ _).mp hb offset (by simp [confidence, signedOffsets])
    rw [show x = 0 from hx, sub_zero] at h
    apply le_trans _ h
    rw [le_div_iff₀ skew.minWeight_pos]
    have hw : skew.minWeight ≤ 1/8 := Finset.inf'_le skew.weight (Finset.mem_univ 0)
    have he : skew.wNorm offset = 1/2 := by
      rw [← sq_eq_sq₀ (skew.wNorm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1/2), skew.wNorm_sq]
      norm_num [skew, offset, two, Fin.sum_univ_two]
    linarith only [hw, he]
  have hD : D < 0 := by
    unfold D
    rw [sub_neg, Real.lt_sqrt (by norm_num)]
    norm_num [model]; nlinarith
  refine ⟨?_,hB,hu,?_,hD,?_⟩
  · intro i x hx j
    rw [show x = 0 from hx, add_zero]; exact le_rfl
  · change skew.project ⊤ (model.bellmanPolicy confidence.proxyOffsets π u) = u
    rw [hu]; exact skew.projector_fixed ⊤ (by simp)
  · have hv₀ : 0 < skew.wNorm v := by
      rw [hv, Exploration.wNorm, norm_pos_iff, ne_eq, map_eq_zero_iff _ skew.scale.injective]
      intro hz
      have he := hg trueTable 0
      rw [hz] at he
      norm_num [trueTable, two] at he
    apply lt_of_lt_of_le _ (skew.wNorm_nonneg _)
    exact div_neg_of_pos_of_neg (add_pos_of_pos_of_nonneg
      (mul_pos (mul_pos (by norm_num [model]) (by linarith)) hv₀) (skew.wNorm_nonneg _)) hD

lemma evaluation (move : Bool) : (exact move).policyValue policy = two 2 4 := by
  symm
  apply ((exact move).true_policy_contracting policy).fixedPoint_unique
  funext i
  rw [Simulator.bellmanPolicy, Simulator.bellmanRows_apply]
  fin_cases i <;> norm_num [exact, simulator, policy, support_zero, reference, rowDot,
    nominal, two, Fin.sum_univ_two]

/-- A stationary draw chooses one absorbing state and that state is observed
at every step. The pair law is correct at every individual time. -/
def stuck (_ : ℕ) (s : Fin 2) : Fin 2 × Fin 2 := (s,s)

theorem stationary_pairs (n : ℕ) :
    (∀ π, (reference false).Dominates (exact false) π (1/2)) ∧
    ∀ z, ∑ i, (reference false).weight i * (if stuck n i = z then (1:ℝ) else 0) =
      (reference false).pairLaw (simulator false) policy z := by
  constructor
  · intro π i u hu j
    have hz : u = 0 := hu
    rw [hz, add_zero]
    rfl
  · rintro ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> norm_num [Exploration.pairLaw, simulator, reference,
      policy, stuck, Fin.sum_univ_two, nominal, two]

/-- Stationary one-time marginals and the paper's contraction test do not
suffice for sampled convergence. From zero, the other state is never updated. -/
theorem stationary_failure (a : ℕ → ℝ) (s : Fin 2) :
    ¬Tendsto (fun n => (reference false).tdRun ⊤ (exact false) policy a 0 stuck n s)
      atTop (𝓝 ((exact false).policyValue policy)) := by
  let E := reference false
  let x := fun n => E.tdRun ⊤ (exact false) policy a 0 stuck n s
  let j : Fin 2 := if s = 0 then 1 else 0
  have hne : s ≠ j := by fin_cases s <;> decide +revert
  have hs := E.tdRun_step ⊤ (exact false) policy a 0 stuck (by simp) s
  have hz (n) : x n j = 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have he : E.project ⊤ (E.impulse s) = E.impulse s := E.projector_fixed ⊤ (by simp)
      change x (n+1) j = 0
      rw [show x (n+1) = _ from (hs.2 n).2, Pi.add_apply, Pi.smul_apply]
      simpa only [stuck, he, Exploration.impulse, hne, ite_false, smul_eq_mul, mul_zero,
        add_zero] using ih
  intro ht
  have he := tendsto_nhds_unique (tendsto_pi_nhds.mp ht j)
    (show Tendsto (fun n => x n j) atTop (𝓝 0) by simp only [hz]; exact tendsto_const_nhds)
  rw [evaluation] at he
  by_cases hj : j = 0 <;> norm_num [two,hj] at he

end
end Lemmata.RLModelMismatch.ProjectedExample

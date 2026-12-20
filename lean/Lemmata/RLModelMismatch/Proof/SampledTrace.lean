module

public import Lemmata.RLModelMismatch.Proof.FiniteSampling
public import Lemmata.RLModelMismatch.Proof.Trace

@[expose] public section

namespace Lemmata.RLModelMismatch
open MeasureTheory Filter Function
open scoped Topology
noncomputable section

variable {S A J : Type*} [Fintype S] [Fintype J] {M : Simulator S A} {π : S → A}
  {Z : ForwardTail S}

/-- A finite batch, or rollout, used at a state. The first successor has the
nominal law. Each later pair has the supplied state law followed by a nominal
transition, as specified by integration against all finite test functions.
No independence across lags is needed. -/
structure ForwardBatch (M : Simulator S A) (π : S → A) (Z : ForwardTail S)
    (J : Type*) [Fintype J] where
  p : S → J → ℝ
  prob : ∀ i, IsProbabilityRow (p i)
  first : S → J → S
  src : Fin Z.length → S → J → S
  dst : Fin Z.length → S → J → S
  initial : ∀ i (f : S → ℝ), ∑ j, p i j * f (first i j) = rowDot (M.nominal (i, π i)) f
  later : ∀ t i (f : S → S → ℝ), ∑ j, p i j * f (src t i j) (dst t i j) =
    rowDot (Z.law t i) (fun s => rowDot (M.nominal (s, π s)) (f s))

namespace ForwardBatch
variable (B : ForwardBatch M π Z J) (C : Uncertainty M)

def single (M : Simulator S A) (π : S → A) (U : S × A → RowSet S) (x : StateValues S)
    (s j : S) : ℝ :=
  M.cost (s, π s) + M.discount * ((U (s, π s)).support x + x j)

/-- The first sampled target plus weighted later TD errors, all at the pre-step table. -/
def target (x : StateValues S) (i : S) (j : J) : ℝ :=
  let y := single M π C.proxyOffsets x
  y i (B.first i j) + ∑ t, Z.weight t * (y (B.src t i j) (B.dst t i j) - x (B.src t i j))

private lemma single_mean (x : StateValues S) (s : S) :
    rowDot (M.nominal (s, π s)) (single M π C.proxyOffsets x s) =
      M.bellmanPolicy C.proxyOffsets π x s := by
  let r := M.cost (s, π s) + M.discount * (C.proxyOffsets (s, π s)).support x
  calc
    _ = ∑ j, (M.nominal (s, π s) j * r + M.discount * (M.nominal (s, π s) j * x j)) := by
      apply Finset.sum_congr rfl
      intro j _
      unfold single r; ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, (M.nominal_prob _).2,
        Simulator.bellmanPolicy, Simulator.bellmanRows_apply, rowDot]
      unfold r; ring

/-- The initial and later pair laws give precisely the normalized mean map. -/
theorem target_mean (x : StateValues S) (i : S) :
    ∑ j, B.p i j * B.target C x i j = Z.step (M.bellmanPolicy C.proxyOffsets π) x i := by
  let y := single M π C.proxyOffsets x
  let d := fun s j => y s j - x s
  have hd (s) : rowDot (M.nominal (s, π s)) (d s) = M.bellmanPolicy C.proxyOffsets π x s - x s := by
    change rowDot _ (y s - (fun _ => x s)) = _
    rw [rowDot_sub_right, single_mean C, rowDot, ← Finset.sum_mul, (M.nominal_prob _).2, one_mul]
  calc
    _ = (∑ j, B.p i j * y i (B.first i j)) + ∑ t, Z.weight t *
        ∑ j, B.p i j * d (B.src t i j) (B.dst t i j) := by
      simp only [target, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro j _
      exact mul_left_comm ..
    _ = _ := by
      rw [B.initial i (y i), single_mean C, ForwardTail.step, Pi.add_apply, ForwardTail.applyTail]
      congr 1
      apply Finset.sum_congr rfl
      intro t _
      rw [B.later t i d]
      simp only [hd, Pi.sub_def]

variable [Fintype A]

lemma growth {β : ℝ} (hβ : 0 ≤ β) (hnear : C.MismatchBound β) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x i j,
      |B.target C x i j - Z.step (M.bellmanPolicy C.proxyOffsets π) x i| ≤ L * (1 + ‖x‖) := by
  let T := M.bellmanPolicy C.proxyOffsets π
  let k := M.discount * (1 + β)
  let D := ‖T 0‖ + k + 2 * M.discount + 1
  have h₀ := M.discount_nonneg
  have hk : 0 ≤ k := by unfold k; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hZ := Z.mass_nonneg
  refine ⟨2 * ((1 + Z.mass) * D), by positivity, ?_⟩
  intro x i j
  have hs (s l) : |single M π C.proxyOffsets x s l| + ‖x‖ ≤ D * (1 + ‖x‖) := by
    have he : single M π C.proxyOffsets x s l = T x s +
        M.discount * (x l - rowDot (M.nominal (s, π s)) x) := by
      unfold T single Simulator.bellmanPolicy; rw [Simulator.bellmanRows_apply]; ring
    have ht : ‖T x‖ ≤ ‖T 0‖ + k * ‖x‖ := by
      have hl : ‖T x - T 0‖ ≤ k * ‖x‖ := by simpa using C.proxy_policy_lipschitz π hβ hnear x 0
      linarith only [hl, norm_sub_norm_le (T x) (T 0)]
    have hp := abs_rowDot_le (M.nominal (s, π s)) x
    rw [rowL1_eq_one (M.nominal_prob _), one_mul] at hp
    have ha : |x l - rowDot (M.nominal (s, π s)) x| ≤ 2 * ‖x‖ := by
      have hl := norm_le_pi_norm x l
      rw [Real.norm_eq_abs] at hl
      rw [abs_le] at hp hl ⊢
      constructor <;> linarith
    have ht' := (norm_le_pi_norm (T x) s).trans ht
    rw [Real.norm_eq_abs] at ht'
    rw [he]
    apply (add_le_add_left (abs_add_le ..) _).trans
    rw [abs_mul, abs_of_nonneg h₀]
    unfold D
    linarith only [ht', mul_le_mul_of_nonneg_left ha h₀, hk, h₀, mul_nonneg (norm_nonneg (T 0))
      (norm_nonneg x)]
  have hb (j) : |B.target C x i j| ≤ (1 + Z.mass) * D * (1 + ‖x‖) := by
    unfold target
    dsimp only
    apply (abs_add_le ..).trans
    rw [mul_assoc, add_mul, one_mul, ForwardTail.mass, Finset.sum_mul]
    refine add_le_add ((le_add_of_nonneg_right (norm_nonneg x)).trans (hs _ _)) ?_
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply Finset.sum_le_sum
    intro t _
    rw [abs_mul, abs_of_nonneg (Z.nonneg t)]
    apply mul_le_mul_of_nonneg_left _ (Z.nonneg t)
    have hx := norm_le_pi_norm x (B.src t i j)
    rw [Real.norm_eq_abs] at hx
    exact (abs_sub ..).trans ((add_le_add le_rfl hx).trans (hs (B.src t i j) (B.dst t i j)))
  have hm := abs_rowDot_le (B.p i) (B.target C x i)
  rw [rowL1_eq_one (B.prob _), one_mul, rowDot, B.target_mean] at hm
  have hm' := hm.trans ((pi_norm_le_iff_of_nonneg
    (by positivity : 0 ≤ (1 + Z.mass) * D * (1 + ‖x‖))).mpr fun l => by
    rw [Real.norm_eq_abs]; exact hb l)
  apply (abs_sub ..).trans
  linarith only [hm', hb j]

def oracle {β : ℝ} (hβ : 0 ≤ β) (hnear : C.MismatchBound β) : FiniteOracle S J where
  p := B.p
  prob := B.prob
  target := B.target C
  mean := Z.step (M.bellmanPolicy C.proxyOffsets π)
  mean_eq := B.target_mean C
  growth := B.growth C hβ hnear

/-- A sampled replacement for Theorem 3.9 for fixed finite forward traces. -/
theorem sampled_forward_limit {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} [MeasurableSpace J] [MeasurableSingletonClass J]
    {X : ℕ → Ω → S → J} {a : ℕ → ℝ} (hX : RowSampling μ ℱ B.p X) (ha : RobbinsMonro a)
    (x₀ : StateValues S) {β : ℝ} (hβ : 0 ≤ β) (hnear : C.MismatchBound β)
    (hsmall : M.discount * (1 + β) + (1 + M.discount * (1 + β)) * Z.mass < 1) : (
    let x := (B.oracle C hβ hnear).run a x₀ X
    ∃ v, IsFixedPt (M.bellmanPolicy C.proxyOffsets π) v ∧
      ‖v - C.policyValue π‖ ≤ M.discount * β * ‖C.policyValue π‖ / (1 - M.discount * (1 + β)) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => x n ω) atTop (𝓝 v)) := by
  obtain ⟨v, hv, hz, he, _⟩ := C.forward_mean_limit π Z hβ hnear hsmall
  have hd := M.discount_nonneg
  have hm := Z.mass_nonneg
  refine ⟨v, hv, he, (B.oracle C hβ hnear).ae_run_limit a x₀ hX ha v ?_ hsmall ?_⟩
  · positivity
  intro x
  have hl := Z.step_lipschitz (C.proxy_policy_lipschitz π hβ hnear) x v
  rw [hz.eq] at hl
  exact hl

end ForwardBatch

/-- The empty tail gives ordinary one-step robust policy evaluation. -/
def noTail (S : Type*) [Fintype S] : ForwardTail S where
  length := 0
  weight := fun _ => 0
  nonneg := fun _ => le_rfl
  law := Fin.elim0
  prob := fun t => t.elim0

def oneTransition (M : Simulator S A) (π : S → A) : ForwardBatch M π (noTail S) S where
  p := fun i => M.nominal (i, π i)
  prob := fun _ => M.nominal_prob _
  first := fun _ j => j
  src := Fin.elim0
  dst := Fin.elim0
  initial := fun _ _ => rfl
  later := fun t => t.elim0

/-- One-step TD needs exactly the same smallness test as sampled Q-learning. -/
theorem Uncertainty.sampled_td_zero [Fintype A] (C : Uncertainty M) (π : S → A)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} [MeasurableSpace S] [MeasurableSingletonClass S]
    {X : ℕ → Ω → S → S} {a : ℕ → ℝ} (hX : RowSampling μ ℱ (fun i => M.nominal (i, π i)) X)
    (ha : RobbinsMonro a) (x₀ : StateValues S) {β : ℝ} (hβ : 0 ≤ β) (hnear : C.MismatchBound β)
    (hk : M.discount * (1 + β) < 1) : (
    let x := ((oneTransition M π).oracle C hβ hnear).run a x₀ X
    (∀ n ω i, x (n+1) ω i = (1 - a n) * x n ω i + a n *
      (M.cost (i, π i) + M.discount * ((C.proxyOffsets (i, π i)).support (x n ω) + x n ω (X n ω i)))) ∧
    ∃ v, IsFixedPt (M.bellmanPolicy C.proxyOffsets π) v ∧
      ‖v - C.policyValue π‖ ≤ M.discount * β * ‖C.policyValue π‖ / (1 - M.discount * (1 + β)) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => x n ω) atTop (𝓝 v)) := by
  refine ⟨?_, (oneTransition M π).sampled_forward_limit C hX ha x₀ hβ hnear ?_⟩
  · intro n ω i
    rw [FiniteOracle.run]
    simp [ForwardBatch.oracle, ForwardBatch.target, ForwardBatch.single, oneTransition, noTail]
  · simpa [ForwardTail.mass, noTail] using hk

end
end Lemmata.RLModelMismatch

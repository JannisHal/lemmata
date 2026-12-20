module

public import Lemmata.RL.Descent

@[expose] public section

namespace Lemmata.RL.SampleRun
open MeasureTheory Filter Function
open scoped Topology
noncomputable section

variable {D J Ω : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
  [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
  {X : ℕ → Ω → J} {p : J → ℝ} {Q : ℕ → Ω → D} {step : ℕ → D → J → D}

/-- Localization is only a device for the analysis. It neither changes the trajectory
nor conditions the observations on the event that the trajectory stays in the region. -/
lemma regional_noise (h : SampleRun X Q step) (hp : IsProbabilityRow p)
    (hs : RowSampling μ ℱ (fun _ : Unit => p) (fun n ω _ => X n ω))
    (S : D → Prop) (f : ℕ → D → J → ℝ) {a : ℕ → ℝ} (ha : RobbinsMonro a)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ n x, S x → ∀ j, |f n x j| ≤ B * a n) :
    ∀ᵐ ω ∂μ, (∀ n, S (Q n ω)) → ∃ l, Tendsto (fun n => ∑ i ∈ Finset.range n,
      (f i (Q i ω) (X i ω) - rowDot p (f i (Q i ω)))) atTop (𝓝 l) := by
  classical
  let g := fun n x => if S x then f n x else 0
  have hd : Summable (fun n => (B * a n)^2) := by simpa only [mul_pow] using ha.square.mul_left (B^2)
  have hg (n x j) : |g n x j| ≤ B*a n := by
    unfold g; split
    · exact hb _ _ (by assumption) _
    · simpa using mul_nonneg hB (ha.nonneg n)
  filter_upwards [h.noise hp hs g hd hg] with ω hw
  intro hx
  simpa only [g,hx,ite_true] using hw

private lemma barrier {x y : ℕ → ℝ} {A l : ℝ} (hy : Tendsto y atTop (𝓝 l))
    (he : ∀ n, x (n+1) ≤ A ∨ x (n+1) - y (n+1) ≤ x n - y n) :
    ∃ B, ∀ n, x n ≤ B := by
  obtain ⟨L,hL⟩ := hy.bddBelow_range
  obtain ⟨U,hU⟩ := hy.bddAbove_range
  let C := max (x 0-y 0) (A-L)
  have hb (n) : x n-y n ≤ C := by
    induction n with
    | zero => exact le_max_left ..
    | succ n ih =>
      rcases he n with hl|hr
      · exact (sub_le_sub hl (hL ⟨n+1,rfl⟩)).trans (le_max_right ..)
      · exact hr.trans ih
  exact ⟨C+U,fun n => by linarith only [hb n,show y n ≤ U from hU ⟨n,rfl⟩]⟩

/-- For boundedness, negative drift is needed only outside a fixed level. The proof
uses a centered logarithmic increment and does not stop or project the run. -/
theorem bounded (h : SampleRun X Q step) (hp : IsProbabilityRow p)
    (hs : RowSampling μ ℱ (fun _ : Unit => p) (fun n ω _ => X n ω))
    (S : D → Prop) (hS : ∀ n ω, S (Q n ω)) (V : D → ℝ) (hv : ∀ x, 0 ≤ V x)
    (G : D → J → ℝ) {b : ℕ → ℝ} (hb : RobbinsMonro b)
    {B R : ℝ} (hB : 0 ≤ B)
    (hg : ∀ x, S x → ∀ j, |G x j| ≤ B * (1 + V x))
    (hm : ∀ x, S x → R ≤ V x → rowDot p (G x) ≤ 0)
    (he : ∀ n x, S x → ∀ j, V (step n x j) ≤ V x + b n * G x j + B * b n^2 * (1 + V x)) :
    ∀ᵐ ω ∂μ, ∃ K : ℕ, ∀ n, V (Q n ω) ≤ K := by
  let f := fun n x j => b n * G x j / (1 + V x)
  have hpos (x) : 0 < 1 + V x := by linarith [hv x]
  have hf (n x) (hx : S x) (j) : |f n x j| ≤ B * b n := by
    unfold f; rw [abs_div,abs_of_pos (hpos _),div_le_iff₀ (hpos _),abs_mul,abs_of_nonneg (hb.nonneg _)]
    linarith only [mul_le_mul_of_nonneg_left (hg x hx j) (hb.nonneg n)]
  filter_upwards [h.regional_noise hp hs S f hb hB hf] with ω hw
  obtain ⟨r,hr⟩ := hw (fun n => hS n ω)
  let q := fun n => Q n ω
  let u := fun n => 1 + V (q n)
  let y := fun n => (∑ i ∈ Finset.range n, (f i (q i) (X i ω) - rowDot p (f i (q i)))) +
    ∑ i ∈ Finset.range n, B * b i^2
  have hy : Tendsto y atTop (𝓝 (r + ∑' i, B * b i^2)) :=
    hr.add (hb.square.mul_left B).hasSum.tendsto_sum_nat
  obtain ⟨A,hA⟩ := hb.square.tendsto_atTop_zero.bddAbove_range
  have hbar (n) : Real.log (u (n+1)) ≤ Real.log (1+R) + B*(2*A+1) ∨
      Real.log (u (n+1)) - y (n+1) ≤ Real.log (u n) - y n := by
    have hu : 0 < u n := hpos _
    have hu' : 0 < u (n+1) := hpos _
    have hlog := Real.log_le_sub_one_of_pos (div_pos hu' hu)
    rw [Real.log_div hu'.ne' hu.ne'] at hlog
    have hinc : u (n+1) / u n - 1 ≤ f n (q n) (X n ω) + B * b n^2 := by
      change u (n+1) / u n - 1 ≤ b n * G (q n) (X n ω) / u n + _
      field_simp
      unfold u q; rw [h.update]
      linarith only [he n _ (hS n ω) (X n ω)]
    by_cases hr' : R ≤ V (q n)
    · right
      have hm' : rowDot p (f n (q n)) ≤ 0 := by
        have heq : rowDot p (f n (q n)) = b n * rowDot p (G (q n)) / u n := by
          simp only [f,rowDot,u,Finset.mul_sum,Finset.sum_div,← mul_div_assoc,mul_left_comm (p _) (b n)]
        rw [heq]
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (hb.nonneg _)
          (hm _ (hS n ω) hr')) hu.le
      have hy' : y (n+1)-y n = f n (q n) (X n ω) - rowDot p (f n (q n)) + B * b n^2 := by
        unfold y; rw [Finset.sum_range_succ, Finset.sum_range_succ]; ring
      linarith only [hlog,hinc,hm',hy']
    · left
      have huR := Real.log_le_log hu (show u n ≤ 1 + R from add_le_add le_rfl (le_of_not_ge hr'))
      have hn : b n^2 ≤ A := hA ⟨n,rfl⟩
      have hs' : b n + b n^2 ≤ 2*A+1 := by nlinarith only [hn,sq_nonneg (b n - 1/2)]
      linarith only [huR,hlog,hinc,(le_abs_self _).trans (hf n _ (hS n ω) (X n ω)),
        mul_le_mul_of_nonneg_left hs' hB]
  obtain ⟨M,hM⟩ := barrier (x := fun n => Real.log (u n)) hy hbar
  obtain ⟨K,hK⟩ := exists_nat_gt (Real.exp M)
  refine ⟨K,fun n => ?_⟩
  have he' : u n ≤ Real.exp M := (Real.log_le_iff_le_exp (hpos _)).mp (hM n)
  unfold u q at he'; linarith only [hK,he']

/-- Localize on the current state to prove descent on all paths confined to `S`,
allowing a path-dependent summable error. -/
theorem regional_descent (h : SampleRun X Q step) (hp : IsProbabilityRow p)
    (hs : RowSampling μ ℱ (fun _ : Unit => p) (fun n ω _ => X n ω))
    (S : D → Prop) (V : D → ℝ) (hv : ∀ x, 0 ≤ V x) (G : D → J → ℝ)
    (L : D → ℝ) (hl : ∀ x, 0 ≤ L x) (c : ℕ → D → ℝ)
    {a : ℕ → ℝ} (ha : RobbinsMonro a) {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ x, S x → ∀ j, |G x j| ≤ B)
    (he : ∀ n x, S x → ∀ j, V (step n x j) + a n * L x ≤ V x +
      a n * (G x j - rowDot p (G x)) + c n x) :
    ∀ᵐ ω ∂μ, (∀ n, S (Q n ω)) → (Summable fun n => c n (Q n ω)) →
      (∃ r, Tendsto (fun n => V (Q n ω)) atTop (𝓝 r)) ∧ Summable (fun n => a n * L (Q n ω)) := by
  let f := fun n x j => a n * G x j
  have hf (n x) (hx : S x) (j) : |f n x j| ≤ B * a n := by
    rw [show f n x j = a n * G x j from rfl,abs_mul,abs_of_nonneg (ha.nonneg n),mul_comm]
    exact mul_le_mul_of_nonneg_right (hg _ hx _) (ha.nonneg _)
  filter_upwards [h.regional_noise hp hs S f ha hB hf] with ω hw
  intro hS hc
  obtain ⟨_,hr⟩ := hw hS
  refine descent_limit (fun _ => hv _) (fun n => mul_nonneg (ha.nonneg _) (hl _))
    (hr.add hc.hasSum.tendsto_sum_nat) ?_
  filter_upwards with n
  have hm : rowDot p (f n (Q n ω)) = a n * rowDot p (G (Q n ω)) := by
    simp only [f,rowDot,Finset.mul_sum,mul_left_comm (p _) (a n)]
  simp only [Finset.sum_range_succ,hm,h.update]
  unfold f
  linarith only [he n _ (hS n) (X n ω)]

end
end Lemmata.RL.SampleRun

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
The two multiplicative weight estimates for the deterministic merge.

* `GreedySample.greedy_step` checks the averaging step after forbidden
  vertices are excluded. The tests include both signs.
* `GreedySample.signed_sum` checks the cumulative error. The weaker log
  bound used here works because the sample size gives ln N < M ρ².
* `MergeCheck.sample_charge` bounds the total after all color updates.
* `MergeCheck.transfer` combines this with the initial and final test
  estimates and the exception bound. Take the vertex type to be Y and
  restrict both measures to Y without normalizing them.
-/

open Finset
noncomputable section

namespace Lemmata.PerfectComm.MergeCheck

variable {V : Type}

/-- On each vertex consider the palette of its orientation, the colors
assigned by the sample coloring and the colors whose reported neighborhoods
contain it. Off the support of the sample, extend the assignment arbitrarily
to the prescribed cardinality. -/
def guaranteed (palette assigned blocked : V → Finset ℕ) (v : V) : ℕ :=
  min (assigned v).card (palette v \ blocked v).card

/-- At time i exactly the first i slots have been processed. -/
def balance (ν : V → ℝ) (q : ℝ) (assigned blocked : V → Finset ℕ) (i : ℕ) (v : V) : ℝ :=
  ν v * q ^ (assigned v \ (blocked v ∩ range i)).card

variable {ν μ : V → ℝ} {q : ℝ} {P A B : V → Finset ℕ}

/-- A blocked assigned color loses one factor q. -/
private theorem update (nν : ∀ v, 0 ≤ ν v) (pq : 0 < q)
    (A B : V → Finset ℕ) (i : ℕ) (v : V) :
    q * balance ν q A B (i+1) v ≤
      q * balance ν q A B i v + if i ∈ A v ∩ B v then balance ν q A B i v else 0 := by
  by_cases hit : i ∈ A v ∩ B v
  · obtain ⟨ha,hb⟩ := mem_inter.mp hit
    have old : i ∈ A v \ (B v ∩ range i) := by simp [ha]
    have drop : A v \ (B v ∩ range (i+1)) = (A v \ (B v ∩ range i)).erase i := by
      ext j
      by_cases hj : j = i
      · simp [hj,hb]
      · simp [range_add_one,hj]
    have dec : (A v \ (B v ∩ range i)).card =
        (A v \ (B v ∩ range (i+1))).card + 1 := by
      rw [drop, card_erase_of_mem old]
      have := card_pos.mpr ⟨i,old⟩
      omega
    rw [ite_eq_left hit]
    apply le_add_of_nonneg_of_le
    · unfold balance
      have := nν v
      positivity
    · unfold balance
      rw [dec,pow_succ]
      exact le_of_eq (by ring)
  · have same : A v \ (B v ∩ range (i+1)) = A v \ (B v ∩ range i) := by
      ext j
      by_cases hj : j = i
      · simp [hj,mem_inter] at hit ⊢
        tauto
      · simp [range_add_one,hj]
    simp [balance,same,hit]

/-- A bound for the product of the per-slot growth factors. -/
private theorem growth {c : ℝ} (hc : 0 ≤ c) {n : ℕ} (tiny : n*c ≤ 1/17) :
    (1+c)^n ≤ (17/16 : ℝ) := by
  have nc : 0 ≤ (n:ℝ)*c := by positivity
  calc
    (1+c)^n ≤ (Real.exp c)^n := by
      gcongr
      simpa [add_comm] using Real.add_one_le_exp c
    _ = Real.exp (n*c) := (Real.exp_nat_mul c n).symm
    _ ≤ 1 / (1-n*c) := Real.exp_bound_div_one_sub_of_interval nc (by linarith)
    _ ≤ _ := (div_le_iff₀ (by linarith : 0 < 1-(n:ℝ)*c)).mpr (by linarith)

variable [Fintype V]

theorem sample_charge (nν : ∀ v, 0 ≤ ν v) (pq : 0 < q) (sq : q ≤ 1)
    (valid : ∀ v, A v ⊆ P v) {n : ℕ} (slots : ∀ v, B v ⊆ range n)
    {c : ℝ} (hc : 0 ≤ c) (tiny : n*c ≤ 1/17)
    (loss : ∀ i < n, (∑ v, if i ∈ A v ∩ B v then balance ν q A B i v else 0) ≤
      q * c * ∑ v, balance ν q A B i v) :
    (∑ v, ν v * q ^ guaranteed P A B v) ≤ (17/16 : ℝ) * ∑ v, ν v * q ^ (A v).card := by
  let z := balance ν q A B
  let Z (i : ℕ) := ∑ v, z i v
  have step (i : ℕ) (hi : i < n) : Z (i+1) ≤ (1+c) * Z i := by
    have up := sum_le_sum (s := (univ : Finset V))
      (fun v _ => update nν pq A B i v)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum] at up
    apply (mul_le_mul_iff_right₀ pq).mp
    calc
      q * Z (i+1) ≤ q * Z i + q * c * Z i :=
        le_trans up (add_le_add_right (loss i hi) _)
      _ = q * ((1+c)* Z i) := by ring
  have iterate (i : ℕ) (hi : i ≤ n) : Z i ≤ (1+c)^i * Z 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', mul_assoc]
      exact (step i hi).trans (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity))
  have start : Z 0 = ∑ v, ν v * q ^ (A v).card := by simp [Z,z,balance]
  have zero : 0 ≤ Z 0 := by
    rw [start]
    exact sum_nonneg fun v _ => mul_nonneg (nν v) (pow_nonneg pq.le _)
  rw [← start]
  apply le_trans _ ((iterate n le_rfl).trans (mul_le_mul_of_nonneg_right (growth hc tiny) zero))
  apply sum_le_sum
  intro v _
  simp only [z,balance,inter_eq_left.mpr (slots v)]
  apply mul_le_mul_of_nonneg_left _ (nν v)
  apply pow_le_pow_of_le_one pq.le sq
  exact le_min (card_le_card sdiff_subset) (card_le_card fun j hj =>
    mem_sdiff.mpr ⟨valid v (mem_sdiff.mp hj).1, (mem_sdiff.mp hj).2⟩)

/-- Take p = 2^(-2t), s = 2^a and q = 2^(-2a). The small loss hypothesis
is the conclusion of the two neighborhood covers, with c = 10 / (1024m).
The two approximate sums use the tests for the empty and final arrays.
The last premise charges all mixed vertices and exceptions at full weight. -/
theorem transfer (nν : ∀ v, 0 ≤ ν v) (pq : 0 < q) (sq : q ≤ 1)
    (valid : ∀ v, A v ⊆ P v) {n : ℕ} (slots : ∀ v, B v ⊆ range n)
    {c : ℝ} (hc : 0 ≤ c) (tiny : n*c ≤ 1/17)
    (loss : ∀ i < n, (∑ v, if i ∈ A v ∩ B v then balance ν q A B i v else 0) ≤
      q * c * ∑ v, balance ν q A B i v)
    {s p result : ℝ} (hs : 1 ≤ s) (hp : 0 ≤ p)
    (start : (∑ v, μ v * q ^ (A v).card) ≤ (5/4)*s*p)
    (first : (∑ v, ν v * q ^ (A v).card) ≤ (∑ v, μ v * q ^ (A v).card) + p/64)
    (last : (∑ v, μ v * q ^ guaranteed P A B v) ≤
      (∑ v, ν v * q ^ guaranteed P A B v) + p/64)
    (cover : result ≤ (∑ v, μ v * q ^ guaranteed P A B v) + p/2) :
    result ≤ 2*s*p := by
  have bound := sample_charge nν pq sq valid slots hc tiny loss
  linarith only [start,first,last,cover,bound,hp,mul_le_mul_of_nonneg_right hs hp]

end Lemmata.PerfectComm.MergeCheck

namespace Lemmata.PerfectComm.GreedySample

variable {V I : Type} [Fintype V] [Fintype I]

/-- Every minimizer over the allowed vertices has small weighted discrepancy.
The bound uses the total mass of the forbidden set, even if it is adaptive. -/
theorem greedy_step [DecidableEq V] (μ : V → ℝ) (nm : ∀ u, 0 ≤ μ u)
    (total : ∑ u, μ u = 1) (h : I → V → ℝ) (zero : ∀ j, ∑ u, μ u * h j u = 0)
    (width : ∀ j v u, h j v - h j u ≤ 1)
    (w : I → ℝ) (nw : ∀ j, 0 ≤ w j) (ok : Finset V) {ρ : ℝ}
    (small : (∑ u, if u ∈ ok then 0 else μ u) ≤ ρ)
    (v : V) (least : ∀ u ∈ ok, (∑ j, w j * h j v) ≤ ∑ j, w j * h j u) :
    (∑ j, w j * h j v) ≤ ρ * ∑ j, w j := by
  let score (x : V) := ∑ j, w j * h j x
  have centered : ∑ u, μ u * score u = 0 := by
    unfold score
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro j _
    simp_rw [mul_left_comm (μ _) (w j)]
    rw [← mul_sum,zero,mul_zero]
  have pt (u : V) : μ u * score v ≤ μ u * score u +
      (if u ∈ ok then 0 else μ u) * ∑ j, w j := by
    by_cases ok_u : u ∈ ok
    · simp only [ok_u, ↓reduceIte,zero_mul,add_zero]
      exact mul_le_mul_of_nonneg_left (least _ ok_u) (nm u)
    · rw [ite_eq_right ok_u, ← mul_add]
      apply mul_le_mul_of_nonneg_left _ (nm u)
      unfold score
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro j _
      linarith only [mul_le_mul_of_nonneg_left (width j v u) (nw j)]
  have av := sum_le_sum (s := univ) (fun u _ => pt u)
  rw [← sum_mul, total, one_mul, sum_add_distrib, centered, zero_add, ← sum_mul] at av
  exact av.trans (mul_le_mul_of_nonneg_right small (sum_nonneg fun j _ => nw j))

/-- The factor 2 here suffices with the slack in the sample size. -/
private theorem log_bound {x : ℝ} (low : -(1/2) ≤ x) :
    x - 2*x^2 ≤ Real.log (1+x) := by
  have pos : 0 < 1+x := by linarith
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos pos)
  field_simp
  nlinarith only [mul_nonneg (sq_nonneg x) (show 0 ≤ 1+2*x by linarith)]

/-- If every step satisfies the average bound proved in greedy_step, every
signed test has empirical mean at most 4ρ. Its other sign gives the lower
bound. Here h i j denotes the j-th signed test evaluated on choice i. -/
theorem signed_sum {M : ℕ} (h w : ℕ → I → ℝ)
    {ρ : ℝ} (p : 0 < ρ) (r : ρ ≤ 1/2)
    (enough : Real.log (Fintype.card I) < M*ρ^2)
    (bounded : ∀ i < M, ∀ j, |h i j| ≤ 1)
    (start : ∀ j, w 0 j = 1)
    (law : ∀ i < M, ∀ j, w (i+1) j = w i j * (1 + ρ * h i j))
    (step : ∀ i < M, ∑ j, w i j * h i j ≤ ρ * ∑ j, w i j)
    (j : I) : ∑ i ∈ range M, h i j ≤ 4 * ρ * M := by
  have limits (i : ℕ) (hi : i < M) (l : I) : -ρ ≤ ρ * h i l ∧ ρ * h i l ≤ ρ := by
    have := (abs_le.mp (bounded i hi l))
    constructor <;> nlinarith
  have inc (i : ℕ) (hi : i < M) (l : I) : 0 < 1 + ρ * h i l := by
    linarith [(limits i hi l).1]
  have pos (i : ℕ) (hi : i ≤ M) (l : I) : 0 < w i l := by
    induction i with
    | zero => rw [start]; norm_num
    | succ i ih =>
      rw [law i hi]
      exact mul_pos (ih (by omega)) (inc i hi l)
  have bound (i : ℕ) (hi : i ≤ M) :
      ∑ l, w i l ≤ (Fintype.card I : ℝ) * Real.exp (i*ρ^2) := by
    induction i with
    | zero => simp [start]
    | succ i ih =>
      have weight_nn : 0 ≤ ∑ l, w i l := sum_nonneg fun l _ => (pos i (by omega) l).le
      calc
        ∑ l, w (i+1) l = (∑ l, w i l) + ρ * ∑ l, w i l * h i l := by
          simp_rw [law i hi,mul_add,mul_one,mul_left_comm (w i _) ρ,sum_add_distrib,← mul_sum]
        _ ≤ (∑ l, w i l) + ρ * (ρ * ∑ l, w i l) :=
              add_le_add_right (mul_le_mul_of_nonneg_left (step i hi) p.le) _
        _ = (∑ l, w i l) * (ρ^2+1) := by ring
        _ ≤ (Fintype.card I : ℝ) * Real.exp (i*ρ^2) * Real.exp (ρ^2) :=
              mul_le_mul (ih (by omega)) (Real.add_one_le_exp _) (by positivity) (by positivity)
        _ = _ := by rw [Nat.cast_succ,add_mul,one_mul,Real.exp_add,mul_assoc]
  have pt (i : ℕ) (hi : i ∈ range M) :
      ρ*h i j - 2*ρ^2 ≤ Real.log (w (i+1) j) - Real.log (w i j) := by
    have hlt := mem_range.mp hi
    have hb := limits i hlt j
    rw [law i hlt,Real.log_mul (pos i hlt.le j).ne' (inc i hlt j).ne',
      add_sub_cancel_left]
    apply le_trans _ (log_bound (x := ρ*h i j) (by linarith [hb.1]))
    nlinarith [mul_nonneg (sub_nonneg.mpr hb.2) (show 0 ≤ ρ + ρ*h i j by linarith [hb.1])]
  have low := sum_le_sum pt
  rw [sum_sub_distrib, ← mul_sum,sum_const,card_range,nsmul_eq_mul,
    sum_range_sub (fun i => Real.log (w i j)),start,Real.log_one,sub_zero] at low
  have upper := (single_le_sum (s := univ) (f := w M)
    (fun l _ => (pos M le_rfl l).le) (mem_univ j)).trans (bound M le_rfl)
  have hc : 0 < (Fintype.card I : ℝ) := by
    have : Nonempty I := ⟨j⟩
    exact_mod_cast Fintype.card_pos
  have up := Real.log_le_log (pos M le_rfl j) upper
  rw [Real.log_mul hc.ne' (Real.exp_pos _).ne',Real.log_exp] at up
  apply (mul_le_mul_iff_right₀ p).mp
  linarith only [low,up,enough]

end Lemmata.PerfectComm.GreedySample

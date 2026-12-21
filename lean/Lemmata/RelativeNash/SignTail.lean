module

public import Lemmata.RelativeNash.Coloring
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
For small thresholds use symmetry and the second and fourth moments of
the signed sum. For larger thresholds bias every independent sign by
b plus a term proportional to its coefficient. Two applications of the
finite Cauchy--Schwarz inequality transfer a first moment to a tail count.
There is no discretization of the mixing weights.
-/

noncomputable section

namespace Lemmata.RelativeNash.SignTail
open Finset Real Coloring

variable {I : Type} [Fintype I] [DecidableEq I]

def likelihood (η : I → ℝ) (s : I → Bool) : ℝ :=
  ∏ i, (1 + η i * sign (s i))

lemma total (η : I → ℝ) :
    ∑ s, likelihood η s = 2 ^ Fintype.card I := by
  unfold likelihood
  rw [← Fintype.prod_sum (κ := fun _ => Bool) (fun i b => 1 + η i * sign b)]
  have he (i) : ∑ b : Bool, (1 + η i * sign b) = 2 := by
    rw [Fintype.sum_bool]
    norm_num [sign]
    ring
  simp only [he, prod_const, card_univ]

lemma total_sign (η : I → ℝ) (j : I) :
    ∑ s : I → Bool, likelihood η s * sign (s j) = 2 ^ Fintype.card I * η j := by
  let f := fun i b => (1 + η i * sign b) * (if j = i then sign b else 1)
  have he (s : I → Bool) : likelihood η s * sign (s j) = ∏ i, f i (s i) := by
    unfold f
    rw [prod_mul_distrib]
    simp [likelihood]
  have hi (i : I) : ∑ b : Bool, f i b = 2 * (if j = i then η i else 1) := by
    rw [Fintype.sum_bool]
    by_cases h : j = i <;> simp [f, sign, h] <;> ring
  simp only [he, ← Fintype.prod_sum (κ := fun _ => Bool) f, hi, prod_mul_distrib,
    prod_const, card_univ]
  simp

lemma total_dot (η u : I → ℝ) :
    ∑ s : I → Bool, likelihood η s * dot u s =
      2 ^ Fintype.card I * ∑ i, u i * η i := by
  simp only [dot, Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  calc
    _ = u i * ∑ s : I → Bool, likelihood η s * sign (s i) := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun s _ => by ring
    _ = _ := by rw [total_sign]; ring

lemma square_dot (u : I → ℝ) :
    ∑ s : I → Bool, (dot u s)^2 = 2 ^ Fintype.card I * ∑ i, (u i)^2 := by
  have h0 : ∑ s : I → Bool, dot u s = 0 := by
    simpa [likelihood] using total_dot (fun _ => 0) u
  have hi (i : I) : ∑ s : I → Bool, sign (s i) * dot u s =
      2 ^ Fintype.card I * u i := by
    let η := fun j => if i = j then (1:ℝ) else 0
    have hh (s) : likelihood η s = 1 + sign (s i) := by
      rw [likelihood, prod_eq_single i]
      · simp [η]
      · intro j _ hj
        simp [η, Ne.symm hj]
      simp
    have he := total_dot η u
    simp only [hh, add_mul, one_mul, sum_add_distrib, h0, zero_add] at he
    simpa [η] using he
  calc
    _ = ∑ s : I → Bool, ∑ i, u i * (sign (s i) * dot u s) := by
      apply sum_congr rfl
      intro s _
      rw [sq, show dot u s * dot u s = (∑ i, u i * sign (s i)) * dot u s from rfl, sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [sum_comm, Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      rw [← Finset.mul_sum, hi]
      ring


omit [DecidableEq I] in
lemma likelihood_nonneg (η : I → ℝ) (hη : ∀ i, 0 ≤ η i ∧ η i ≤ 1) (s : I → Bool) :
    0 ≤ likelihood η s := by
  apply Finset.prod_nonneg
  intro i _
  obtain ⟨hl, hh⟩ := hη i
  cases s i <;> simp [sign] <;> linarith

lemma fourth_likelihood (η : I → ℝ) (hη : ∀ i, 0 ≤ η i ∧ η i ≤ 1) :
    ∑ s, likelihood η s ^ 4 ≤ 2 ^ Fintype.card I * exp (7 * ∑ i, η i ^ 2) := by
  have one (i : I) :
      ∑ b : Bool, (1 + η i * sign b)^4 ≤ 2 * exp (7 * η i ^ 2) := by
    obtain ⟨hl, hh⟩ := hη i
    have hs : η i ^ 2 ≤ 1 := by nlinarith
    rw [Fintype.sum_bool]
    norm_num [sign]
    linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg (η i)),
      Real.add_one_le_exp (7 * η i ^ 2)]
  calc
    _ = ∏ i, ∑ b : Bool, (1 + η i * sign b)^4 := by
      rw [Fintype.prod_sum (κ := fun _ => Bool) (fun i b => (1 + η i*sign b)^4)]
      simp only [likelihood, Finset.prod_pow]
    _ ≤ ∏ i, 2 * exp (7 * η i ^ 2) :=
      Finset.prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => by positivity) (fun i _ => one i)
    _ = _ := by
      rw [prod_mul_distrib, prod_const, card_univ, Finset.mul_sum, Real.exp_sum]

/-- A counting inequality for a biased reference density on any finite set.
All moment bounds are in sums, with N the common normalization. -/
lemma moment_count {S : Type} [Fintype S] (X L : S → ℝ)
    {N σ b C : ℝ} (hN : 0 < N) (hs : 0 < σ) (hb : 0 ≤ b)
    (hL : ∀ s, 0 ≤ L s) (hL1 : ∑ s, L s = N)
    (hX : ∑ s, L s * X s = N * (b + σ/2)) (hX2 : ∑ s, X s ^ 2 = N * σ ^ 2)
    (hL4 : ∑ s, L s ^ 4 ≤ N * C) :
    N ≤ 16 * (univ.filter fun s => b < X s).card * C := by
  classical
  let T := univ.filter fun s => b < X s
  have h1 : N * σ/2 ≤ ∑ s ∈ T, L s * X s := by
    have hs' : ∑ s, L s * (X s - b) ≤ ∑ s ∈ T, L s * X s := by
      unfold T
      rw [Finset.sum_filter]
      apply sum_le_sum
      intro s _
      split
      · exact mul_le_mul_of_nonneg_left (sub_le_self _ hb) (hL s)
      · rename_i h
        exact mul_nonpos_of_nonneg_of_nonpos (hL s) (sub_nonpos.mpr (le_of_not_gt h))
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hX, hL1] at hs'
    linarith only [hs']
  have h2 : N/4 ≤ ∑ s ∈ T, L s ^ 2 := by
    have hc : (N * σ/2)^2 ≤ (∑ s ∈ T, L s ^ 2) * (N * σ^2) := by
      refine (pow_le_pow_left₀ (by positivity) h1 2).trans ?_
      refine (sum_mul_sq_le_sq_mul_sq T L X).trans ?_
      exact mul_le_mul_of_nonneg_left
        ((sum_le_univ_sum_of_nonneg (fun s => sq_nonneg (X s))).trans_eq hX2)
        (sum_nonneg fun s _ => sq_nonneg _)
    apply le_of_mul_le_mul_right _ (by positivity : 0 < N * σ^2)
    linarith only [hc]
  have h3 : (N/4)^2 ≤ (T.card : ℝ) * (N*C) := by
    refine (pow_le_pow_left₀ (by positivity) h2 2).trans ?_
    have hc := sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) (fun s => L s ^ 2)
    simp only [one_mul, one_pow, ← pow_mul, Nat.reduceMul, sum_const, nsmul_eq_mul, mul_one] at hc
    exact hc.trans (mul_le_mul_of_nonneg_left
      ((sum_le_univ_sum_of_nonneg (fun s => show 0 ≤ L s ^ 4 by positivity)).trans hL4)
      (by positivity))
  change N ≤ 16 * (T.card : ℝ) * C
  apply le_of_mul_le_mul_left _ hN
  linarith only [h3]


omit [DecidableEq I] in
lemma positive_variance {u : I → ℝ} (hu : u ∈ distSet I) : 0 < ∑ i, u i ^ 2 := by
  by_contra! h
  have he (i : I) : u i = 0 := by
    have hh := single_le_sum (f := fun i => u i ^ 2) (fun i _ => sq_nonneg _) (mem_univ i)
    nlinarith
  simpa [he] using hu.2

omit [DecidableEq I] in
lemma choose_bias {u : I → ℝ} (hu : u ∈ distSet I)
    {b σ : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1/2) (hs : 0 < σ)
    (he : ∑ i, u i ^ 2 = σ ^ 2) :
    ∃ η : I → ℝ, (∀ i, 0 ≤ η i ∧ η i ≤ 1) ∧ (∑ i, u i * η i) = b + σ/2 ∧
       7 * (∑ i, η i ^ 2) ≤ 14 * Fintype.card I * b^2 + 4 := by
  let v := fun i => u i / (2*σ)
  have hv (i : I) : 0 ≤ v i ∧ v i ≤ 1/2 := by
    have h : u i ≤ σ := by
      exact le_of_sq_le_sq ((single_le_sum (f := fun i => u i ^ 2)
        (fun i _ => sq_nonneg _) (mem_univ i)).trans_eq he) hs.le
    exact ⟨div_nonneg (hu.1 i) (by positivity),
      (div_le_iff₀ (by positivity : 0 < 2*σ)).mpr (by linarith)⟩
  have h1 : ∑ i, u i * v i = σ/2 := by
    simp only [v, ← mul_div_assoc, ← sq, ← Finset.sum_div, he]
    field_simp
  have h2 : ∑ i, (v i)^2 = 1/4 := by
    simp only [v, div_pow, ← Finset.sum_div, he]
    field_simp
    ring
  refine ⟨fun i => b + v i, fun i => ⟨add_nonneg hb (hv i).1, by linarith [(hv i).2]⟩, ?_, ?_⟩
  · simp only [mul_add, sum_add_distrib, ← sum_mul, hu.2, one_mul, h1]
  · have hh : ∑ i, (b + v i)^2 ≤ ∑ i, (2*b^2 + 2*(v i)^2) := by
      apply sum_le_sum
      intro i _
      linarith only [sq_nonneg (b - v i)]
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, ← Finset.mul_sum, h2] at hh
    linarith only [hh]

def rate (k : ℕ) (b : ℝ) : ℝ := exp (-(24*k*b^2 + log 6))

/-- A strict one-sided lower tail, uniform in all real probability vectors. -/
private lemma tilted_tail {u : I → ℝ} (hu : u ∈ distSet I)
    {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1/2) (hx : 1/2 ≤ Fintype.card I * b^2) :
    2 ^ Fintype.card I * rate (Fintype.card I) b ≤
      (univ.filter fun s : I → Bool => b < dot u s).card := by
  let σ := √(∑ i, u i ^ 2)
  have hs : 0 < σ := Real.sqrt_pos.mpr (positive_variance hu)
  have he : ∑ i, u i ^ 2 = σ^2 := (sq_sqrt (positive_variance hu).le).symm
  obtain ⟨η, hη, h1, h4⟩ := choose_bias hu hb hb' hs he
  let N := (2:ℝ) ^ Fintype.card I
  let S := (univ.filter fun s : I → Bool => b < dot u s).card
  let a := 14 * Fintype.card I * b^2
  have hc : N ≤ 16 * (S:ℝ) * exp (a + 4) := by
    apply moment_count (dot u) (likelihood η) (by positivity) hs hb
      (likelihood_nonneg η hη) (total η)
    · rw [total_dot, h1]
    · rw [square_dot, he]
    · exact (fourth_likelihood η hη).trans
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h4) (by positivity))
  have h16 : (16:ℝ) ≤ exp (1 + log 6) := by
    rw [exp_add, exp_log (by norm_num)]
    linarith only [Real.exp_one_gt_d9]
  unfold rate
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  refine hc.trans ?_
  calc
    _ ≤ exp (1 + log 6) * (S : ℝ) * exp (a+4) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h16 (Nat.cast_nonneg _)) (exp_pos _).le
    _ ≤ _ := by
      rw [mul_comm (exp (1 + log 6)), mul_assoc, ← exp_add]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact exp_le_exp.mpr (by unfold a; linarith only [hx])

/-- Pair the signs that differ at just one coordinate. -/
lemma fourth_dot {u : I → ℝ} (hu : u ∈ distSet I) :
    ∑ s : I → Bool, (dot u s)^4 ≤ 3 * (∑ i, u i ^ 2) * ∑ s : I → Bool, (dot u s)^2 := by
  let X := dot u
  have coord (i : I) : ∑ s : I → Bool, sign (s i) * X s ^ 3 ≤
      3 * u i * ∑ s : I → Bool, X s ^ 2 := by
    let flip := fun (s : I → Bool) (j : I) => if i = j then !(s j) else s j
    have invol : Function.Involutive flip := by
      intro s; funext j; by_cases h : i = j <;> simp [flip,h]
    have perm (f : (I → Bool) → ℝ) : ∑ s, f (flip s) = ∑ s, f s :=
      Equiv.sum_comp (invol.toPerm) f
    have diff (s : I → Bool) : X s - X (flip s) = 2*u i*sign (s i) := by
      unfold X dot
      rw [← sum_sub_distrib, sum_eq_single i]
      · cases h : s i <;> simp [flip,h,sign] <;> ring
      · intro j _ hj; simp [flip,Ne.symm hj]
      · simp
    have one (s : I → Bool) : sign (s i) * X s ^ 3 + sign (flip s i) * X (flip s) ^ 3 ≤
        3*u i*(X s ^ 2 + X (flip s) ^ 2) := by
      have hd : sign (s i) * (X s - X (flip s)) = 2*u i := by
        rw [diff]; cases s i <;> simp [sign]
      have hneg : sign (flip s i) = -sign (s i) := by
        cases h : s i <;> simp [flip,h,sign]
      rw [hneg]
      linarith only [congrArg (fun r : ℝ => r*(X s ^ 2 + X s * X (flip s) + X (flip s) ^ 2)) hd,
        mul_nonneg (hu.1 i) (sq_nonneg (X s - X (flip s)))]
    have hh := sum_le_sum (s := univ) (fun s _ => one s)
    rw [sum_add_distrib, ← mul_sum, sum_add_distrib,
      perm (fun s => sign (s i) * X s ^ 3), perm (fun s => X s ^ 2)] at hh
    linarith only [hh]
  calc
    _ = ∑ i, u i * ∑ s : I → Bool, sign (s i) * X s ^ 3 := by
      simp only [Finset.mul_sum]
      rw [sum_comm (f := fun i (s : I → Bool) => u i * (sign (s i) * X s ^ 3))]
      apply sum_congr rfl
      intro s _
      simp only [← mul_assoc, ← sum_mul]
      change X s ^ 4 = X s * X s ^ 3
      ring
    _ ≤ ∑ i, u i * (3 * u i * ∑ s : I → Bool, X s ^ 2) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (coord i) (hu.1 i)
    _ = _ := by
      rw [Finset.mul_sum (a := 3), Finset.sum_mul]
      apply sum_congr rfl
      intro i _
      unfold X; ring

private lemma central_tail {u : I → ℝ} (hu : u ∈ distSet I)
    {b : ℝ} (hb : 0 ≤ b) (hx : Fintype.card I * b^2 ≤ 1/2) :
    2 ^ Fintype.card I * rate (Fintype.card I) b ≤
      (univ.filter fun s : I → Bool => b < dot u s).card := by
  let N := (2:ℝ)^Fintype.card I
  let x := (Fintype.card I : ℝ) * b^2
  let v := ∑ i, u i ^ 2
  let X := dot u
  let T := univ.filter fun s : I → Bool => b < X s
  have hv : 0 < v := positive_variance hu
  have hN : 0 < N := by unfold N; positivity
  have hx0 : 0 ≤ x := by unfold x; positivity
  have h1x : 0 ≤ 1-x := by change x ≤ 1/2 at hx; linarith
  have hbv : b^2 ≤ x*v := by
    have h := sum_mul_sq_le_sq_mul_sq (univ : Finset I) (fun _ => (1 : ℝ)) u
    simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,hu.2] at h
    unfold x v
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg b)]
  let neg := fun s : I → Bool => fun i => !(s i)
  have hn : Function.Involutive neg := by intro s; funext i; simp [neg]
  have symm (s : I → Bool) : X (neg s) = -X s := by
    unfold X dot
    rw [← sum_neg_distrib]
    apply sum_congr rfl; intro i _
    cases h : s i <;> simp [neg,h,sign]
  have perm (f : (I → Bool) → ℝ) : ∑ s, f (neg s) = ∑ s, f s := Equiv.sum_comp hn.toPerm f
  have double (m : ℕ) :
      2 * ∑ s ∈ T, (X s)^m =
        ∑ s, ((if b < X s then X s ^ m else 0) +
              (if b < X (neg s) then X (neg s) ^ m else 0)) := by
    rw [sum_add_distrib, perm (fun s => if b < X s then X s ^ m else 0),
      two_mul]
    simp only [T,sum_filter]
  have h2 : N*v*(1-x) ≤ 2 * ∑ s ∈ T, X s ^ 2 := by
    have hu₂ : ∑ s, X s ^ 2 ≤ 2 * ∑ s ∈ T, X s ^ 2 + ∑ _s : I → Bool, b^2 := by
      rw [double, ← sum_add_distrib]
      refine sum_le_sum fun s _ => ?_
      rw [symm,neg_sq]
      split_ifs with h h' <;> first | linarith [sq_nonneg (X s), sq_nonneg b]
                                    | nlinarith
    rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_bool,nsmul_eq_mul,Nat.cast_pow,
      Nat.cast_ofNat] at hu₂
    have h2' : ∑ s, X s ^ 2 = N*v := square_dot u
    rw [h2'] at hu₂
    linarith only [hu₂, mul_le_mul_of_nonneg_left hbv hN.le]
  have h4 : 2 * ∑ s ∈ T, X s ^ 4 ≤ 3*N*v^2 := by
    refine le_trans (b := ∑ s, X s ^ 4) ?_ ?_
    · rw [double]
      refine sum_le_sum fun s _ => ?_
      rw [symm, show (-X s)^4 = X s^4 by ring]
      split_ifs <;> linarith [show 0 ≤ X s ^ 4 by positivity]
    · refine (fourth_dot hu).trans ?_
      rw [square_dot]
      unfold N v; exact le_of_eq (by ring)
  have bound : N*(1-x)^2 ≤ 6*T.card := by
    have hc := sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) (fun s => X s ^ 2)
    simp only [one_mul, one_pow, ← pow_mul, Nat.reduceMul, sum_const, nsmul_eq_mul, mul_one] at hc
    apply le_of_mul_le_mul_right _ (show 0 < N*v^2 by positivity)
    linarith only [hc, pow_le_pow_left₀ (by positivity) h2 2,
      mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) T.card)]
  have he : exp (-(2*x)) ≤ 1-x := by
    rw [exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _)]
    change x ≤ 1/2 at hx
    nlinarith only [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2*x)) h1x,
      mul_nonneg hx0 (sub_nonneg.mpr hx)]
  have hrate : rate (Fintype.card I) b ≤ (1-x)^2 / 6 := by
    unfold rate
    rw [neg_add, exp_add, exp_neg (log 6), exp_log (by norm_num), ← div_eq_mul_inv]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le he 2)
    rw [← exp_nat_mul]
    apply exp_le_exp.mpr
    push_cast; unfold x at *; linarith only [hx0]
  exact (mul_le_mul_of_nonneg_left hrate hN.le).trans (by linarith only [bound])

/-- A strict one-sided lower tail, uniform in all real probability vectors.
The all-positive outcome covers the remaining thresholds near one. -/
theorem weighted_signs {u : I → ℝ} (hu : u ∈ distSet I)
    {b : ℝ} (hb : 0 ≤ b) (hb' : b < 1) :
    2 ^ Fintype.card I * rate (Fintype.card I) b ≤
      (univ.filter fun s : I → Bool => b < dot u s).card := by
  rcases le_total (Fintype.card I * b^2 : ℝ) (1/2) with hx | hx
  · exact central_tail hu hb hx
  rcases le_total b (1/2) with hb₂ | hb₂
  · exact tilted_tail hu hb hb₂ hx
  have ht : 1 ≤ (univ.filter fun s : I → Bool => b < dot u s).card := by
    apply Nat.one_le_iff_ne_zero.mpr
    apply card_ne_zero.mpr
    exact ⟨fun _ => true, mem_filter.mpr ⟨mem_univ _, by simpa [dot, sign,hu.2] using hb'⟩⟩
  refine le_trans ?_ (Nat.cast_le (α := ℝ) |>.mpr ht)
  rw [Nat.cast_one, ← exp_log (by positivity : 0 < (2:ℝ)^Fintype.card I),
    log_pow, rate, ← exp_add, exp_le_one_iff]
  have h : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h' : (1:ℝ)/4 ≤ b^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (Fintype.card I)),
    mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α := ℝ) (Fintype.card I)),
    Real.log_nonneg (by norm_num : (1:ℝ) ≤ 6), Nat.cast_nonneg (α := ℝ) (Fintype.card I)]

end Lemmata.RelativeNash.SignTail

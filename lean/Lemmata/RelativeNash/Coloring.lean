module

public import Lemmata.RelativeNash.Sampling

@[expose] public section

/-!
A finite proof of partial coloring by weighting the integer codes of signed
sums. We need only upper bounds on sums of exponentials and the finite
geometric series. All sums over the integer code space are truncated.
-/

noncomputable section

namespace Lemmata.RelativeNash.Coloring
open Finset Real

variable {I J : Type} [Fintype I] [Fintype J]

def sign : Bool → ℝ := fun b => if b then 1 else -1

def dot (f : J → ℝ) (s : J → Bool) : ℝ := ∑ j, f j * sign (s j)

lemma two_exp (x : ℝ) : exp x + exp (-x) ≤ 2 * exp (x^2) := by
  by_cases hx : |x| ≤ 1
  · have hn := Real.abs_exp_sub_one_sub_id_le (x := -x) (by rwa [abs_neg])
    have hp := Real.abs_exp_sub_one_sub_id_le hx
    linarith only [(le_abs_self _).trans hp, (le_abs_self _).trans hn, add_one_le_exp (x^2)]
  · push Not at hx
    have hh := mul_le_mul_of_nonneg_left hx.le (abs_nonneg x)
    rw [mul_one, ← sq, sq_abs] at hh
    linarith only [Real.exp_le_exp.mpr ((le_abs_self x).trans hh),
      Real.exp_le_exp.mpr ((neg_le_abs x).trans hh)]

/-- A Rademacher exponential-moment bound with a deliberately loose constant. -/
theorem sum_exp_dot [DecidableEq J] (f : J → ℝ) :
    ∑ s : J → Bool, exp (dot f s) ≤ 2 ^ Fintype.card J * exp (∑ j, (f j)^2) := by
  classical
  calc
    _ = ∏ j, ∑ b : Bool, exp (f j * sign b) := by
      rw [Fintype.prod_sum (κ := fun _ => Bool) (fun j b => exp (f j * sign b))]
      simp only [dot, Real.exp_sum]
    _ ≤ ∏ j, 2 * exp (f j ^ 2) := by
      refine Finset.prod_le_prod₀ (fun j _ => sum_nonneg fun b _ => (exp_pos _).le) ?_
      intro j _
      simpa [Fintype.sum_bool, sign] using two_exp (f j)
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Real.exp_sum]

def bucket (a x : ℝ) := ⌊x/(4*a)⌋₊

/-- Only bins past the central one carry a cost. -/
lemma bucket_cost {a : ℝ} (ha : 0 < a) (x : ℝ) :
    a * (bucket a x : ℝ) ≤ exp (x - 3*a) := by
  by_cases h : bucket a x = 0
  · rw [h, Nat.cast_zero, mul_zero]
    exact (exp_pos _).le
  have hn : (bucket a x : ℝ) ≤ x/(4*a) := (Nat.le_floor_iff' h).mp le_rfl
  have hh := (le_div_iff₀ (by positivity : 0 < 4*a)).mp hn
  have h1 : (1:ℝ) ≤ bucket a x := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  linarith only [add_one_le_exp (x-3*a), hh, mul_le_mul_of_nonneg_left h1 ha.le]

theorem sum_cost [DecidableEq J] {a : ℝ} (ha : 0 < a) (f : J → ℝ)
    (hf : ∑ j, (f j)^2 ≤ a) :
    ∑ s : J → Bool, a * (bucket a (dot f s) : ℝ) ≤
      2 ^ Fintype.card J * exp (-a) := by
  calc
    _ ≤ ∑ s : J → Bool, exp (dot f s - 3*a) := sum_le_sum fun _ _ => bucket_cost ha _
    _ = (∑ s : J → Bool, exp (dot f s)) * exp (-(3*a)) := by
      simp only [sub_eq_add_neg, exp_add, Finset.sum_mul]
    _ ≤ (2 ^ Fintype.card J * exp (∑ j, (f j)^2)) * exp (-(3*a)) :=
      mul_le_mul_of_nonneg_right (sum_exp_dot f) (exp_pos _).le
    _ ≤ _ := by
      rw [mul_assoc, ← exp_add]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [ha, hf])) (by positivity)

lemma close_of_bucket {a x y : ℝ} (ha : 0 < a)
    (hp : bucket a x = bucket a y) (hn : bucket a (-x) = bucket a (-y)) :
    x-y ≤ 8*a := by
  have near (u v : ℝ) (h : bucket a u = bucket a v) :
      u < max v 0 + 4*a := by
    have h1 : u/(4*a) < (bucket a u : ℝ)+1 := Nat.lt_floor_add_one _
    rw [h] at h1
    have h2 : (bucket a v : ℝ) ≤ max v 0/(4*a) := by
      rw [bucket]
      exact (Nat.cast_le.mpr (Nat.floor_mono
        (div_le_div_of_nonneg_right (le_max_left v 0) (by positivity : 0 ≤ 4*a)))).trans
        (Nat.floor_le (by positivity))
    have h3 := (div_lt_iff₀ (by positivity : 0 < 4*a)).mp h1
    have h4 := (le_div_iff₀ (by positivity : 0 < 4*a)).mp h2
    linarith only [h3, h4]
  have h1 := near _ _ hp
  have h2 := near _ _ hn.symm
  rcases le_total 0 y with h | h
  · rw [max_eq_left h] at h1
    linarith
  rw [max_eq_right h] at h1
  rcases le_total 0 (-x) with h' | h'
  · rw [max_eq_left h'] at h2
    linarith
  rw [max_eq_right h'] at h2
  linarith


/-- Number of coordinates on which half the difference has value -1. -/
def drops (s t : J → Bool) : ℕ :=
  (univ.filter fun j => s j = false ∧ t j = true).card

lemma dot_center (s t : J → Bool) :
    dot (fun j => sign (s j)/4) t =
       (Fintype.card J : ℝ)/4 - ((drops s t : ℝ) + drops t s)/2 := by
  have hh (j : J) :
      sign (s j)/4 * sign (t j) = 1/4 -
        ((if s j = false ∧ t j = true then (1:ℝ) else 0) +
         (if t j = false ∧ s j = true then (1:ℝ) else 0))/2 := by
    cases s j <;> cases t j <;> norm_num [sign]
  simp only [dot, hh, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, drops]
  ring

/-- A set of sign vectors with small one-sided distance in either order
is contained in a small Hamming ball around any of its elements. -/
theorem small_ball [DecidableEq J] (S : Finset (J → Bool))
    (h : ∀ s ∈ S, ∀ t ∈ S, 8 * drops s t < Fintype.card J) :
    (S.card : ℝ) ≤ 2 ^ Fintype.card J * exp (-(Fintype.card J : ℝ)/16) := by
  rcases S.eq_empty_or_nonempty with h0 | ⟨s, hs⟩
  · rw [h0, card_empty, Nat.cast_zero]
    positivity
  let d : ℝ := Fintype.card J
  let f := fun j => sign (s j)/4
  have close (t) (ht : t ∈ S) : d/8 ≤ dot f t := by
    have h1 : 8 * (drops s t : ℝ) < d := by unfold d; exact_mod_cast h s hs t ht
    have h2 : 8 * (drops t s : ℝ) < d := by unfold d; exact_mod_cast h t ht s hs
    unfold f
    rw [dot_center]
    unfold d at *
    linarith
  have hnorm : ∑ j, (f j)^2 = d/16 := by
    have hj (j : J) : (f j)^2 = 1/16 := by
      unfold f
      cases s j <;> norm_num [sign]
    simp only [hj, sum_const, card_univ, nsmul_eq_mul, d]
    ring
  apply le_of_mul_le_mul_right _ (exp_pos (d/8))
  calc
    _ = ∑ _t ∈ S, exp (d/8) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ t ∈ S, exp (dot f t) := sum_le_sum fun t ht => exp_le_exp.mpr (close t ht)
    _ ≤ ∑ t, exp (dot f t) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => (exp_pos _).le
    _ ≤ 2 ^ Fintype.card J * exp (∑ j, (f j)^2) := sum_exp_dot _
    _ = _ := by
      rw [hnorm, mul_assoc, ← exp_add]
      unfold d
      ring_nf

lemma geom_cost {a : ℝ} (ha : 1 ≤ a) (n : ℕ) :
    ∑ j ∈ range n, exp (-(a * j)) ≤ exp (2 * exp (-a)) := by
  let r := exp (-a)
  have hr : 0 < r := exp_pos _
  have hr' : r ≤ 1/2 := by
    unfold r
    rw [exp_neg]
    exact (inv_le_comm₀ (by positivity) (by norm_num)).mpr
      (by linarith [add_one_le_exp a])
  have hs : (∑ j ∈ range n, exp (-(a * j))) * (1-r) ≤ 1 := by
    have he (j : ℕ) : exp (-(a * j)) = r ^ j := by
      rw [show -(a * j) = (j:ℝ) * -a by ring, exp_nat_mul]
    simp only [he]
    rw [geom_sum_mul_neg]
    exact sub_le_self _ (by positivity)
  have hb : ∑ j ∈ range n, exp (-(a * j)) ≤ 2*r + 1 := by
    apply le_of_mul_le_mul_right _ (show 0 < 1-r by linarith)
    nlinarith only [hs, mul_le_mul_of_nonneg_left hr' hr.le]
  exact hb.trans (add_one_le_exp _)


def cost (a : ℝ) (c : I → ℕ) : ℝ := ∑ i, a * c i

lemma sum_exp_neg_cost [DecidableEq I] {a : ℝ} (ha : 1 ≤ a) (n : ℕ) :
    ∑ c ∈ Fintype.piFinset (fun _ : I => range n), exp (-cost a c) ≤
      exp (Fintype.card I * (2 * exp (-a))) := by
  calc
    _ = ∑ c ∈ Fintype.piFinset (fun _ : I => range n),
          ∏ i : I, exp (-(a * c i)) := by
      exact sum_congr rfl fun c _ => by rw [cost, ← sum_neg_distrib, exp_sum]
    _ = ∏ _i : I, ∑ j ∈ range n, exp (-(a * j)) :=
      Finset.sum_prod_piFinset (range n) (fun _ : I => fun j : ℕ => exp (-(a * j)))
    _ ≤ ∏ _i : I, exp (2 * exp (-a)) :=
      Finset.prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le)
        (fun _ _ => geom_cost ha n)
    _ = _ := by rw [prod_const, card_univ, exp_nat_mul]

lemma code_upper [DecidableEq J] (code : (J → Bool) → I → ℕ)
    {a : ℝ} (ha : 1 ≤ a)
    (h : ∀ s t, code s = code t → 8 * drops s t < Fintype.card J) :
    ∑ s, exp (-cost a (code s)) ≤ 2 ^ Fintype.card J *
        exp (-(Fintype.card J : ℝ)/16 + Fintype.card I * (2 * exp (-a))) := by
  classical
  let n := (univ : Finset ((J → Bool) × I)).sup (fun x => code x.1 x.2) + 1
  let T := Fintype.piFinset (fun _ : I => range n)
  have hc : ∀ s ∈ (univ : Finset (J → Bool)), code s ∈ T := by
    intro s _
    rw [Fintype.mem_piFinset]
    intro i
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup
      (f := fun x : (J → Bool) × I => code x.1 x.2) (mem_univ (s, i))))
  let U := (2:ℝ) ^ Fintype.card J * exp (-(Fintype.card J : ℝ)/16)
  calc
    _ = ∑ c ∈ T, ∑ _s ∈ univ.filter (fun s => code s = c), exp (-cost a c) :=
      (Finset.sum_fiberwise_of_maps_to' hc (fun c => exp (-cost a c))).symm
    _ ≤ ∑ c ∈ T, U * exp (-cost a c) := by
      apply Finset.sum_le_sum
      intro c _
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      exact small_ball _ fun s hs t ht =>
        h _ _ ((mem_filter.mp hs).2.trans (mem_filter.mp ht).2.symm)
    _ ≤ U * exp (Fintype.card I * (2 * exp (-a))) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_exp_neg_cost ha n) (by unfold U; positivity)
    _ = _ := by unfold U; rw [mul_assoc, ← exp_add]

lemma code_lower [DecidableEq J] (code : (J → Bool) → I → ℕ) {a : ℝ}
    (h : ∀ i, ∑ s, a * (code s i : ℝ) ≤ 2 ^ Fintype.card J * exp (-a)) :
    2 ^ Fintype.card J * exp (-(Fintype.card I : ℝ) * exp (-a)) ≤
      ∑ s, exp (-cost a (code s)) := by
  let b := (Fintype.card I : ℝ) * exp (-a)
  have hs : ∑ s, cost a (code s) ≤ 2 ^ Fintype.card J * b := by
    unfold cost
    rw [sum_comm]
    refine (sum_le_sum (fun i _ => h i)).trans ?_
    rw [sum_const, nsmul_eq_mul, card_univ]
    unfold b
    exact le_of_eq (by ring)
  have hcard : (Fintype.card (J → Bool) : ℝ) = 2 ^ Fintype.card J := by simp
  rw [neg_mul, exp_neg, ← div_eq_mul_inv]
  apply (div_le_iff₀ (exp_pos b)).mpr
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ s, (-cost a (code s) + b + 1) := by
      rw [sum_add_distrib, sum_add_distrib, sum_neg_distrib, sum_const, sum_const,
        nsmul_eq_mul, nsmul_eq_mul, card_univ, hcard]
      linarith only [hs]
    _ ≤ _ := sum_le_sum fun s _ => by rw [← exp_add]; exact add_one_le_exp _


theorem collision [DecidableEq J] (code : (J → Bool) → I → ℕ)
    {a : ℝ} (ha : 1 ≤ a)
    (hsize : 48 * Fintype.card I * exp (-a) < Fintype.card J)
    (h : ∀ i, ∑ s, a * (code s i : ℝ) ≤ 2 ^ Fintype.card J * exp (-a)) :
    ∃ s t, code s = code t ∧ Fintype.card J ≤ 8 * drops s t := by
  by_contra! hsmall
  have up := code_upper code ha hsmall
  have lo := code_lower code h
  have he := le_of_mul_le_mul_left (lo.trans up)
    (by positivity : 0 < (2:ℝ) ^ Fintype.card J)
  linarith only [Real.exp_le_exp.mp he, hsize]

lemma same_signed_buckets [DecidableEq J] (f : I → J → ℝ)
    {a : ℝ} (ha : 1 ≤ a) (hsize : 96 * Fintype.card I * exp (-a) < Fintype.card J)
    (hf : ∀ i, ∑ j, (f i j)^2 ≤ a) :
    ∃ s t, Fintype.card J ≤ 8 * drops s t ∧ ∀ i, |dot (f i) s - dot (f i) t| ≤ 8*a := by
  let g : I × Bool → J → ℝ := fun ib j => sign ib.2 * f ib.1 j
  let code := fun s : J → Bool => fun ib => bucket a (dot (g ib) s)
  have hp : 0 < a := by linarith
  have hg (ib : I × Bool) : ∑ j, (g ib j)^2 ≤ a := by
    obtain ⟨i, b⟩ := ib
    cases b <;> simpa [g, sign] using hf i
  have hsize' : 48 * Fintype.card (I × Bool) * exp (-a) < Fintype.card J := by
    simp only [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hsize]
  obtain ⟨s, t, hc, hst⟩ := collision code ha hsize'
    (fun ib => sum_cost hp (g ib) (hg ib))
  refine ⟨s, t, hst, fun i => ?_⟩
  have hp' : bucket a (dot (f i) s) = bucket a (dot (f i) t) := by
    simpa [code, g, sign, dot] using congrFun hc (i, true)
  have hn' : bucket a (-dot (f i) s) = bucket a (-dot (f i) t) := by
    simpa only [code, g, dot, show sign false = -1 by rfl, one_mul, neg_mul,
      Finset.sum_neg_distrib] using congrFun hc (i, false)
  exact abs_sub_le_iff.mpr ⟨close_of_bucket hp hp' hn', close_of_bucket hp hp'.symm hn'.symm⟩

/-- A partial coloring that removes at least one eighth of the variables
when the entries are multiplied by 1+z. The dimension enters via exp(-a). -/
theorem partial_coloring (b : I → J → ℝ) (r : I → ℝ) (hr : ∀ i, 0 < r i)
    {a : ℝ} (ha : 1 ≤ a) (hsize : 96 * Fintype.card I * exp (-a) < Fintype.card J)
    (hb : ∀ i, ∑ j, (b i j)^2 ≤ (r i)^2) :
    ∃ (z : J → ℝ) (D : Finset J), Fintype.card J ≤ 8 * D.card ∧
       (∀ j ∈ D, z j = -1) ∧ (∀ j, z j = -1 ∨ z j = 0 ∨ z j = 1) ∧
       ∀ i, |∑ j, b i j * z j| ≤ 4 * √a * r i := by
  classical
  have hp : 0 < a := by linarith
  let w := fun i => √a / r i
  have hw (i) : 0 < w i := div_pos (Real.sqrt_pos.mpr hp) (hr i)
  let f := fun i j => w i * b i j
  have hf (i) : ∑ j, (f i j)^2 ≤ a := by
    simp only [f, mul_pow, ← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (hb i) (sq_nonneg _)).trans ?_
    unfold w
    rw [← mul_pow, div_mul_cancel₀ _ (hr i).ne', sq_sqrt hp.le]
  obtain ⟨s, t, hst, h⟩ := same_signed_buckets f ha hsize hf
  let z := fun j => (sign (s j) - sign (t j))/2
  refine ⟨z, univ.filter (fun j => s j = false ∧ t j = true), hst, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨hs, ht⟩ := (mem_filter.mp hj).2
    norm_num [z, sign, hs, ht]
  · intro j
    unfold z
    cases s j <;> cases t j <;> norm_num [sign]
  · intro i
    have hs : dot (f i) s - dot (f i) t = 2 * w i * ∑ j, b i j * z j := by
      rw [dot, dot, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact sum_congr rfl fun j _ => by unfold f z; ring
    have hi := h i
    rw [hs, abs_mul, abs_of_pos (by linarith [hw i] : 0 < 2 * w i)] at hi
    apply le_of_mul_le_mul_left _ (show 0 < 2*w i by linarith [hw i])
    refine hi.trans (le_of_eq ?_)
    have he : w i * r i = √a := div_mul_cancel₀ _ (hr i).ne'
    calc
      8*a = 8 * √a * (w i * r i) := by rw [he, mul_assoc, ← sq, sq_sqrt hp.le]
      _ = _ := by ring

end Lemmata.RelativeNash.Coloring

module

public import Lemmata.BoundedIndependence.LPPCP.Output
public import Lemmata.BoundedIndependence.LPPCP.Proximity.Parity
public import Lemmata.BoundedIndependence.FixedHost.Rank.Linked
public import Lemmata.BoundedIndependence.FixedHost.PSD.Rank
public import Lemmata.BoundedIndependence.Method.Printed
public import Lemmata.BoundedIndependence.Method.Chosen
public import Lemmata.BoundedIndependence.HighRate.Alphabet
public import Lemmata.BoundedIndependence.LemmataBridge.Core
public import Mathlib

/-!
# The exponent 41/44 for the amplified hosts (Corollary 5.2 of the companion paper)

The amplifier of `LPPCP` is stated for a parity system `A` and a right-hand side `b` at distance
exactly `⌊m^(1-a)⌋` from the image of `A`. Its source in `LPPCP` has exponent `1/14`. Here we feed
it the good hosts of `FixedHost` instead, whose vanishing-fraction bound has exponent
`1 - 3a/2 = 41/44` at `a = 1/22`. Both libraries encode a parity system by the sets of variables
of its equations; the lemmas below identify their evaluations, distances and slacks.
-/

@[expose] public section

namespace Lemmata.BoundedIndependence
open Filter Topology Finset Real

namespace Paper

/-! ### One parity system, two encodings -/

lemma parity_eq {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    LPPCP.parity S x = FixedHost.parity S x := by
  have h1 := LPPCP.bit_parity S x
  have h2 := FixedHost.Rank.sign_parity S x
  have hc : LPPCP.chi S x = FixedHost.Rank.chi S x := by
    unfold LPPCP.chi FixedHost.Rank.chi
    refine Finset.prod_congr rfl fun i _ => ?_
    cases x i <;> simp [LPPCP.bit, FixedHost.Rank.sign]
  have he : LPPCP.bit (LPPCP.parity S x) = FixedHost.Rank.sign (FixedHost.parity S x) := by
    rw [h1, h2, hc]
  revert he
  cases LPPCP.parity S x <;> cases FixedHost.parity S x <;>
    norm_num [LPPCP.bit, FixedHost.Rank.sign]

lemma eval_eq {n m : ℕ} (A : LPPCP.System n m) (y : Fin n → Bool) :
    LPPCP.eval A y = FixedHost.Rank.evaluate A y := by
  funext i; exact parity_eq (A i) y

lemma rhs_eq {n m : ℕ} (A : LPPCP.System n m) (b : Fin m → Bool) (x : Fin n → Bool) :
    LPPCP.rhs A b x = FixedHost.Rank.translate A b x := by
  funext i
  simp only [LPPCP.rhs, LPPCP.xor, FixedHost.Rank.translate, eval_eq]

lemma slack_eq {n m : ℕ} (A : LPPCP.System n m) (b : Fin m → Bool) (η : ℝ)
    (x y : Fin n → Bool) :
    LPPCP.slack (LPPCP.rhs A b) (LPPCP.eval A) η x y =
      FixedHost.Rank.gap η (FixedHost.Rank.translate A b x) (FixedHost.Rank.evaluate A y) := by
  rw [LPPCP.slack, FixedHost.Rank.gap, rhs_eq, eval_eq, LPPCP.dist,
    Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fin]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  cases FixedHost.Rank.translate A b x i <;> cases FixedHost.Rank.evaluate A y i <;>
    simp [LPPCP.val, FixedHost.Rank.bitCost]

lemma wt_eq {n m : ℕ} (A : LPPCP.System n m) (b : Fin m → Bool) (z : Fin n → Bool) :
    LPPCP.wt (LPPCP.rhs A b z) = (FixedHost.Rank.wt A b z : ℝ) := by
  rw [LPPCP.wt, FixedHost.Rank.wt, rhs_eq]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [FixedHost.Rank.translate, FixedHost.Rank.evaluate]
  cases b i ^^ FixedHost.parity (A i) z <;> simp [LPPCP.val]

lemma minimum_of_distance {n m : ℕ} {A : LPPCP.System n m} {b : Fin m → Bool} {e : ℕ}
    (h : FixedHost.Rank.Distance A b e) : LPPCP.Minimum A b e := by
  refine ⟨fun z => ?_, ?_⟩
  · rw [wt_eq]; exact_mod_cast h.1 z
  · obtain ⟨z, hz⟩ := h.2
    exact ⟨z, by rw [wt_eq, hz]⟩

/-! ### The vanishing-fraction bound for nonnegative factorizations -/

/-- The bound of `FixedHost.Rank.near_lp`, for nonnegative factorizations of the slack matrix
instead of linear programs. -/
theorem near_rank {a ρ κ : ℝ} (ha : 0 ≤ a) (ha' : a < 2/3) (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (hκ : 0 < κ) :
    ∃ c : ℝ, 0 < c ∧ ∃ M : ℕ, ∀ (I V : Type) [DecidableEq I] [Fintype I]
      [Nonempty I] [DecidableEq V] [Fintype V], M ≤ Fintype.card I →
      ∀ (S : I → Finset V) (d : ℕ), κ*Fintype.card I ≤ (d:ℝ) →
        FixedHost.Rank.IndependentTo S (2*d) → ∀ (b : I → Bool) (J : Type) [Fintype J],
        FixedHost.Rank.NNFactors (fun x y => FixedHost.Rank.gap
            (ρ * FixedHost.Rank.radiusAt (Fintype.card I) a / Fintype.card I)
            (FixedHost.Rank.translate S b x) (FixedHost.Rank.evaluate S y)) J →
        exp (c * (Fintype.card I:ℝ)^FixedHost.Rank.nearDegree a) ≤ Fintype.card J := by
  obtain ⟨m, hm⟩ := eventually_atTop.1 (FixedHost.Rank.near_arithmetic ha' hρ hκ)
  obtain ⟨M, hM⟩ := exists_nat_gt m
  refine ⟨FixedHost.Rank.coeffNear κ ρ/2, half_pos (FixedHost.Rank.coeffNear_pos hκ hρ), M, ?_⟩
  intro I V _ _ _ _ _ hsize S d hd hu b J _ G
  have h := hM.le.trans (show (M:ℝ) ≤ Fintype.card I by exact_mod_cast hsize)
  have hc : 1 ≤ (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos (α := I)
  have hs := FixedHost.Rank.near_shift hc ha (by linarith) hρ hρ'
  have hd' : 1 ≤ d := by
    have hp : (0:ℝ) < d := lt_of_lt_of_le (by positivity) hd
    exact_mod_cast hp
  have hb := FixedHost.Rank.separated (FixedHost.Rank.translate_uniform hu b)
    (FixedHost.Rank.evaluate_uniform hu) le_rfl hd' hs.1 hs.2 G
  exact hm _ h _ _ (Fintype.card J) le_rfl hs.2 hd (by linarith)

/-- The same bound for positive semidefinite factorizations, up to an additive `2`. -/
theorem near_rank_psd {a ρ κ : ℝ} (ha : 0 ≤ a) (ha' : a < 2/3) (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (hκ : 0 < κ) :
    ∃ c : ℝ, 0 < c ∧ ∃ M : ℕ, ∀ (I V : Type) [DecidableEq I] [Fintype I]
      [Nonempty I] [DecidableEq V] [Fintype V], M ≤ Fintype.card I →
      ∀ (S : I → Finset V) (d : ℕ), κ*Fintype.card I ≤ (d:ℝ) →
        FixedHost.Rank.IndependentTo S (2*d) → ∀ (b : I → Bool) (J : Type) [Fintype J],
        FixedHost.Rank.PSD.Factors (fun x y => FixedHost.Rank.gap
            (ρ * FixedHost.Rank.radiusAt (Fintype.card I) a / Fintype.card I)
            (FixedHost.Rank.translate S b x) (FixedHost.Rank.evaluate S y)) J →
        exp (c * (Fintype.card I:ℝ)^FixedHost.Rank.nearDegree a) ≤ Fintype.card J + 2 := by
  obtain ⟨m, hm⟩ := eventually_atTop.1 (FixedHost.Rank.near_arithmetic ha' hρ hκ)
  obtain ⟨M, hM⟩ := exists_nat_gt m
  refine ⟨FixedHost.Rank.coeffNear κ ρ/2/4, by have := FixedHost.Rank.coeffNear_pos hκ hρ; positivity,
    M, ?_⟩
  intro I V _ _ _ _ _ hsize S d hd hu b J _ G
  have h := hM.le.trans (show (M:ℝ) ≤ Fintype.card I by exact_mod_cast hsize)
  have hc : 1 ≤ (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos (α := I)
  have hs := FixedHost.Rank.near_shift hc ha (by linarith) hρ hρ'
  have hd' : 1 ≤ d := by
    have hp : (0:ℝ) < d := lt_of_lt_of_le (by positivity) hd
    exact_mod_cast hp
  have hb := FixedHost.Rank.PSD.separated (FixedHost.Rank.translate_uniform hu b)
    (FixedHost.Rank.evaluate_uniform hu) le_rfl hd' hs.1 hs.2 G
  set r : ℝ := (Fintype.card J : ℝ) with hr
  have hr0 : 0 ≤ r := by positivity
  -- `108 r^2 ≤ 36 ((r+2)^4 + 1)`, since `(r+2)^2 ≥ 4 (r+1) ≥ 4 r`
  have hq : 108 * r^2 ≤ 36 * ((r+2)^4 + 1) := by nlinarith [sq_nonneg (r+2), sq_nonneg r]
  have he := hm _ h _ _ ((r+2)^4) le_rfl hs.2 hd (hb.trans hq)
  have hpos : (0:ℝ) ≤ r + 2 := by linarith
  apply (pow_le_pow_iff_left₀ (Real.exp_pos _).le hpos (by decide : 4 ≠ 0)).mp
  rw [← Real.exp_nat_mul]
  refine le_trans (Real.exp_le_exp.mpr (le_of_eq ?_)) he
  push_cast; ring

/-! ### The amplified hosts with exponent 41/44 -/

/-- **Corollary 5.2 of the companion paper, exponent `41/44`.** For every `0 < ρ < 1` there are
amplifier constants `0 < u < v < 1` (`u = mix 1 d * c / (K+1)`, `v = mix 1 d * h / (K+1)`) and
fixed hosts `LPPCP.Amplified` with `L n` equations on `3 n` variables, failure at least `v`
everywhere, on which every common linear program certifying failure at least `u` has at least
`exp(κ m^(41/44))` inequalities, `m = L n`, for all large `n`. -/
theorem amplified_41_44 {ρ : ℝ} (hρ : 0 < ρ) (hr : ρ < 1) :
    let γ := (1-ρ)/8
    ∃ (L K d t : ℕ) (c h κ : ℝ), 0 < L ∧ 0 < κ ∧
      0 < LPPCP.mix 1 d * c / (K+1:ℝ) ∧
      LPPCP.mix 1 d * c / (K+1:ℝ) < LPPCP.mix 1 d * h / (K+1:ℝ) ∧
      LPPCP.mix 1 d * h / (K+1:ℝ) < 1 ∧ ∀ᶠ n : ℕ in atTop,
      Nonempty (LPPCP.Amplified (3*n) (L*n) L (LPPCP.sampleSize (L*n) γ) K d t ρ c h
        (exp (κ*((L*n:ℕ):ℝ)^(41/44:ℝ)))) := by
  intro γ
  have hg : 0 < γ := by unfold γ; linarith
  obtain ⟨K, d, t, c, h, h₁, h₂, h₃, reduce⟩ := LPPCP.amplify_linear hρ hr
  obtain ⟨L, κ₀, S, D, hL, hκ₀, hgood, -⟩ :=
    FixedHost.Rank.linked_families (δ := 1/4) (by norm_num) (by norm_num)
  obtain ⟨c', hc', M₀, hnear⟩ := near_rank (a := 1/22) (ρ := ρ) (κ := κ₀) (by norm_num)
    (by norm_num) hρ hr.le hκ₀
  refine ⟨L, K, d, t, c, h, c'/2, hL, by positivity, h₁, h₂, h₃, ?_⟩
  have ht : Tendsto (fun n : ℕ => L*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hL) tendsto_id
  have habs := LPPCP.exponential_absorbs (by norm_num : (0:ℝ) < 41/44) hc'
    (by positivity : (0:ℝ) < 7+128/γ^4)
  filter_upwards [hgood, ht.eventually habs, ht.eventually (eventually_ge_atTop (max 1 M₀)),
    ht.eventually (LPPCP.near_bounds (a := 1/22) (δ := 1/4) (by norm_num) (by norm_num)
      (by norm_num))] with n hG habs hm hk
  set m := L*n with hmdef
  have hm1 : 1 ≤ m := le_of_max_le_left hm
  have hm' : 0 < m := hm1
  set e := LPPCP.nearDistance (1/22) m with hedef
  -- a set of far rows of size `e`
  have hle : e ≤ (D n).card := by
    have h1 : (e:ℝ) < (1/4)*m := hk.2.2
    have h2 := hG.far
    have : (e:ℝ) < (D n).card := by linarith
    exact_mod_cast this.le
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hle
  have hdist := hG.nearest T hT
  rw [hTc] at hdist
  let A : LPPCP.System (3*n) m := S n
  let b : LPPCP.Cube m := FixedHost.Rank.word T
  have hmin : LPPCP.Minimum A b e := minimum_of_distance hdist
  have hreg : LPPCP.Regular3Xor A L := ⟨hG.triple, hG.regular, hG.simple⟩
  let D' := (e:ℝ)
  let δ := D'/m
  have hmr : (0:ℝ) < m := by exact_mod_cast hm'
  have he : δ*m = D' := div_mul_cancel₀ _ hmr.ne'
  have hδ' : δ ≤ 1 := by
    have : (e:ℝ) < (1/4)*m := hk.2.2
    exact (div_le_one hmr).mpr (by linarith)
  have hsep (x y) : δ ≤ LPPCP.dist (LPPCP.rhs A b x) (LPPCP.eval A y) / m :=
    (le_div_iff₀ hmr).mpr (he.trans_le ((hmin.translate x).1 y))
  obtain ⟨Q⟩ := reduce _ A hm' (show 1 ≤ δ*m by rw [he]; exact hk.1) hδ' hsep
  -- the rank bound of the source slack, from the good host
  obtain ⟨d₀, hd₀, hu⟩ := hG.independent
  have hrank : LPPCP.RankLB (LPPCP.slack (LPPCP.rhs A b) (LPPCP.eval A) (ρ*δ))
      (exp (c' * (m:ℝ)^(41/44:ℝ))) := by
    rintro r ⟨J, _, hJ, ⟨F⟩⟩
    have G : FixedHost.Rank.NNFactors (fun x y => FixedHost.Rank.gap
        (ρ * FixedHost.Rank.radiusAt (Fintype.card (Fin m)) (1/22) / Fintype.card (Fin m))
        (FixedHost.Rank.translate A b x) (FixedHost.Rank.evaluate A y)) J :=
      ⟨F.left, F.right, F.left_nn, F.right_nn, fun x y => by
        have hr' : FixedHost.Rank.radiusAt (m:ℝ) (1/22) = e := by rw [hedef]; rfl
        have hη : ρ * (FixedHost.Rank.radiusAt (m:ℝ) (1/22) : ℝ) / m = ρ * δ := by
          rw [hr']; simp only [δ, D']; ring
        rw [← F.expand, slack_eq, Fintype.card_fin, hη]⟩
    have hsize : M₀ ≤ Fintype.card (Fin m) := by
      rw [Fintype.card_fin]; exact le_of_max_le_right hm
    have hd' : κ₀ * Fintype.card (Fin m) ≤ (d₀:ℝ) := by rw [Fintype.card_fin]; exact hd₀
    have : Nonempty (Fin m) := ⟨⟨0, hm'⟩⟩
    have hb := hnear (Fin m) (Fin (3*n)) hsize A d₀ hd' hu b J G
    rw [Fintype.card_fin,
      show FixedHost.Rank.nearDegree (1/22) = 41/44 by
        norm_num [FixedHost.Rank.nearDegree]] at hb
    exact hb.trans (by exact_mod_cast hJ)
  refine ⟨⟨A, hreg, b, hmin, Q, ?_⟩⟩
  intro I V _ _ _ P
  have : Nonempty (LPPCP.Assignment (LPPCP.sampleSize m γ) Q.p K Q.R) :=
    ⟨Q.E (LPPCP.zeroWord _)⟩
  have hlp := P.size (Q.rank hrank)
  linarith only [hlp, habs, LPPCP.cost_polynomial hm' hg Q.B]

/-- **Corollary 5.2 of the companion paper, linear and semidefinite.** For every `0 < ρ < 1`
there are amplifier constants `0 < u < v < 1` (`u = mix 1 d * c / (K+1)`,
`v = mix 1 d * h / (K+1)`) and, for all large `n`, fixed hosts `A` with `m = L n` equations on
`3 n` variables, on which every assignment fails at least the fraction `v` of the quadratic
checks, while certifying failure at least `u` needs linear formulations of size
`exp(κ m^(41/44))` and semidefinite formulations of size `exp(κ' m^(41/44))`. The problem has
the rows `x` as instances, the assignments `w` as solutions and the failure fraction as value. -/
theorem shrinking_gap {ρ : ℝ} (hρ : 0 < ρ) (hr : ρ < 1) :
    let γ := (1-ρ)/8
    ∃ (L K d t : ℕ) (c h κ κ' : ℝ), 0 < L ∧ 0 < κ ∧ 0 < κ' ∧
      0 < LPPCP.mix 1 d * c / (K+1:ℝ) ∧
      LPPCP.mix 1 d * c / (K+1:ℝ) < LPPCP.mix 1 d * h / (K+1:ℝ) ∧
      LPPCP.mix 1 d * h / (K+1:ℝ) < 1 ∧ ∀ᶠ n : ℕ in atTop,
      ∃ A : LPPCP.Amplified (3*n) (L*n) L (LPPCP.sampleSize (L*n) γ) K d t ρ c h
          (exp (κ*((L*n:ℕ):ℝ)^(41/44:ℝ))),
        (⌈exp (κ*((L*n:ℕ):ℝ)^(41/44:ℝ))⌉₊ : ℕ∞) ≤
          Lemmata.ExtendedFormulations.fcLP (-1)
            (fun x w => LPPCP.violation 1 d A.Q.C (LPPCP.eval A.Q.B (LPPCP.rhs A.A A.b x)) w)
            (fun _ => LPPCP.mix 1 d * c / (K+1:ℝ)) (fun _ => LPPCP.mix 1 d * h / (K+1:ℝ)) ∧
        (⌈exp (κ'*((L*n:ℕ):ℝ)^(41/44:ℝ))⌉₊ : ℕ∞) ≤
          Lemmata.ExtendedFormulations.fcSDP (-1)
            (fun x w => LPPCP.violation 1 d A.Q.C (LPPCP.eval A.Q.B (LPPCP.rhs A.A A.b x)) w)
            (fun _ => LPPCP.mix 1 d * c / (K+1:ℝ)) (fun _ => LPPCP.mix 1 d * h / (K+1:ℝ)) := by
  intro γ
  have hg : 0 < γ := by unfold γ; linarith
  obtain ⟨K, d, t, c, h, h₁, h₂, h₃, reduce⟩ := LPPCP.amplify_linear hρ hr
  obtain ⟨L, κ₀, S, D, hL, hκ₀, hgood, -⟩ :=
    FixedHost.Rank.linked_families (δ := 1/4) (by norm_num) (by norm_num)
  obtain ⟨c', hc', M₀, hnear⟩ := near_rank (a := 1/22) (ρ := ρ) (κ := κ₀) (by norm_num)
    (by norm_num) hρ hr.le hκ₀
  obtain ⟨c₂, hc₂, M₂, hnear₂⟩ := near_rank_psd (a := 1/22) (ρ := ρ) (κ := κ₀) (by norm_num)
    (by norm_num) hρ hr.le hκ₀
  refine ⟨L, K, d, t, c, h, c'/2, c₂/2, hL, by positivity, by positivity, h₁, h₂, h₃, ?_⟩
  have ht : Tendsto (fun n : ℕ => L*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hL) tendsto_id
  have habs := LPPCP.exponential_absorbs (by norm_num : (0:ℝ) < 41/44) hc'
    (by positivity : (0:ℝ) < 7+128/γ^4)
  have habs₂ := LPPCP.exponential_absorbs (by norm_num : (0:ℝ) < 41/44) hc₂
    (by positivity : (0:ℝ) < 10+128/γ^4)
  filter_upwards [hgood, ht.eventually habs, ht.eventually habs₂,
    ht.eventually (eventually_ge_atTop (max 1 (max M₀ M₂))),
    ht.eventually (LPPCP.near_bounds (a := 1/22) (δ := 1/4) (by norm_num) (by norm_num)
      (by norm_num))] with n hG habs habs₂ hm hk
  set m := L*n with hmdef
  have hm1 : 1 ≤ m := le_of_max_le_left hm
  have hm' : 0 < m := hm1
  set e := LPPCP.nearDistance (1/22) m with hedef
  have hle : e ≤ (D n).card := by
    have h1 : (e:ℝ) < (1/4)*m := hk.2.2
    have h2 := hG.far
    have : (e:ℝ) < (D n).card := by linarith
    exact_mod_cast this.le
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hle
  have hdist := hG.nearest T hT
  rw [hTc] at hdist
  let A : LPPCP.System (3*n) m := S n
  let b : LPPCP.Cube m := FixedHost.Rank.word T
  have hmin : LPPCP.Minimum A b e := minimum_of_distance hdist
  have hreg : LPPCP.Regular3Xor A L := ⟨hG.triple, hG.regular, hG.simple⟩
  let D' := (e:ℝ)
  let δ := D'/m
  have hmr : (0:ℝ) < m := by exact_mod_cast hm'
  have he : δ*m = D' := div_mul_cancel₀ _ hmr.ne'
  have hδ' : δ ≤ 1 := by
    have : (e:ℝ) < (1/4)*m := hk.2.2
    exact (div_le_one hmr).mpr (by linarith)
  have hsep (x y) : δ ≤ LPPCP.dist (LPPCP.rhs A b x) (LPPCP.eval A y) / m :=
    (le_div_iff₀ hmr).mpr (he.trans_le ((hmin.translate x).1 y))
  obtain ⟨Q⟩ := reduce _ A hm' (show 1 ≤ δ*m by rw [he]; exact hk.1) hδ' hsep
  obtain ⟨d₀, hd₀, hu⟩ := hG.independent
  have : Nonempty (Fin m) := ⟨⟨0, hm'⟩⟩
  have hd' : κ₀ * Fintype.card (Fin m) ≤ (d₀:ℝ) := by rw [Fintype.card_fin]; exact hd₀
  have hr' : FixedHost.Rank.radiusAt (m:ℝ) (1/22) = e := by rw [hedef]; rfl
  have hη : ρ * (FixedHost.Rank.radiusAt (m:ℝ) (1/22) : ℝ) / m = ρ * δ := by
    rw [hr']; simp only [δ, D']; ring
  have hdeg : FixedHost.Rank.nearDegree (1/22) = 41/44 := by
    norm_num [FixedHost.Rank.nearDegree]
  -- the source bounds, from the good host
  have hrank : LPPCP.RankLB (LPPCP.slack (LPPCP.rhs A b) (LPPCP.eval A) (ρ*δ))
      (exp (c' * (m:ℝ)^(41/44:ℝ))) := by
    rintro r ⟨J, _, hJ, ⟨F⟩⟩
    have G : FixedHost.Rank.NNFactors (fun x y => FixedHost.Rank.gap
        (ρ * FixedHost.Rank.radiusAt (Fintype.card (Fin m)) (1/22) / Fintype.card (Fin m))
        (FixedHost.Rank.translate A b x) (FixedHost.Rank.evaluate A y)) J :=
      ⟨F.left, F.right, F.left_nn, F.right_nn, fun x y => by
        rw [← F.expand, slack_eq, Fintype.card_fin, hη]⟩
    have hsize : M₀ ≤ Fintype.card (Fin m) := by
      rw [Fintype.card_fin]; exact le_trans (le_max_left _ _) (le_of_max_le_right hm)
    have hb := hnear (Fin m) (Fin (3*n)) hsize A d₀ hd' hu b J G
    rw [Fintype.card_fin, hdeg] at hb
    exact hb.trans (by exact_mod_cast hJ)
  have hpsd : ∀ r : ℕ, Lemmata.ExtendedFormulations.psdRank
      (LPPCP.slack (LPPCP.rhs A b) (LPPCP.eval A) (ρ*δ) : Matrix _ _ ℝ) ≤ r →
      exp (c₂ * (m:ℝ)^(41/44:ℝ)) ≤ r + 2 := by
    intro r hrk
    obtain ⟨F⟩ := Method.psdFactors_of_rank hrk
    have G : FixedHost.Rank.PSD.Factors (fun x y => FixedHost.Rank.gap
        (ρ * FixedHost.Rank.radiusAt (Fintype.card (Fin m)) (1/22) / Fintype.card (Fin m))
        (FixedHost.Rank.translate A b x) (FixedHost.Rank.evaluate A y)) (Fin r) :=
      ⟨F.left, F.right, F.left_pos, F.right_pos, fun x y => by
        rw [← F.value, slack_eq, Fintype.card_fin, hη]⟩
    have hsize : M₂ ≤ Fintype.card (Fin m) := by
      rw [Fintype.card_fin]; exact le_trans (le_max_right _ _) (le_of_max_le_right hm)
    have hb := hnear₂ (Fin m) (Fin (3*n)) hsize A d₀ hd' hu b (Fin r) G
    rwa [Fintype.card_fin, Fintype.card_fin, hdeg] at hb
  -- the amplified host
  have hard : ∀ {I V : Type} [Fintype I] [AddCommGroup V] [Module ℝ V],
      LPPCP.Formulation (LPPCP.output 1 d Q.C (LPPCP.eval Q.B ∘ LPPCP.rhs A b) c) I V →
      exp (c'/2*(m:ℝ)^(41/44:ℝ)) ≤ Fintype.card I := by
    intro I V _ _ _ P
    have : Nonempty (LPPCP.Assignment (LPPCP.sampleSize m γ) Q.p K Q.R) :=
      ⟨Q.E (LPPCP.zeroWord _)⟩
    have hlp := P.size (Q.rank hrank)
    linarith only [hlp, habs, LPPCP.cost_polynomial hm' hg Q.B]
  let Amp : LPPCP.Amplified (3*n) m L (LPPCP.sampleSize m γ) K d t ρ c h
      (exp (c'/2*(m:ℝ)^(41/44:ℝ))) := ⟨A, hreg, b, hmin, Q, hard⟩
  refine ⟨Amp, ?_, ?_⟩
  · -- linear programs: every row is sound, and the slack is the amplified output
    have hsound : ∀ x, Lemmata.ExtendedFormulations.IsSoundInstance (-1)
        (fun x w => LPPCP.violation 1 d Q.C (LPPCP.eval Q.B (LPPCP.rhs A b x)) w)
        (fun _ => LPPCP.mix 1 d * h / (K+1:ℝ)) x := by
      intro x s; have := Q.sound x s; simp only; linarith
    refine LemmataBridge.allRows_fcLP (by norm_num) _ _ _ hsound ?_
    intro I V _ _ _ P
    have hfun : (fun x w => (-1:ℝ) * (LPPCP.mix 1 d * c / (K+1:ℝ) -
        LPPCP.violation 1 d Q.C (LPPCP.eval Q.B (LPPCP.rhs A b x)) w)) =
        LPPCP.output 1 d Q.C (LPPCP.eval Q.B ∘ LPPCP.rhs A b) c := by
      funext x w; simp only [LPPCP.output, Function.comp]; ring
    rw [hfun] at P
    exact hard P
  · -- semidefinite programs: Theorem 2.4 for the encoded columns, plus the remainder
    have hsound : ∀ x, Lemmata.ExtendedFormulations.IsSoundInstance (-1)
        (fun x w => LPPCP.violation 1 d Q.C (LPPCP.eval Q.B (LPPCP.rhs A b x)) w)
        (fun _ => LPPCP.mix 1 d * h / (K+1:ℝ)) (id x) := by
      intro x s; have := Q.sound x s; simp only [id]; linarith
    have hmix : (0:ℝ) ≤ (K+1:ℝ) / LPPCP.mix 1 d := by unfold LPPCP.mix; positivity
    let N : LPPCP.Cube (3*n) → LPPCP.Cube (3*n) → ℝ := fun x y =>
      (K+1:ℝ) / LPPCP.mix 1 d * LPPCP.output 1 d Q.C (LPPCP.eval Q.B ∘ LPPCP.rhs A b) c x (Q.E y)
    have hN := (Method.reduction_ranks (τ := -1) (by norm_num)
      (fun x w => LPPCP.violation 1 d Q.C (LPPCP.eval Q.B (LPPCP.rhs A b x)) w)
      (fun _ => LPPCP.mix 1 d * c / (K+1:ℝ)) (fun _ => LPPCP.mix 1 d * h / (K+1:ℝ)) id hsound
      Q.E (fun _ => (K+1:ℝ) / LPPCP.mix 1 d) (fun _ => 0) (fun _ => hmix) (fun _ => le_rfl) N
      (fun x y => by simp only [N, LPPCP.output, Function.comp, id]; ring)).2
    let Rm : LPPCP.Cube (3*n) → LPPCP.Cube (3*n) → ℝ := fun x y =>
      LPPCP.residual Q.B Q.α (LPPCP.xor (LPPCP.rhs A b x) (LPPCP.eval A y))
    have hR : Lemmata.ExtendedFormulations.nonnegRank (Rm : Matrix _ _ ℝ) ≤ LPPCP.cost Q.B :=
      LemmataBridge.rankLE_iff.mp Q.loss
    have hsplit : (fun x y => Q.α * LPPCP.slack (LPPCP.rhs A b) (LPPCP.eval A) (ρ*δ) x y :
        Matrix _ _ ℝ) = (N : Matrix _ _ ℝ) + (Rm : Matrix _ _ ℝ) := by
      funext x y; simp only [N, Rm]; exact Q.identity x y
    have hsmul : Lemmata.ExtendedFormulations.psdRank
        (LPPCP.slack (LPPCP.rhs A b) (LPPCP.eval A) (ρ*δ) : Matrix _ _ ℝ) ≤
        Lemmata.ExtendedFormulations.psdRank
          (fun x y => Q.α * LPPCP.slack (LPPCP.rhs A b) (LPPCP.eval A) (ρ*δ) x y :
            Matrix _ _ ℝ) := by
      have := HighRate.psdRank_smul (Q.α)⁻¹ (inv_nonneg.mpr Q.pos.le)
        (fun x y => Q.α * LPPCP.slack (LPPCP.rhs A b) (LPPCP.eval A) (ρ*δ) x y : Matrix _ _ ℝ)
      have heq : (LPPCP.slack (LPPCP.rhs A b) (LPPCP.eval A) (ρ*δ) : Matrix _ _ ℝ) =
          (fun x y => (Q.α)⁻¹ * (Q.α * LPPCP.slack (LPPCP.rhs A b) (LPPCP.eval A) (ρ*δ) x y) :
            Matrix _ _ ℝ) := by
        funext x y; field_simp [Q.pos.ne']
      exact (congrArg (fun M : Matrix _ _ ℝ => Lemmata.ExtendedFormulations.psdRank M) heq).le.trans this
    apply Lemmata.ExtendedFormulations.enat_le_of_forall_nat
    intro r hrk
    have hchain : Lemmata.ExtendedFormulations.psdRank
        (LPPCP.slack (LPPCP.rhs A b) (LPPCP.eval A) (ρ*δ) : Matrix _ _ ℝ) ≤
        ((r + 1 + LPPCP.cost Q.B : ℕ) : ℕ∞) := by
      refine hsmul.trans ?_
      rw [hsplit]
      refine (Lemmata.ExtendedFormulations.psdRank_add _ _).1.trans ?_
      have h1 : Lemmata.ExtendedFormulations.psdRank (N : Matrix _ _ ℝ) ≤ (r:ℕ∞) + 1 :=
        hN.trans (by gcongr)
      have h2 := (Lemmata.ExtendedFormulations.Proof.psdRank_le_nonnegRank _).trans hR
      push_cast
      exact add_le_add h1 h2
    have hb := hpsd _ hchain
    have hc := LPPCP.cost_polynomial hm' hg Q.B
    have hm3 : (1:ℝ) ≤ (m:ℝ)^3 := one_le_pow₀ (by exact_mod_cast hm1)
    have hfin : exp (c₂/2*(m:ℝ)^(41/44:ℝ)) ≤ r := by
      push_cast at hb
      nlinarith [habs₂, hb, hc, hm3]
    exact_mod_cast Nat.ceil_le.mpr hfin

end Paper

end Lemmata.BoundedIndependence

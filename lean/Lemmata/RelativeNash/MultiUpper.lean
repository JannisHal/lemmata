module

public import Lemmata.RelativeNash.Empirical
public import Lemmata.RelativeNash.Compression
public import Lemmata.RelativeNash.Sharp

@[expose] public section

/-!
# The support upper bound for finitely many players (Theorem 4.1, Main Theorem 3)

We follow the proof in Section 4. Normalize, reserve with the distributions of
(3.3) and take the free marginals `p` of Lemma 3.1. Then replace the free
marginals one player at a time by sparse distributions, using the
sparsification lemma (`Compression.logarithmic_thin`) on the pure deviation
payoffs of all other players, viewed as linear functions of the replaced
marginal. The errors add up over the `k` steps.
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace Lemmata.RelativeNash.Multi
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {α : ι → Type}
  [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]

/-! ## Linearity in one opponent's strategy -/

lemma others_update_ne (y : Mixed α) {i j : ι} (hij : j ≠ i) (r : α j → ℝ) (s : Pure α) :
    others (Function.update y j r) i s =
      r (s j) * ∏ l ∈ (univ.erase i).erase j, y l (s l) := by
  unfold others
  rw [← Finset.mul_prod_erase (univ.erase i) _ (mem_erase.mpr ⟨hij, mem_univ j⟩)]
  congr 1
  · simp
  · exact prod_congr rfl fun l hl => by rw [Function.update_of_ne (ne_of_mem_erase hl)]

/-- Deviation payoffs are linear in the strategy of any one opponent. -/
lemma dev_update_linear (A : ι → Pure α → ℝ) (y : Mixed α) {i j : ι} (hij : j ≠ i)
    (r : α j → ℝ) (c : α i) :
    dev A (Function.update y j r) i c =
      ∑ d, r d * dev A (Function.update y j (fun e => if e = d then 1 else 0)) i c := by
  unfold dev devPay
  simp only [others_update_ne y hij, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun s _ => ?_
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq univ (s j)]
  simp only [mem_univ, ite_true]
  split_ifs <;> ring

lemma mixP_update (t : ℝ) (q b : Mixed α) (j : ι) (r : α j → ℝ) :
    mixP t (Function.update q j r) b = Function.update (mixP t q b) j (mix t r (b j)) := by
  funext l
  by_cases h : l = j
  · subst h; simp [mixP]
  · simp [mixP, Function.update_of_ne h]

/-- Deviation payoffs at the reserved profile. -/
def D (A : ι → Pure α → ℝ) (t : ℝ) (b q : Mixed α) (i : ι) (c : α i) : ℝ :=
  dev A (mixP t q b) i c

lemma D_update_self (A : ι → Pure α → ℝ) (t : ℝ) (b q : Mixed α) (j : ι) (r : α j → ℝ)
    (c : α j) : D A t b (Function.update q j r) j c = D A t b q j c := by
  unfold D
  rw [mixP_update, dev_update]

/-- `D` is affine, hence linear on distributions, in the replaced marginal. -/
lemma D_update_avg (A : ι → Pure α → ℝ) (t : ℝ) (b q : Mixed α) {i j : ι} (hij : j ≠ i)
    {r : α j → ℝ} (hr : ∑ d, r d = 1) (c : α i) :
    D A t b (Function.update q j r) i c =
      avg r (fun d => D A t b (Function.update q j (fun e => if e = d then 1 else 0)) i c) := by
  unfold D avg
  simp only [mixP_update]
  rw [dev_update_linear A _ hij]
  have hmix : ∀ e, mix t r (b j) e = ∑ d, r d * mix t (fun e => if e = d then 1 else 0) (b j) e := by
    intro e
    simp only [mix, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, hr]
    simp [mul_ite, mul_comm]
  simp only [hmix, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [dev_update_linear A _ hij (mix t _ (b j)), Finset.mul_sum]
  exact sum_congr rfl fun e _ => by ring

/-- An action used by a best reply attains the best value. -/
lemma reply_support {β : Type} [Fintype β] {u p : β → ℝ} (hp : p ∈ replies u) {a : β}
    (ha : 0 < p a) : u a = avg p u := by
  refine le_antisymm (hp.2 a) ?_
  by_contra hlt
  push Not at hlt
  have : avg p u < avg p u := by
    calc avg p u = ∑ c, p c * u c := rfl
      _ < ∑ c, p c * avg p u := by
          refine Finset.sum_lt_sum (fun c _ => mul_le_mul_of_nonneg_left (hp.2 c) (hp.1.1 c))
            ⟨a, mem_univ a, mul_lt_mul_of_pos_left hlt ha⟩
      _ = avg p u := by rw [← Finset.sum_mul, hp.1.2, one_mul]
  exact lt_irrefl _ this

lemma dev_ge_floor {A : ι → Pure α → ℝ} {f : ℝ} (hf : ∀ i s, f ≤ A i s) {y : Mixed α}
    (hy : Dist y) (i : ι) (c : α i) : f ≤ dev A y i c := by
  have key : dev (fun _ _ => f) y i c ≤ dev A y i c := by
    unfold dev devPay
    exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hf i s)
      (mul_nonneg (indicator_nonneg _ _) (others_nonneg hy i s))
  have h1 : dev (fun _ _ => (1 : ℝ)) y i c = 1 := by
    rw [dev_eq_pay]; exact pay_one_dist (dist_update hy i (point_mem' c)) i
  have hf' : dev (fun _ _ => f) y i c = f * dev (fun _ _ => (1 : ℝ)) y i c := by
    unfold dev devPay
    rw [Finset.mul_sum]
    exact sum_congr rfl fun s _ => by ring
  rw [hf', h1, mul_one] at key
  exact key

/-! ## Successive sparsification -/

/-- Replacing the free marginals of the players in `S`, one at a time. -/
theorem successive {B : ι → Pure α → ℝ} (hB0 : ∀ i s, 0 ≤ B i s) (hB1 : ∀ i s, B i s ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) {b : Mixed α} (hb : Dist b) {p : Mixed α}
    (hp : Dist p) (W : ι → ℝ) (hWD : ∀ i c, D B t b p i c ≤ W i) {vs : ℝ} (hvs : 0 < vs)
    (hvs1 : vs ≤ 1) (hWv : ∀ i, vs ≤ W i) {tc : ℝ} (htc : 0 < tc) (htc1 : tc ≤ 1)
    (hktc : (Fintype.card ι : ℝ) * tc ≤ 1) {n K : ℕ} (hn : ∀ i, Fintype.card (α i) ≤ n)
    (hK : 0 < K) {u : ℝ} (hu : 0 < u) (huv : u ≤ 64 * tc ^ 2 * vs)
    (hlog : 2 ^ 34 * Real.log (1 + ((Fintype.card ι * n : ℕ) : ℝ) * u) ≤ (K : ℝ) * u) :
    ∀ S : Finset ι, ∃ q : Mixed α, Dist q ∧ (∀ j, j ∉ S → q j = p j) ∧
      (∀ j ∈ S, ∃ s : Finset (α j), s.card ≤ K ∧ ∀ d, 0 < q j d → d ∈ s ∧ 0 < p j d) ∧
      ∀ i c, |D B t b q i c - D B t b p i c| ≤ S.card * tc * W i := by
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨p, hp, fun _ _ => rfl, by simp, by simp⟩
  | insert j S hj ih =>
    obtain ⟨q, hq, hout, hin, herr⟩ := ih
    have hW0 : ∀ i, 0 ≤ W i := fun i => hvs.le.trans (hWv i)
    have hSk : (S.card : ℝ) * tc ≤ 1 := by
      have : (S.card : ℝ) ≤ Fintype.card ι := by exact_mod_cast card_le_univ S
      nlinarith
    let I' := Σ i : {i : ι // i ≠ j}, α i.1
    let F : I' → α j → ℝ := fun ic d =>
      D B t b (Function.update q j (fun e => if e = d then 1 else 0)) ic.1.1 ic.2
    let V : I' → ℝ := fun ic => min 1 (2 * W ic.1.1)
    have hdistd : ∀ d : α j, Dist (mixP t (Function.update q j
        (fun e => if e = d then 1 else 0)) b) := fun d =>
      dist_mixP ht ht1 (dist_update hq j (point_mem' d)) hb
    have hF : ∀ ic d, 0 ≤ F ic d ∧ F ic d ≤ 1 := fun ic d =>
      ⟨dev_nonneg hB0 (hdistd d) _ _, dev_le_one hB1 (hdistd d) _ _⟩
    have hV : ∀ ic, 0 < V ic := fun ic =>
      lt_min one_pos (by linarith [hWv ic.1.1])
    have hvals : ∀ ic, vals F (q j) ic = D B t b q ic.1.1 ic.2 := by
      intro ic
      have := D_update_avg B t b q (Ne.symm ic.1.2) (hq j).2 ic.2
      rw [Function.update_eq_self] at this
      exact this.symm
    have hqv : ∀ ic, vals F (q j) ic ≤ V ic := by
      intro ic
      rw [hvals]
      refine le_min (dev_le_one hB1 (dist_mixP ht ht1 hq hb) _ _) ?_
      have h1 := (abs_le.mp (herr ic.1.1 ic.2)).2
      have h2 := hWD ic.1.1 ic.2
      have h3 : (S.card : ℝ) * tc * W ic.1.1 ≤ W ic.1.1 := by
        nlinarith [hW0 ic.1.1]
      linarith
    have hI : Fintype.card I' ≤ Fintype.card ι * n := by
      simp only [I', Fintype.card_sigma]
      calc ∑ i : {i : ι // i ≠ j}, Fintype.card (α i.1) ≤ ∑ _i : {i : ι // i ≠ j}, n :=
            sum_le_sum fun i _ => hn i.1
        _ = Fintype.card {i : ι // i ≠ j} * n := by rw [sum_const, card_univ, smul_eq_mul]
        _ ≤ Fintype.card ι * n := Nat.mul_le_mul_right _ (Fintype.card_subtype_le _)
    have hJ : Fintype.card (α j) ≤ Fintype.card ι * n :=
      (hn j).trans (Nat.le_mul_of_pos_left _ (Fintype.card_pos_iff.mpr ⟨j⟩))
    obtain ⟨r, s, hr, hs, hsub, hclose⟩ := Compression.logarithmic_thin F hF V hV (hq j) hqv
      htc htc1 hu (huv.trans (by nlinarith [sq_nonneg tc])) (fun ic => by
        have : vs ≤ V ic := le_min hvs1 (by linarith [hWv ic.1.1])
        exact huv.trans (mul_le_mul_of_nonneg_left this (by positivity))) hI hJ hK hlog
    refine ⟨Function.update q j r, dist_update hq j hr, ?_, ?_, ?_⟩
    · intro l hl
      have hlj : l ≠ j := fun h => hl (h ▸ mem_insert_self j S)
      have hlS : l ∉ S := fun h => hl (mem_insert_of_mem h)
      rw [Function.update_of_ne hlj]
      exact hout l hlS
    · intro l hl
      rcases mem_insert.mp hl with rfl | hlS
      · refine ⟨s, hs, fun d hd => ?_⟩
        simp only [Function.update_self] at hd
        obtain ⟨h1, h2⟩ := hsub d hd
        exact ⟨h1, by rw [← hout l hj]; exact h2⟩
      · have hlj : l ≠ j := fun h => hj (h ▸ hlS)
        simp only [Function.update_of_ne hlj]
        exact hin l hlS
    · intro i c
      rw [card_insert_of_notMem hj]
      push_cast
      by_cases hij : i = j
      · subst hij
        rw [D_update_self]
        have := herr i c
        nlinarith [hW0 i]
      · have hnew : D B t b (Function.update q j r) i c = vals F r ⟨⟨i, hij⟩, c⟩ :=
          D_update_avg B t b q (Ne.symm hij) hr.2 c
        have hc := hclose ⟨⟨i, hij⟩, c⟩
        rw [hvals] at hc
        have hV2 : V ⟨⟨i, hij⟩, c⟩ ≤ 2 * W i := min_le_right _ _
        have hstep : |D B t b (Function.update q j r) i c - D B t b q i c| ≤ tc * W i := by
          rw [hnew]
          calc _ ≤ tc / 2 * V ⟨⟨i, hij⟩, c⟩ := hc
            _ ≤ tc / 2 * (2 * W i) := mul_le_mul_of_nonneg_left hV2 (by positivity)
            _ = tc * W i := by ring
        calc |D B t b (Function.update q j r) i c - D B t b p i c|
            ≤ |D B t b (Function.update q j r) i c - D B t b q i c| +
              |D B t b q i c - D B t b p i c| := abs_sub_le _ _ _
          _ ≤ tc * W i + S.card * tc * W i := add_le_add hstep (herr i c)
          _ = (S.card + 1) * tc * W i := by ring

/-! ## The support bound with a payoff floor -/

/-- The scale `u` of the support bound: `64 (t/(4k))² · max f (t/(k-1))^(k-1)`. -/
def floorScale (k : ℕ) (t f : ℝ) : ℝ :=
  64 * (t / (4 * k)) ^ 2 * max f ((t / ((k : ℝ) - 1)) ^ (k - 1))

lemma anchorRes_pos_mem (a : ι → Pure α) {j : ι} {c : α j} (h : 0 < anchorRes a j c) :
    c ∈ (univ.erase j).image (fun l => a l j) := by
  by_contra hc
  have : anchorRes a j c = 0 := by
    unfold anchorRes
    rw [Finset.sum_eq_zero, mul_zero]
    intro l hl
    have : a l j ≠ c := fun h => hc (mem_image.mpr ⟨l, hl, h⟩)
    simp [this]
  linarith

/-- **Support bound for normalized games with a floor.** Payoffs lie in `[f,1]`, each
player attains one at `a i`, and `0 < t ≤ 1/4`. If `2^34 ln(1 + k n u) ≤ K u` for the
scale `u ≤ floorScale k t f`, there is a relative `2t`-approximate equilibrium in which
every player uses at most `K + (k-1)` actions. -/
theorem multi_floor_support [∀ i, Nonempty (α i)] {B : ι → Pure α → ℝ}
    (hB1 : ∀ i s, B i s ≤ 1) {f : ℝ} (hf : 0 ≤ f) (hfB : ∀ i s, f ≤ B i s)
    (a : ι → Pure α) (hone : ∀ i, 1 ≤ B i (a i)) (hk : 2 ≤ Fintype.card ι)
    {t : ℝ} (ht : 0 < t) (ht4 : 4 * t ≤ 1) {n K : ℕ} (hn : ∀ i, Fintype.card (α i) ≤ n)
    (hK : 0 < K) {u : ℝ} (hu : 0 < u) (huf : u ≤ floorScale (Fintype.card ι) t f)
    (hlog : 2 ^ 34 * Real.log (1 + ((Fintype.card ι * n : ℕ) : ℝ) * u) ≤ (K : ℝ) * u) :
    ∃ x : Mixed α, RelANE (2 * t) B x ∧ ∀ i, Small (K + (Fintype.card ι - 1)) (x i) := by
  classical
  have hB0 : ∀ i s, 0 ≤ B i s := fun i s => hf.trans (hfB i s)
  set k := Fintype.card ι with hkdef
  have hk1 : (1 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have ht1 : t ≤ 1 := by linarith
  set b := anchorRes a
  have hb : Dist b := anchorRes_dist a hk
  obtain ⟨p, hp, hrep⟩ := fixed_replies B (fun p => mixP t p b) (continuous_mixP t b)
  let W : ι → ℝ := fun i => avg (p i) (D B t b p i)
  have hWD : ∀ i c, D B t b p i c ≤ W i := fun i c => (hrep i).2 c
  set vres := (t / ((k : ℝ) - 1)) ^ (k - 1) with hvres
  set vs := max f vres with hvsdef
  have hvres0 : 0 < vres := by positivity
  have hvs : 0 < vs := lt_of_lt_of_le hvres0 (le_max_right _ _)
  have hf1 : f ≤ 1 := by
    obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    exact (hfB i (a i)).trans (hB1 i (a i))
  have hvres1 : vres ≤ 1 := by
    apply pow_le_one₀ (by positivity)
    rw [div_le_one (by linarith)]; linarith
  have hvs1 : vs ≤ 1 := max_le hf1 hvres1
  have hxp : Dist (mixP t p b) := dist_mixP ht.le ht1 hp hb
  have hWv : ∀ i, vs ≤ W i := by
    intro i
    refine max_le ?_ ?_
    · obtain ⟨c⟩ := ‹∀ i, Nonempty (α i)› i
      exact (dev_ge_floor hfB hxp i c).trans (hWD i c)
    · have hres : ∀ j d, t * anchorRes a j d ≤ mixP t p b j d := fun j d =>
        mix_lower ht1 (hp j) (anchorRes a j) d
      have := floor_of_reserve hB0 a hk ht.le hxp hres i
      calc vres ≤ vres * B i (a i) := le_mul_of_one_le_right hvres0.le (hone i)
        _ ≤ dev B (mixP t p b) i (a i i) := this
        _ ≤ W i := hWD i _
  set tc := t / (4 * k) with htcdef
  have hkpos : (0 : ℝ) < k := by linarith
  have htc : 0 < tc := by positivity
  have hktc : (k : ℝ) * tc = t / 4 := by rw [htcdef]; field_simp
  have htc1 : tc ≤ 1 := by
    have : tc ≤ (k : ℝ) * tc := le_mul_of_one_le_left htc.le (by linarith)
    linarith
  have hscale : floorScale k t f = 64 * tc ^ 2 * vs := rfl
  rw [hscale] at huf
  obtain ⟨q, hq, -, hin, herr⟩ := successive hB0 hB1 ht.le ht1 hb hp W hWD hvs hvs1 hWv htc
    htc1 (by linarith) hn hK hu huf hlog univ
  have hxq : Dist (mixP t q b) := dist_mixP ht.le ht1 hq hb
  -- The relative guarantee.
  have herr' : ∀ i c, |D B t b q i c - D B t b p i c| ≤ t / 4 * W i := by
    intro i c
    have := herr i c
    rw [card_univ] at this
    calc _ ≤ (k : ℝ) * tc * W i := this
      _ = t / 4 * W i := by rw [hktc]
  refine ⟨mixP t q b, ⟨hxq, fun i c => ?_⟩, fun i => ?_⟩
  · have hW0 : 0 ≤ W i := hvs.le.trans (hWv i)
    have hlow : (1 - t / 4) * W i ≤ avg (q i) (D B t b q i) := by
      calc (1 - t / 4) * W i = ∑ d, q i d * ((1 - t / 4) * W i) := by
            rw [← Finset.sum_mul, (hq i).2, one_mul]
        _ ≤ ∑ d, q i d * D B t b q i d := by
            refine sum_le_sum fun d _ => ?_
            rcases (hq i).1 d |>.lt_or_eq with hd | hd
            · refine mul_le_mul_of_nonneg_left ?_ hd.le
              obtain ⟨s, -, hs⟩ := hin i (mem_univ i)
              have hpd := (hs d hd).2
              have hWeq : D B t b p i d = W i := reply_support (hrep i) hpd
              have := (abs_le.mp (herr' i d)).1
              linarith
            · rw [← hd]; simp
    have hup : D B t b q i c ≤ (1 + t / 4) * W i := by
      have := (abs_le.mp (herr' i c)).2
      have := hWD i c
      linarith
    have hpay : pay B (mixP t q b) i =
        (1 - t) * avg (q i) (D B t b q i) + t * avg (b i) (D B t b q i) := by
      rw [pay_eq_avg]
      change avg ((1 - t) • q i + t • b i) _ = _
      rw [avg_mix]; rfl
    have hb0 : 0 ≤ avg (b i) (D B t b q i) := avg_nonneg (hb i) (dev_nonneg hB0 hxq i)
    change (1 - 2 * t) * D B t b q i c ≤ _
    rw [hpay]
    have e1 : (1 - 2 * t) * D B t b q i c ≤ (1 - 2 * t) * ((1 + t / 4) * W i) :=
      mul_le_mul_of_nonneg_left hup (by linarith)
    have e2 : (1 - t) * ((1 - t / 4) * W i) ≤ (1 - t) * avg (q i) (D B t b q i) :=
      mul_le_mul_of_nonneg_left hlow (by linarith)
    nlinarith [mul_nonneg ht.le hb0, mul_nonneg (mul_nonneg ht.le ht.le) hW0]
  · obtain ⟨s, hs, hsub⟩ := hin i (mem_univ i)
    refine ⟨s ∪ (univ.erase i).image (fun l => a l i), ?_, fun c hc => ?_⟩
    · refine (card_union_le _ _).trans (Nat.add_le_add hs ?_)
      refine card_image_le.trans ?_
      rw [card_erase_of_mem (mem_univ i), card_univ]
    · have hpos : 0 < q i c ∨ 0 < b i c := by
        by_contra hneg
        push Not at hneg
        have : mixP t q b i c ≤ 0 := by
          simp only [mixP, mix, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          nlinarith [hneg.1, hneg.2, (hq i).1 c, (hb i).1 c]
        linarith
      rcases hpos with h | h
      · exact mem_union_left _ (hsub c h).1
      · exact mem_union_right _ (anchorRes_pos_mem a h)

/-! ## Hybrid error, normalization and the scale `u_k` -/

/-- The hybrid condition (4.1): `R_i ≤ ε V_i + δ`, as pure-deviation inequalities. -/
def HybANE (ε δ : ℝ) (A : ι → Pure α → ℝ) (x : Mixed α) : Prop :=
  Dist x ∧ ∀ i c, (1 - ε) * dev A x i c ≤ pay A x i + δ

lemma dev_lin (A : ι → Pure α → ℝ) {x : Mixed α} (hx : Dist x) (c0 c1 : ℝ) (i : ι) (c : α i) :
    dev (fun j s => c0 + c1 * A j s) x i c = c0 + c1 * dev A x i c := by
  have h1 : dev (fun _ _ => (1 : ℝ)) x i c = 1 := by
    rw [dev_eq_pay]; exact pay_one_dist (dist_update hx i (point_mem' c)) i
  have : dev (fun j s => c0 + c1 * A j s) x i c =
      c0 * dev (fun _ _ => (1 : ℝ)) x i c + c1 * dev A x i c := by
    unfold dev devPay
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact sum_congr rfl fun s _ => by ring
  rw [this, h1, mul_one]

lemma pay_lin (A : ι → Pure α → ℝ) {x : Mixed α} (hx : Dist x) (c0 c1 : ℝ) (i : ι) :
    pay (fun j s => c0 + c1 * A j s) x i = c0 + c1 * pay A x i := by
  rw [pay_eq_avg, pay_eq_avg]
  unfold avg
  simp only [dev_lin A hx]
  rw [show ∑ a, x i a * (c0 + c1 * dev A x i a) =
      c0 * ∑ a, x i a + c1 * ∑ a, x i a * dev A x i a by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact sum_congr rfl fun a _ => by ring]
  rw [(hx i).2, mul_one]

/-- The lift of Section 4: relative error `ρ/2` on payoffs `f' + (1-f') A`, with
`f' = δ/(ρ+δ)`, gives the hybrid guarantee for `A` with payoffs in `[0,1]`. -/
lemma hybrid_of_lift {A : ι → Pure α → ℝ} (hA0 : ∀ i s, 0 ≤ A i s) (hA1 : ∀ i s, A i s ≤ 1)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hρ : 0 < ε + δ) {x : Mixed α}
    (h : RelANE ((ε + δ) / 2)
      (fun j s => δ / (ε + δ + δ) + (1 - δ / (ε + δ + δ)) * A j s) x) :
    HybANE ε δ A x := by
  refine ⟨h.1, fun i c => ?_⟩
  have hc := h.2 i c
  rw [dev_lin A h.1, pay_lin A h.1] at hc
  have hd0 := dev_nonneg hA0 h.1 i c
  have hd1 := dev_le_one hA1 h.1 i c
  have hs : 0 < ε + δ + δ := by linarith
  have hf : 1 - δ / (ε + δ + δ) = (ε + δ) / (ε + δ + δ) := by field_simp; ring
  rw [hf] at hc
  have hmul := mul_le_mul_of_nonneg_left hc hs.le
  have e1 : (ε + δ + δ) * ((1 - (ε + δ) / 2) * (δ / (ε + δ + δ) +
      (ε + δ) / (ε + δ + δ) * dev A x i c)) =
      (1 - (ε + δ) / 2) * (δ + (ε + δ) * dev A x i c) := by field_simp
  have e2 : (ε + δ + δ) * (δ / (ε + δ + δ) + (ε + δ) / (ε + δ + δ) * pay A x i) =
      δ + (ε + δ) * pay A x i := by field_simp
  rw [e1, e2] at hmul
  -- Divide by ρ = ε + δ.
  have key : (ε + δ) * ((1 - ε) * dev A x i c) ≤ (ε + δ) * (pay A x i + δ) := by
    nlinarith [mul_nonneg hδ (sub_nonneg.mpr hd1), mul_nonneg hε hd0]
  exact le_of_mul_le_mul_left key hρ

/-- Normalization: scale each nonzero payoff function to maximum one, replace an
identically zero function by the constant one. -/
lemma normalize_game [∀ i, Nonempty (α i)] {A : ι → Pure α → ℝ} (hA : ∀ i s, 0 ≤ A i s)
    {f : ℝ} (hf : 0 ≤ f) (hf1 : f ≤ 1) (hfA : ∀ i s, f ≤ A i s)
    (hA1 : ∀ i s, A i s ≤ 1) :
    ∃ (B : ι → Pure α → ℝ) (a : ι → Pure α),
      (∀ i s, B i s ≤ 1) ∧ (∀ i s, f ≤ B i s) ∧ (∀ i, 1 ≤ B i (a i)) ∧
      ∀ ε x, RelANE ε B x → RelANE ε A x := by
  have hA0 := hA
  classical
  have hmax : ∀ i, ∃ s, ∀ r, A i r ≤ A i s := fun i => by
    obtain ⟨s, -, hs⟩ := Finset.exists_max_image univ (A i) univ_nonempty
    exact ⟨s, fun r => hs r (mem_univ r)⟩
  choose a ha using hmax
  let B : ι → Pure α → ℝ := fun j s => if A j (a j) = 0 then 1 else A j s / A j (a j)
  have hpos : ∀ i, A i (a i) ≠ 0 → 0 < A i (a i) := fun i h => lt_of_le_of_ne (hA i _) (Ne.symm h)
  refine ⟨B, a, fun i s => ?_, fun i s => ?_, fun i => ?_, fun ε x hx => ⟨hx.1, fun i c => ?_⟩⟩
  · by_cases h : A i (a i) = 0
    · simp [B, h]
    · simp only [B, h, ite_false]; exact (div_le_one (hpos i h)).mpr (ha i s)
  · by_cases h : A i (a i) = 0
    · simp [B, h, hf1]
    · simp only [B, h, ite_false]
      rw [le_div_iff₀ (hpos i h)]
      have := hfA i s
      have := hA1 i (a i)
      nlinarith [hA i s]
  · by_cases h : A i (a i) = 0
    · simp [B, h]
    · simp only [B, h, ite_false]; rw [div_self h]
  · by_cases h : A i (a i) = 0
    · have hz : ∀ s, A i s = 0 := fun s => le_antisymm (h ▸ ha i s) (hA i s)
      rw [dev_zero hz, mul_zero, pay_eq_avg]
      exact avg_nonneg (hx.1 i) fun d => le_of_eq (dev_zero hz x d).symm
    · have hc := hx.2 i c
      have hB : B i = fun s => A i s / A i (a i) := by funext s; simp [B, h]
      have hdev : dev B x i c = dev A x i c / A i (a i) := by
        unfold dev devPay; rw [hB, Finset.sum_div]; exact sum_congr rfl fun s _ => by ring
      have hpay : pay B x i = pay A x i / A i (a i) := by
        unfold pay; rw [hB, Finset.sum_div]; exact sum_congr rfl fun s _ => by ring
      rw [hdev, hpay, mul_div_assoc'] at hc
      exact (div_le_div_iff_of_pos_right (hpos i h)).mp hc

/-! ## Theorem 4.1 and the upper bound of Main Theorem 3 -/

/-- A constant multiple `c_k u_k` of the scale `u_k = max{ρ^(k+1), ρδ}` of Theorem 4.1. -/
def multiScale (k : ℕ) (ε δ : ℝ) : ℝ :=
  max ((ε + δ) ^ (k + 1)) ((ε + δ) * δ) / (8 * (k : ℝ) ^ 2 * (4 * ((k : ℝ) - 1)) ^ (k - 1))

lemma multiScale_le {k : ℕ} (hk : 2 ≤ k) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hρ : 0 < ε + δ) :
    0 < multiScale k ε δ ∧
      multiScale k ε δ ≤ floorScale k ((ε + δ) / 4) (δ / (ε + δ + δ)) := by
  set ρ := ε + δ with hρdef
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  set m : ℝ := (k : ℝ) - 1 with hm
  have hm1 : 1 ≤ m := by linarith
  have hC0 : 1 ≤ (4 * m) ^ (k - 1) := one_le_pow₀ (by linarith)
  set P := (ρ / 4 / m) ^ (k - 1) with hP
  have hCP : (4 * m) ^ (k - 1) * P = ρ ^ (k - 1) := by
    rw [hP, ← mul_pow]; congr 1; field_simp
  have hpow : ρ ^ (k + 1) = ρ ^ 2 * ρ ^ (k - 1) := by
    rw [← pow_add]; congr 1; omega
  have hs : 0 < ρ + δ := by linarith
  set f' := δ / (ρ + δ) with hf'
  have hf0 : 0 ≤ f' := by positivity
  have hff : δ ≤ 2 * ρ * f' := by
    rw [hf', mul_div_assoc']
    rw [le_div_iff₀ hs]; nlinarith
  have hkpos : (0 : ℝ) < k := by linarith
  have hden : 0 < 8 * (k : ℝ) ^ 2 * (4 * m) ^ (k - 1) := by positivity
  refine ⟨div_pos (lt_of_lt_of_le (pow_pos hρ _) (le_max_left _ _)) hden, ?_⟩
  unfold multiScale floorScale
  rw [← hm, div_le_iff₀ hden]
  have hfs : 64 * (ρ / 4 / (4 * k)) ^ 2 * max f' P * (8 * k ^ 2 * (4 * m) ^ (k - 1)) =
      2 * ρ ^ 2 * (4 * m) ^ (k - 1) * max f' P := by
    field_simp; ring
  rw [hfs]
  refine max_le ?_ ?_
  · rw [hpow, ← hCP]
    have := le_max_right f' P
    have hP0 : 0 ≤ P := by positivity
    nlinarith [mul_nonneg (sq_nonneg ρ) (le_trans (by positivity : (0:ℝ) ≤ 1) hC0)]
  · have h1 : ρ * δ ≤ 2 * ρ ^ 2 * f' := by nlinarith
    have h2 : f' ≤ (4 * m) ^ (k - 1) * max f' P :=
      (le_max_left f' P).trans (le_mul_of_one_le_left (hf0.trans (le_max_left _ _)) hC0)
    nlinarith [sq_nonneg ρ]

/-- **Theorem 4.1 (upper bound).** For `k ≥ 2` players with payoffs in `[0,1]` and
`0 < ρ = ε + δ ≤ 1`, a profile with `R_i ≤ ε V_i + δ` exists in which every player uses
at most `K + (k-1)` actions, whenever `2^34 ln(1 + k n u) ≤ K u` for
`u = c_k max{ρ^(k+1), ρδ}`. Hence support `O_k(K(n, u_k))` suffices. -/
theorem multi_hybrid_support [∀ i, Nonempty (α i)] {A : ι → Pure α → ℝ}
    (hA0 : ∀ i s, 0 ≤ A i s) (hA1 : ∀ i s, A i s ≤ 1) (hk : 2 ≤ Fintype.card ι)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hρ : 0 < ε + δ) (hρ1 : ε + δ ≤ 1)
    {n K : ℕ} (hn : ∀ i, Fintype.card (α i) ≤ n) (hK : 0 < K)
    (hlog : 2 ^ 34 * Real.log (1 + ((Fintype.card ι * n : ℕ) : ℝ) *
      multiScale (Fintype.card ι) ε δ) ≤ (K : ℝ) * multiScale (Fintype.card ι) ε δ) :
    ∃ x : Mixed α, HybANE ε δ A x ∧ ∀ i, Small (K + (Fintype.card ι - 1)) (x i) := by
  set f' := δ / (ε + δ + δ) with hf'
  have hs : 0 < ε + δ + δ := by linarith
  have hf0 : 0 ≤ f' := by positivity
  have hf1 : f' ≤ 1 := (div_le_one hs).mpr (by linarith)
  let A' : ι → Pure α → ℝ := fun j s => f' + (1 - f') * A j s
  have hA'0 : ∀ i s, 0 ≤ A' i s := fun i s => by
    have := mul_nonneg (sub_nonneg.mpr hf1) (hA0 i s); simp only [A']; linarith
  have hA'f : ∀ i s, f' ≤ A' i s := fun i s => by
    have := mul_nonneg (sub_nonneg.mpr hf1) (hA0 i s); simp only [A']; linarith
  have hA'1 : ∀ i s, A' i s ≤ 1 := fun i s => by
    have := mul_le_mul_of_nonneg_left (hA1 i s) (sub_nonneg.mpr hf1); simp only [A']; linarith
  obtain ⟨B, a, hB1, hBf, hone, hback⟩ := normalize_game hA'0 hf0 hf1 hA'f hA'1
  obtain ⟨hu, hu'⟩ := multiScale_le hk hε hδ hρ
  obtain ⟨x, hx, hsmall⟩ := multi_floor_support hB1 hf0 hBf a hone hk
    (t := (ε + δ) / 4) (by linarith) (by linarith) hn hK hu hu' hlog
  refine ⟨x, hybrid_of_lift hA0 hA1 hε hδ hρ ?_, hsmall⟩
  have := hback _ x hx
  rwa [show 2 * ((ε + δ) / 4) = (ε + δ) / 2 by ring] at this

/-- **Main Theorem 3 (upper bound).** For any nonnegative game with `k ≥ 2` players
and `0 < ε ≤ 1`, a relative `ε`-approximate equilibrium exists in which every player uses
at most `K + (k-1)` actions, whenever `2^34 ln(1 + k n u) ≤ K u` with
`u = c_k ε^(k+1)`. -/
theorem multi_relative_support [∀ i, Nonempty (α i)] {A : ι → Pure α → ℝ}
    (hA : ∀ i s, 0 ≤ A i s) (hk : 2 ≤ Fintype.card ι) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {n K : ℕ} (hn : ∀ i, Fintype.card (α i) ≤ n) (hK : 0 < K)
    (hlog : 2 ^ 34 * Real.log (1 + ((Fintype.card ι * n : ℕ) : ℝ) *
      multiScale (Fintype.card ι) ε 0) ≤ (K : ℝ) * multiScale (Fintype.card ι) ε 0) :
    ∃ x : Mixed α, RelANE ε A x ∧ ∀ i, Small (K + (Fintype.card ι - 1)) (x i) := by
  classical
  have hM : ∀ i, ∃ M, 0 < M ∧ ∀ s, A i s ≤ M := fun i =>
    ⟨1 + ∑ s, A i s, by linarith [Finset.sum_nonneg (fun r (_ : r ∈ univ) => hA i r)], fun s => by
      have := Finset.single_le_sum (fun r _ => hA i r) (mem_univ s); linarith⟩
  choose M hM0 hMA using hM
  let A1 : ι → Pure α → ℝ := fun j s => A j s / M j
  obtain ⟨x, hx, hsmall⟩ := multi_hybrid_support (A := A1)
    (fun i s => div_nonneg (hA i s) (hM0 i).le)
    (fun i s => (div_le_one (hM0 i)).mpr (hMA i s)) hk hε.le le_rfl (by linarith)
    (by linarith) hn hK hlog
  refine ⟨x, relANE_of_scale hM0 ⟨hx.1, fun i c => ?_⟩, hsmall⟩
  have := hx.2 i c
  linarith

end Lemmata.RelativeNash.Multi

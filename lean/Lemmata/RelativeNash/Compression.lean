module

public import Lemmata.RelativeNash.Coloring

@[expose] public section

/-!
Repeated partial coloring with a payoff-dependent bound on the drift.
The extra unit row for the mass is incorporated as one of the linear forms.
-/

noncomputable section

namespace Lemmata.RelativeNash.Compression
open Finset Real

variable {I J : Type} [Fintype I] [Fintype J]

/-- At least half the coordinates are light when the mass is at most two. -/
lemma many_light (s : Finset J) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (ht : ∑ j, w j ≤ 2) :
    s.card ≤ 2 * (s.filter fun j => s.card * w j ≤ 4).card := by
  let heavy := s.filter fun j => ¬s.card * w j ≤ 4
  have hh : (heavy.card : ℝ) * 4 ≤ (s.card : ℝ) * 2 := by
    calc
      _ = ∑ _j ∈ heavy, (4:ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ heavy, s.card * w j := by
        apply sum_le_sum
        exact fun j hj => le_of_not_ge (mem_filter.mp hj).2
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left ((sum_le_univ_sum_of_nonneg hw).trans ht)
          (by positivity)
  have hc : heavy.card * 2 ≤ s.card := by
    exact_mod_cast (show (heavy.card : ℝ)*2 ≤ s.card by linarith)
  have eq : (s.filter fun j => s.card * w j ≤ 4).card + heavy.card = s.card :=
    Finset.card_filter_add_card_filter_not _
  omega

omit [Fintype I] in
lemma light_norm {F : I → J → ℝ} (hF : ∀ i j, 0 ≤ F i j ∧ F i j ≤ 1)
    {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) {V : I → ℝ} (i : I)
    (hv : vals F w i ≤ 2 * V i)
    (d : Finset J) {m : ℝ} (hm : 0 < m) (hd : ∀ j ∈ d, m * w j ≤ 4) :
    ∑ j : d, (w j * F i j)^2 ≤ 8 * V i / m := by
  rw [le_div_iff₀ hm, Finset.sum_coe_sort d (fun j => (w j * F i j)^2), Finset.sum_mul]
  calc
    _ ≤ ∑ j ∈ d, 4 * (w j * F i j) := by
      apply sum_le_sum
      intro j hj
      have h := mul_le_of_le_one_right (hw j) (hF i j).2
      have h' := (mul_le_mul_of_nonneg_left h hm.le).trans (hd j hj)
      linarith only [mul_le_mul_of_nonneg_right h' (mul_nonneg (hw j) (hF i j).1)]
    _ ≤ 4 * vals F w i := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_le_univ_sum_of_nonneg fun j =>
        mul_nonneg (hw j) (hF i j).1) (by norm_num)
    _ ≤ _ := by linarith

def radius (a v m : ℝ) := √(a*v/m)

lemma step_constant {a v m : ℝ} (ha : 0 < a) (hv : 0 < v) (hm : 0 < m) :
    4 * √a * √(8*v/m) ≤ 16 * radius a v m := by
  have h : 0 ≤ a*v/m := by positivity
  have ht := Real.sq_sqrt (by positivity : 0 ≤ 8*v/m)
  have hs : (4 * √a * √(8*v/m)) ^ 2 ≤ (16 * radius a v m) ^ 2 := by
    unfold radius
    rw [mul_pow, mul_pow, ht, Real.sq_sqrt ha.le, mul_pow, Real.sq_sqrt h]
    simp only [div_eq_mul_inv] at h ⊢
    linarith only [h]
  exact le_of_sq_le_sq hs (by unfold radius; positivity)

/-- One simultaneous thinning, leaving the mass unnormalized. -/
theorem step (F : I → J → ℝ) (hF : ∀ i j, 0 ≤ F i j ∧ F i j ≤ 1)
    {a : ℝ} (ha : 1 ≤ a)
    (V : I → ℝ) (hV : ∀ i, 0 < V i)
    (s : Finset J) (hs : 192 * Fintype.card I * exp (-a) < s.card)
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hws : ∀ j, 0 < w j → j ∈ s)
    (ht : ∑ j, w j ≤ 2) (hv : ∀ i, vals F w i ≤ 2 * V i) :
    ∃ (s' : Finset J) (w' : J → ℝ), 16*s'.card ≤ 15*s.card ∧ s' ⊆ s ∧
      (∀ j, 0 ≤ w' j) ∧ (∀ j, 0 < w' j → j ∈ s') ∧
      ∀ i, |vals F w' i - vals F w i| ≤ 16 * radius a (V i) s.card := by
  classical
  have hs0 : 0 < (s.card : ℝ) := lt_of_le_of_lt (by positivity) hs
  let d := s.filter fun j => s.card * w j ≤ 4
  have hd : s.card ≤ 2*d.card := many_light s w hw ht
  have hsize : 96 * Fintype.card I * exp (-a) < Fintype.card d := by
    rw [Fintype.card_coe]
    have hc : (s.card : ℝ) ≤ 2 * d.card := by exact_mod_cast hd
    linarith only [hs, hc]
  let r := fun i => √(8 * V i / s.card)
  have hr (i) : 0 < r i := by
    have hi := hV i
    unfold r
    positivity
  let b := fun i (j : d) => w j * F i j
  have hb (i) : ∑ j, (b i j)^2 ≤ (r i)^2 := by
    have hi := hV i
    unfold r
    rw [Real.sq_sqrt (by positivity)]
    exact light_norm hF hw i (hv i) d hs0 (fun _ hj => (mem_filter.mp hj).2)
  obtain ⟨z, D, hD, hz, hz', hdiff⟩ :=
    Coloring.partial_coloring b r hr ha hsize hb
  let u := fun j => if hj : j ∈ d then z ⟨j,hj⟩ else 0
  let w' := fun j => w j * (1 + u j)
  let T := D.image Subtype.val
  have hTs : T ⊆ s := by
    intro j hj
    obtain ⟨l, _, rfl⟩ := mem_image.mp hj
    exact (mem_filter.mp l.property).1
  have hTc : T.card = D.card := card_image_of_injective _ Subtype.val_injective
  refine ⟨s \ T, w', ?_, sdiff_subset, ?_, ?_, ?_⟩
  · rw [card_sdiff_of_subset hTs, hTc]
    rw [Fintype.card_coe] at hD
    omega
  · intro j
    apply mul_nonneg (hw j)
    by_cases hj : j ∈ d
    · simp only [u, dite_eq_left hj]
      rcases hz' ⟨j,hj⟩ with h | h | h <;> linarith
    simp [u, hj]
  · intro j hj
    apply mem_sdiff.mpr
    constructor
    · apply hws
      by_contra! h
      rw [show w' j = 0 by simp [w', le_antisymm h (hw j)]] at hj
      exact lt_irrefl _ hj
    · intro hj'
      obtain ⟨l, hl, rfl⟩ := mem_image.mp hj'
      have hzero : w' l.val = 0 := by
        simp [w', u, l.property, hz l hl]
      exact (lt_irrefl _ (hzero ▸ hj : (0:ℝ) < 0))
  · intro i
    have he : vals F w' i - vals F w i = ∑ j, b i j * z j := by
      unfold vals avg
      rw [← Finset.sum_sub_distrib]
      have hsub : ∑ j, (w' j * F i j - w j * F i j) =
          ∑ j ∈ d, (w' j * F i j - w j * F i j) := by
        symm
        exact sum_subset (subset_univ _) fun j _ hj => by simp [w', u, hj]
      rw [hsub, ← Finset.sum_coe_sort d (fun j => w' j * F i j - w j * F i j)]
      apply sum_congr rfl
      intro j _
      simp only [w', u, j.property, dite_eq_left, b]
      ring
    rw [he]
    exact (hdiff i).trans (step_constant (by linarith) (hV i) hs0)


lemma budget {a v m k t : ℝ} (ha : 0 < a) (hv : 0 < v) (hk : 0 < k)
    (ht : 0 < t) (hkm : k ≤ m) (h : 2^23 * a ≤ k*t^2*v) :
    1040 * radius a v m ≤ t/2 * v := by
  have hm := hk.trans_le hkm
  have hsq : (1040 * radius a v m)^2 ≤ (t/2*v)^2 := by
    unfold radius
    rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc, div_le_iff₀ hm]
    have hb := mul_le_mul_of_nonneg_left hkm (show 0 ≤ t^2*v^2 by positivity)
    linarith only [mul_le_mul_of_nonneg_right h hv.le, hb, mul_pos ha hv]
  exact le_of_sq_le_sq hsq (by positivity)

lemma grow {a v m l : ℝ} (ha : 0 < a) (hv : 0 < v)
    (hm : 0 < m) (hl : 0 < l) (h : 16*l ≤ 15*m) :
    1040 * radius a v m ≤ 1024 * radius a v l := by
  apply le_of_sq_le_sq _ (by unfold radius; positivity)
  unfold radius
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    ← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ hm hl]
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ a*v by positivity),
    show 0 < a*v*m by positivity]

/-- Every intermediate support above the target size obeys the tighter
drift invariant, so the hypotheses of the one-step lemma persist. -/
theorem finish (F : I → J → ℝ) (hF : ∀ i j, 0 ≤ F i j ∧ F i j ≤ 1)
    (V : I → ℝ) (hV : ∀ i, 0 < V i)
    (one : I) (hone : ∀ j, F one j = 1) (hvone : V one = 1)
    (q : J → ℝ) (hq : ∀ i, vals F q i ≤ V i)
    {t a : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (ha : 1 ≤ a)
    {k : ℕ} (hk : 0 < k) (hsize : 192 * Fintype.card I * exp (-a) ≤ k)
    (hbudget : ∀ i, 2^23 * a ≤ (k:ℝ) * t^2 * V i)
    (s : Finset J) (hs : k < s.card)
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hws : ∀ j, 0 < w j → j ∈ s)
    (hdrift : ∀ i, |vals F w i - vals F q i| ≤ 1024 * radius a (V i) s.card) :
    ∃ (s' : Finset J) (w' : J → ℝ), s'.card ≤ k ∧ s' ⊆ s ∧
      (∀ j, 0 ≤ w' j) ∧ (∀ j, 0 < w' j → j ∈ s') ∧
      ∀ i, |vals F w' i - vals F q i| ≤ t/2 * V i := by
  have hpa : 0 < a := by linarith
  have hpk : 0 < (k : ℝ) := by positivity
  induction s using Finset.strongInductionOn generalizing w with
  | _ s ih =>
    have hks : (k : ℝ) < s.card := by exact_mod_cast hs
    have bd (i) := budget hpa (hV i) hpk ht hks.le (hbudget i)
    have hval (i) : vals F w i ≤ 2 * V i := by
      have hp := Real.sqrt_nonneg (a * V i / s.card)
      have hd := (le_abs_self _).trans (hdrift i)
      have hb := bd i
      unfold radius at hb hd
      linarith only [hp, hd, hb, hq i, mul_le_mul_of_nonneg_right ht1 (hV i).le, hV i]
    have hm : ∑ j, w j ≤ 2 := by
      simpa [vals, avg, hone, hvone] using hval one
    obtain ⟨l, u, hl, hsub, hu, hus, hmove⟩ :=
      step F hF ha V hV s (hsize.trans_lt hks) w hw hws hm hval
    have hs' (i) : |vals F u i - vals F q i| ≤ 1040 * radius a (V i) s.card := by
      refine (abs_sub_le _ (vals F w i) _).trans ?_
      linarith only [hmove i, hdrift i]
    rcases le_or_gt l.card k with h | h
    · exact ⟨l, u, h, hsub, hu, hus, fun i => (hs' i).trans (bd i)⟩
    have hls : l ⊂ s := Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, fun he => by have hc := congrArg Finset.card he; omega⟩
    have hl' : 16*(l.card : ℝ) ≤ 15*s.card := by exact_mod_cast hl
    have hpl : 0 < (l.card : ℝ) := by exact_mod_cast hk.trans h
    obtain ⟨l', u', hkl, hsub', hu', hus', hmove'⟩ := ih l hls h u hu hus
      (fun i => (hs' i).trans (grow hpa (hV i) (hpk.trans hks) hpl hl'))
    exact ⟨l', u', hkl, hsub'.trans hsub, hu', hus', hmove'⟩


lemma normalize_error {x y v m t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hv : 0 < v)
    (hy : 0 ≤ y) (hyv : y ≤ v) (hm : |m - 1| ≤ t/8) (hx : |x - y| ≤ t/8 * v) :
    |x/m - y| ≤ t/2 * v := by
  obtain ⟨hl, hh⟩ := abs_le.mp hm
  obtain ⟨hxl, hxh⟩ := abs_le.mp hx
  have hm' : 1/2 ≤ m := by linarith
  have hmp : 0 < m := by linarith
  have htv := mul_le_mul_of_nonneg_left hyv ht.le
  have hm2 := mul_le_mul_of_nonneg_left hm' (show 0 ≤ t*v by positivity)
  apply abs_le.mpr
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hmp]
    linarith only [mul_le_mul_of_nonneg_right hh hy, htv, hm2, hxl]
  · rw [sub_le_iff_le_add, div_le_iff₀ hmp]
    linarith only [mul_le_mul_of_nonneg_right hl hy, htv, hm2, hxh]

/-- Preserve all pure payoffs to absolute error t V_i / 2. A separate
value upper bound may be used for each row. -/
theorem thin (F : I → J → ℝ) (hF : ∀ i j, 0 ≤ F i j ∧ F i j ≤ 1)
    (V : I → ℝ) (hV : ∀ i, 0 < V i)
    {q : J → ℝ} (hq : q ∈ distSet J) (hqv : ∀ i, vals F q i ≤ V i)
    {t a : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (ha : 1 ≤ a)
    {k : ℕ} (hk : 0 < k) (hsize : 192 * (Fintype.card I + 1) * exp (-a) ≤ k)
    (hmass : 2^27 * a ≤ (k:ℝ) * t^2)
    (hbudget : ∀ i, 2^27 * a ≤ (k:ℝ)*t^2*V i) :
    ∃ (p : J → ℝ) (s : Finset J), p ∈ distSet J ∧ s.card ≤ k ∧
       (∀ j, 0 < p j → j ∈ s ∧ 0 < q j) ∧
       ∀ i, |vals F p i - vals F q i| ≤ t/2 * V i := by
  classical
  let S := univ.filter (fun j => 0 < q j)
  rcases le_or_gt S.card k with h | h
  · exact ⟨q, S, hq, h, fun j hj => ⟨mem_filter.mpr ⟨mem_univ _, hj⟩, hj⟩,
      fun i => by have hi := hV i; rw [sub_self, abs_zero]; positivity⟩
  let G : Option I → J → ℝ := fun i => Option.elim i (fun _ => 1) F
  let W : Option I → ℝ := fun i => Option.elim i 1 V
  have hG (i j) : 0 ≤ G i j ∧ G i j ≤ 1 := by
    cases i with
    | none => simp [G]
    | some i => exact hF i j
  have hW (i) : 0 < W i := by
    cases i with
    | none => exact zero_lt_one
    | some i => exact hV i
  have hq' (i) : vals G q i ≤ W i := by
    cases i with
    | none => exact (avg_const hq 1).le
    | some i => exact hqv i
  have hs' : 192 * Fintype.card (Option I) * exp (-a) ≤ k := by simpa using hsize
  have hb' (i) : 2^23 * a ≤ (k:ℝ) * (t/4)^2 * W i := by
    cases i with
    | none =>
      change _ ≤ (k:ℝ) * (t/4)^2 * 1
      linarith only [hmass]
    | some i =>
      change _ ≤ (k:ℝ) * (t/4)^2 * V i
      linarith only [hbudget i]
  obtain ⟨s,w,hs,hsub,hw,hws,hd⟩ :=
    finish G hG W hW none (fun _ => rfl) rfl q hq'
      (show 0 < t/4 by positivity) (by linarith) ha hk hs' hb' S h q hq.1
      (fun j hj => mem_filter.mpr ⟨mem_univ _, hj⟩)
      (fun _ => by rw [sub_self, abs_zero]; unfold radius; positivity)
  let m := ∑ j, w j
  have hm : |m - 1| ≤ t/8 := by
    have hh := hd none
    simp [G, W, vals, avg, hq.2] at hh
    unfold m
    linarith only [hh]
  have hmp : 0 < m := by linarith [(abs_le.mp hm).1]
  let p := fun j => w j / m
  have hp : p ∈ distSet J := by
    refine ⟨fun j => div_nonneg (hw j) hmp.le, ?_⟩
    simp only [p, ← Finset.sum_div]
    exact div_self hmp.ne'
  refine ⟨p, s, hp, hs, ?_, ?_⟩
  · intro j hj
    have hwj := hws j (by simpa using (lt_div_iff₀ hmp).mp hj)
    exact ⟨hwj, (mem_filter.mp (hsub hwj)).2⟩
  · intro i
    have he : vals F p i = vals F w i / m := by
      simp only [p, vals, avg, div_mul_eq_mul_div, Finset.sum_div]
    have hd' : |vals F w i - vals F q i| ≤ t/4/2 * V i := hd (some i)
    rw [he]
    exact normalize_error ht ht1 (hV i) (le_avg_of_le hq fun j _ => (hF i j).1)
      (hqv i) hm (by linarith only [hd'])


lemma log_lower {x : ℝ} (hx : 0 ≤ x) : x ≤ (1+x) * Real.log (1+x) := by
  have h : 0 < 1+x := by positivity
  have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at hh
  have hh' := mul_le_mul_of_nonneg_left hh h.le
  rw [mul_sub, mul_inv_cancel₀ h.ne'] at hh'
  linarith

/-- The nontrivial range k < n forces n u > 1, which makes the
logarithm large enough to pay for all forms and the mass. -/
lemma log_budget {k n u : ℝ} (hu : 0 < u) (hn : 1 ≤ n) (hkn : k < n)
    (hk : 2^34 * Real.log (1+n*u) ≤ k*u) :
    1 ≤ 2*Real.log (1+n*u) ∧
    192*(n+1)*exp (-(2*Real.log (1+n*u))) ≤ k := by
  have hn' : 0 < n := by linarith
  have hx : 0 < n*u := by positivity
  have hb := log_lower hx.le
  have hl : 0 < Real.log (1+n*u) := Real.log_pos (by linarith)
  have hlo : 1 ≤ n*u := by
    by_contra! h
    linarith only [mul_le_mul_of_nonneg_right h.le hl.le, hb, hk, hl,
      mul_lt_mul_of_pos_right hkn hu]
  have h1 : 1 ≤ 2*Real.log (1+n*u) := by
    apply le_of_mul_le_mul_left _ (show 0 < 1+n*u by positivity)
    linarith only [hb, hlo]
  have hc : 384 ≤ k*u := by linarith only [h1,hk]
  have hkp : 0 < k := pos_of_mul_pos_left (by linarith only [hc] : 0 < k*u) hu.le
  refine ⟨h1, ?_⟩
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  have he : 1+n*u ≤ exp (2*Real.log (1+n*u)) := by
    exact (Real.log_le_iff_le_exp (by positivity)).mp (by linarith only [hl])
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he hkp.le)
  linarith only [mul_le_mul_of_nonneg_left hc hn'.le, hn, hkp]

/-- Sharp compression, including the near-linear range where an extra
logarithm in n would lose the transition. The parameter u may be any
common lower bound, up to 64, for the squared relative accuracy times
the payoff scale. -/
theorem logarithmic_thin (F : I → J → ℝ) (hF : ∀ i j, 0 ≤ F i j ∧ F i j ≤ 1)
    (V : I → ℝ) (hV : ∀ i, 0 < V i)
    {q : J → ℝ} (hq : q ∈ distSet J) (hqv : ∀ i, vals F q i ≤ V i)
    {t u : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hu : 0 < u)
    (hu1 : u ≤ 64*t^2) (huv : ∀ i, u ≤ 64*t^2*V i)
    {n k : ℕ} (hI : Fintype.card I ≤ n) (hJ : Fintype.card J ≤ n)
    (hk : 0 < k) (hlog : 2^34 * Real.log (1+n*u) ≤ (k:ℝ)*u) :
    ∃ (p : J → ℝ) (s : Finset J), p ∈ distSet J ∧ s.card ≤ k ∧
       (∀ j, 0 < p j → j ∈ s ∧ 0 < q j) ∧
       ∀ i, |vals F p i - vals F q i| ≤ t/2 * V i := by
  classical
  rcases le_or_gt n k with h | h
  · exact ⟨q, univ, hq, by simpa using hJ.trans h, fun j hj => ⟨mem_univ _, hj⟩,
      fun i => by have hi := hV i; rw [sub_self, abs_zero]; positivity⟩
  have hkn : (k : ℝ) < n := by exact_mod_cast h
  have hn : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_of_lt h
  obtain ⟨ha, hs⟩ := log_budget hu hn hkn hlog
  refine thin F hF V hV hq hqv ht ht1 ha hk ?_ ?_ ?_
  · exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add_left (Nat.cast_le.mpr hI) 1) (by norm_num)) (exp_pos _).le) hs
  · linarith only [hlog, mul_le_mul_of_nonneg_left hu1 (Nat.cast_nonneg k)]
  · intro i
    linarith only [hlog, mul_le_mul_of_nonneg_left (huv i) (Nat.cast_nonneg k)]

end Lemmata.RelativeNash.Compression

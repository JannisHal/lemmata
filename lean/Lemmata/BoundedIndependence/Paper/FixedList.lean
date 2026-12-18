module

public import Lemmata.BoundedIndependence.Paper.Hoeffding
public import Lemmata.BoundedIndependence.Paper.Profile
public import Mathlib

/-!
# Fixed lists of tests (Proposition 7.2 of the companion paper)

For an equally weighted fixed list of `m` tests whose requested bits vary, draw `L` uniform
`k`-tuples of positions and use all `m` cyclic translates of each. On every translated orbit the
mean of the observed failure fraction is exactly the failure density; Hoeffding's inequality and
a union bound over all `2^m` failure vectors give one sample whose excess is small for all of them.
Grouping the columns by the `k` answers of a tuple gives at most `2^k` terms per part.
-/

@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence
open Finset Real

namespace Paper.FixedList
open LPPCP

variable {m k : ℕ}

/-- The density of a failure vector. -/
def dens (φ : Fin m → Bool) : ℝ := (∑ i, val (φ i)) / m

/-- The observed failure fraction of a translated tuple. -/
def obs [NeZero m] (φ : Fin m → Bool) (τ : Fin k → Fin m) (s : Fin m) : ℝ :=
  (∑ r, val (φ (τ r + s))) / k

/-- The orbit average of the clipped deficit. -/
def deficit [NeZero m] (g : ℝ) (φ : Fin m → Bool) (τ : Fin k → Fin m) : ℝ :=
  (∑ s, max (dens φ - g - obs φ τ s) 0) / m

lemma dens_le (φ : Fin m → Bool) (hm : 0 < m) : 0 ≤ dens φ ∧ dens φ ≤ 1 := by
  unfold dens
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  constructor
  · exact div_nonneg (sum_nonneg fun i _ => val_nn _) hmR.le
  · rw [div_le_one hmR]
    calc ∑ i, val (φ i) ≤ ∑ _i : Fin m, (1:ℝ) := sum_le_sum fun i _ => val_le _
      _ = m := by simp

lemma obs_nn [NeZero m] (φ : Fin m → Bool) (τ : Fin k → Fin m) (s : Fin m) : 0 ≤ obs φ τ s :=
  div_nonneg (sum_nonneg fun r _ => val_nn _) (Nat.cast_nonneg k)

/-- Each translate of a position is uniform. -/
lemma sum_shift [NeZero m] (f : Fin m → ℝ) (u : Fin m) : ∑ s, f (u + s) = ∑ s, f s :=
  Equiv.sum_comp (Equiv.addLeft u) f

lemma sum_shift_right [NeZero m] (f : Fin m → ℝ) (s : Fin m) : ∑ u, f (u + s) = ∑ u, f u :=
  Equiv.sum_comp (Equiv.addRight s) f

/-- **The orbit identity**: the mean of the observed fractions over all translates is the
density. -/
lemma orbit_mean [NeZero m] (hk : 0 < k) (φ : Fin m → Bool) (τ : Fin k → Fin m) :
    (∑ s, obs φ τ s) / m = dens φ := by
  unfold obs dens
  rw [← sum_div, sum_comm]
  simp only [sum_shift (fun s => val (φ s))]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp

lemma deficit_mem [NeZero m] (hm : 0 < m) {g : ℝ} (hg : 0 < g) (φ : Fin m → Bool)
    (τ : Fin k → Fin m) : 0 ≤ deficit g φ τ ∧ deficit g φ τ ≤ 1 := by
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  unfold deficit
  constructor
  · exact div_nonneg (sum_nonneg fun s _ => le_max_right _ _) hmR.le
  · rw [div_le_one hmR]
    calc ∑ s, max (dens φ - g - obs φ τ s) 0 ≤ ∑ _s : Fin m, (1:ℝ) := by
          refine sum_le_sum fun s _ => max_le ?_ zero_le_one
          linarith [(dens_le φ hm).2, obs_nn φ τ s]
      _ = m := by simp

/-- **The expected deficit is exponentially small.** -/
lemma deficit_mean [NeZero m] (hm : 0 < m) (hk : 0 < k) {g : ℝ} (hg : 0 < g)
    (φ : Fin m → Bool) :
    ((Law.uniform (Fin m)).iid k).avg (deficit g φ) ≤ exp (-(2 * k * g^2)) := by
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  set q := dens φ
  obtain ⟨hq0, hq1⟩ := dens_le φ hm
  set μ := Law.uniform (Fin m)
  -- one translate
  have hone (s : Fin m) : (μ.iid k).avg (fun τ => max (q - g - obs φ τ s) 0) ≤
      exp (-(2 * k * g^2)) := by
    set lam := 4 * g
    have hlam : 0 ≤ lam := by positivity
    have hpt (τ : Fin k → Fin m) : max (q - g - obs φ τ s) 0 ≤
        exp (lam * (k * (q - g)) - lam * ∑ r, val (φ (τ r + s))) := by
      apply max_le
      · by_cases h : q - g - obs φ τ s ≤ 0
        · exact h.trans (exp_pos _).le
        · push_neg at h
          have hk' : (0:ℝ) < k := by exact_mod_cast hk
          have hobs : ∑ r, val (φ (τ r + s)) ≤ k * (q - g) := by
            have : obs φ τ s ≤ q - g := by linarith
            unfold obs at this; rwa [div_le_iff₀ hk', mul_comm] at this
          have h1 : 1 ≤ exp (lam * (k * (q - g)) - lam * ∑ r, val (φ (τ r + s))) :=
            one_le_exp (by nlinarith)
          linarith [obs_nn φ τ s, (dens_le φ hm).2]
      · exact (exp_pos _).le
    have hprod (τ : Fin k → Fin m) : exp (lam * (k * (q - g)) - lam * ∑ r, val (φ (τ r + s))) =
        exp (lam * (k * (q - g))) * ∏ r, exp (-(lam * val (φ (τ r + s)))) := by
      rw [← exp_sum, ← exp_add]; congr 1; rw [sum_neg_distrib, ← mul_sum]; ring
    have hmean : μ.avg (fun u => exp (-(lam * val (φ (u + s))))) = 1 - q + q * exp (-lam) := by
      simp only [μ, Law.avg, Law.uniform]
      rw [← mul_sum, sum_shift_right (fun u => exp (-(lam * val (φ u)))) s]
      have hsplit (u : Fin m) : exp (-(lam * val (φ u))) = 1 + val (φ u) * (exp (-lam) - 1) := by
        cases φ u <;> simp [LPPCP.val]
      simp only [hsplit, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, ← sum_mul,
        nsmul_eq_mul, mul_one]
      simp only [q, dens]
      field_simp
      ring
    calc (μ.iid k).avg (fun τ => max (q - g - obs φ τ s) 0)
        ≤ (μ.iid k).avg (fun τ => exp (lam * (k * (q - g))) *
            ∏ r, exp (-(lam * val (φ (τ r + s))))) :=
          Law.mono _ fun τ => (hpt τ).trans_eq (hprod τ)
      _ = exp (lam * (k * (q - g))) * (1 - q + q * exp (-lam))^k := by
          rw [Law.smul, Law.iid_product μ k (fun u => exp (-(lam * val (φ (u + s))))), hmean]
      _ ≤ exp (lam * (k * (q - g))) * (exp (-(lam * q) + lam^2 / 8))^k := by
          have hbase : 0 ≤ 1 - q + q * exp (-lam) := by
            have : 0 ≤ 1 - q := by linarith
            positivity
          apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
          apply pow_le_pow_left₀ hbase
          · have h := Profile.hoeffding_bernoulli hq0 hq1 (-lam)
            have e1 : exp (-(lam * q)) * ((1 - q) * exp (-(-lam * q))) = 1 - q := by
              rw [mul_left_comm, ← exp_add]; simp
            have e2 : exp (-(lam * q)) * (q * exp (-lam * (1 - q))) = q * exp (-lam) := by
              rw [mul_left_comm, ← exp_add]; congr 2; ring
            have he : 1 - q + q * exp (-lam) =
                exp (-(lam * q)) * ((1 - q) * exp (-(-lam * q)) + q * exp (-lam * (1 - q))) := by
              rw [mul_add, e1, e2]
            rw [he, exp_add]; rw [neg_sq] at h
            exact mul_le_mul_of_nonneg_left h (exp_pos _).le
      _ = exp (-(2 * k * g^2)) := by
          rw [← exp_nat_mul, ← exp_add]; congr 1; simp only [lam]; ring
  -- average over the translates
  have hd : (μ.iid k).avg (deficit g φ) =
      (∑ s, (μ.iid k).avg (fun τ => max (q - g - obs φ τ s) 0)) / m := by
    calc (μ.iid k).avg (deficit g φ)
        = ∑ τ, ∑ s, (μ.iid k).w τ * max (q - g - obs φ τ s) 0 / m := by
          simp only [Law.avg, deficit, mul_div_assoc', mul_sum, sum_div]; rfl
      _ = ∑ s, ∑ τ, (μ.iid k).w τ * max (q - g - obs φ τ s) 0 / m := sum_comm
      _ = _ := by simp only [Law.avg, sum_div]
  rw [hd, div_le_iff₀ hmR]
  calc ∑ s, (μ.iid k).avg (fun τ => max (q - g - obs φ τ s) 0)
      ≤ ∑ _s : Fin m, exp (-(2 * k * g^2)) := sum_le_sum fun s _ => hone s
    _ = exp (-(2 * k * g^2)) * m := by simp [mul_comm]

/-- **A good sample**: one choice of `L` tuples whose orbit deficits average at most `g ε` for
every failure vector at once. -/
lemma good_sample [NeZero m] (hm : 0 < m) (hk : 0 < k) {g ε : ℝ} (hg : 0 < g) (hε : 0 < ε)
    (hkexp : exp (-(2 * k * g^2)) ≤ g * ε / 2) {L : ℕ} (hL : 4 * (m+1) / (g^2 * ε^2) ≤ L) :
    ∃ τs : Fin L → (Fin k → Fin m), ∀ φ : Fin m → Bool, ∑ l, deficit g φ (τs l) < L * (g * ε) := by
  set μ := (Law.uniform (Fin m)).iid k
  set ν := μ.iid L
  set t := g * ε / 2
  let bad : (Fin m → Bool) → (Fin L → (Fin k → Fin m)) → ℝ := fun φ ω =>
    exp (4 * t * ((∑ l, deficit g φ (ω l)) - L * (μ.avg (deficit g φ) + t)))
  have hbad (φ : Fin m → Bool) : ν.avg (bad φ) ≤ exp (-(2 * L * t^2)) :=
    Hoeffding.iid_tail μ (deficit g φ) (fun τ => deficit_mem hm hg φ τ) L t
  have htot : ν.avg (fun ω => ∑ φ, bad φ ω) < 1 := by
    rw [Law.sum]
    calc ∑ φ, ν.avg (bad φ) ≤ ∑ _φ : Fin m → Bool, exp (-(2 * L * t^2)) := sum_le_sum fun φ _ => hbad φ
      _ = 2^m * exp (-(2 * L * t^2)) := by simp
      _ ≤ exp m * exp (-(2 * (m+1))) := by
          have h2m : (2:ℝ)^m ≤ exp m := by
            have h2 : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
            calc (2:ℝ)^m ≤ (exp 1)^m := pow_le_pow_left₀ (by norm_num) h2 m
              _ = exp m := by rw [← exp_nat_mul, mul_one]
          have hge : 2 * (m+1) ≤ 2 * L * t^2 := by
            have hgε : 0 < g^2 * ε^2 := by positivity
            have h4 : 4 * ((m:ℝ)+1) ≤ L * (g^2 * ε^2) := by rw [div_le_iff₀ hgε] at hL; linarith
            have : 2 * L * t^2 = L * (g^2 * ε^2) / 2 := by simp only [t]; ring
            rw [this]; linarith
          exact mul_le_mul h2m (exp_le_exp.mpr (by linarith)) (exp_pos _).le (exp_pos _).le
      _ < 1 := by
          rw [← exp_add, exp_lt_one_iff]; push_cast; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  obtain ⟨ω, hω⟩ := ν.exists_lt htot
  refine ⟨ω, fun φ => ?_⟩
  have hnn (ψ : Fin m → Bool) : 0 ≤ bad ψ ω := (exp_pos _).le
  have h1 : bad φ ω < 1 :=
    (single_le_sum (f := fun ψ => bad ψ ω) (fun ψ _ => hnn ψ) (mem_univ φ)).trans_lt hω
  simp only [bad] at h1
  rw [exp_lt_one_iff] at h1
  have ht : 0 < t := by positivity
  have hneg : (∑ l, deficit g φ (ω l)) - L * (μ.avg (deficit g φ) + t) < 0 :=
    neg_of_mul_neg_right h1 (by positivity)
  have hmean : μ.avg (deficit g φ) ≤ exp (-(2 * k * g^2)) := deficit_mean hm hk hg φ
  have hLR : (0:ℝ) ≤ L := Nat.cast_nonneg L
  calc ∑ l, deficit g φ (ω l) < L * (μ.avg (deficit g φ) + t) := by linarith
    _ ≤ L * (g * ε / 2 + t) := by gcongr; linarith [hmean, hkexp, show t = g * ε / 2 from rfl]
    _ = L * (g * ε) := by simp only [t]; ring

/-- **Proposition 7.2 of the companion paper (fixed lists).** Let the cost of every row be the
failure fraction of an equally weighted fixed list of `m` tests whose requested bits vary: test `i`
has the common answer `o i y` on column `y` and row `x` requests `d x i`. If
`S = P ∘ (F - c) + R` with `F - c ≥ g`, then for `0 < ε ≤ 1`, with
`k = ⌈log(2/(gε))/(2g²)⌉` and `L = ⌈4(m+1)/(g²ε²)⌉`, there is `0 ≤ D ≤ ε S` with
`rank₊(S + D), rank₊ D ≤ rank₊ R + rank₊ P · m L 2^k`. -/
theorem fixed_list {X Y : Type} [NeZero m] (hm : 0 < m) {S P R : X → Y → ℝ} {c : X → ℝ}
    {g ε : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (o : Fin m → Y → Bool) (d : X → Fin m → Bool)
    (hgap : ∀ x y, g ≤ dens (fun i => o i y != d x i) - c x)
    (hid : ∀ x y, S x y = P x y * (dens (fun i => o i y != d x i) - c x) + R x y)
    {a b : ℕ} (hP : RankLE P a) (hR : RankLE R b) :
    ∃ D : X → Y → ℝ, (∀ x y, 0 ≤ D x y ∧ D x y ≤ ε * S x y) ∧
      RankLE (fun x y => S x y + D x y)
        (b + a * (m * ⌈4 * (m+1) / (g^2 * ε^2)⌉₊ * 2^⌈log (2/(g*ε)) / (2 * g^2)⌉₊)) ∧
      RankLE D (b + a * (m * ⌈4 * (m+1) / (g^2 * ε^2)⌉₊ * 2^⌈log (2/(g*ε)) / (2 * g^2)⌉₊)) := by
  set k := ⌈log (2/(g*ε)) / (2 * g^2)⌉₊ with hkdef
  set L := ⌈4 * (m+1) / (g^2 * ε^2)⌉₊ with hLdef
  have hgε : g * ε ≤ 1 := by nlinarith
  have hlog : 0 < log (2/(g*ε)) := log_pos (by rw [lt_div_iff₀ (by positivity)]; linarith)
  have hk : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hkexp : exp (-(2 * k * g^2)) ≤ g * ε / 2 := by
    have h1 : log (2/(g*ε)) ≤ 2 * k * g^2 := by
      have := Nat.le_ceil (log (2/(g*ε)) / (2 * g^2))
      rw [div_le_iff₀ (by positivity)] at this; linarith
    calc exp (-(2 * k * g^2)) ≤ exp (-log (2/(g*ε))) := exp_le_exp.mpr (by linarith)
      _ = g * ε / 2 := by rw [exp_neg, exp_log (by positivity)]; field_simp
  have hL : 4 * (m+1) / (g^2 * ε^2) ≤ L := Nat.le_ceil _
  have hL0 : 0 < L := by
    have : (0:ℝ) < L := lt_of_lt_of_le (by positivity) hL
    exact_mod_cast this
  have hLR : (0:ℝ) < L := by exact_mod_cast hL0
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  obtain ⟨τs, hτs⟩ := good_sample (k := k) hm hk hg hε hkexp hL
  have nn {T : X → Y → ℝ} {r : ℕ} (ht : RankLE T r) (x y) : 0 ≤ T x y := by
    obtain ⟨I, _, _, ⟨F⟩⟩ := ht; rw [F.expand]
    exact sum_nonneg fun i _ => mul_nonneg (F.left_nn i x) (F.right_nn i y)
  -- the failure vector and the observed fractions
  let φ : X → Y → Fin m → Bool := fun x y i => o i y != d x i
  let H : X → Y → Fin L → Fin m → ℝ := fun x y l s => obs (φ x y) (τs l) s
  let Z : X → Y → ℝ := fun x y => (∑ l, ∑ s, max (H x y l s - c x) 0) / (L * m)
  let D₀ : X → Y → ℝ := fun x y => (∑ l, ∑ s, max (c x - H x y l s) 0) / (L * m)
  -- `Z - D₀ = F - c`
  have hdiff (x : X) (y : Y) : Z x y - D₀ x y = dens (φ x y) - c x := by
    simp only [Z, D₀, ← sub_div, ← sum_sub_distrib]
    have h1 (l : Fin L) (s : Fin m) :
        max (H x y l s - c x) 0 - max (c x - H x y l s) 0 = H x y l s - c x := by
      rcases le_total (H x y l s) (c x) with h | h
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    simp only [h1, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2 (l : Fin L) : ∑ s, H x y l s = m * dens (φ x y) := by
      have := orbit_mean (k := k) hk (φ x y) (τs l)
      simp only [H]; rw [div_eq_iff hmR.ne'] at this; linarith
    simp only [h2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  -- the excess is small
  have hD₀ (x : X) (y : Y) : D₀ x y ≤ g * ε := by
    have h1 : ∀ l s, max (c x - H x y l s) 0 ≤ max (dens (φ x y) - g - H x y l s) 0 := by
      intro l s; apply max_le_max _ le_rfl; linarith [hgap x y]
    have h2 : (∑ l, ∑ s, max (c x - H x y l s) 0) / (L * m) ≤
        (∑ l, deficit g (φ x y) (τs l)) / L := by
      rw [div_le_div_iff₀ (by positivity) hLR]
      have : ∑ l, ∑ s, max (c x - H x y l s) 0 ≤ ∑ l, m * deficit g (φ x y) (τs l) := by
        refine sum_le_sum fun l _ => ?_
        simp only [deficit, mul_div_assoc', mul_div_cancel_left₀ _ hmR.ne']
        exact sum_le_sum fun s _ => h1 l s
      rw [← mul_sum] at this; nlinarith
    calc D₀ x y ≤ (∑ l, deficit g (φ x y) (τs l)) / L := h2
      _ ≤ g * ε := by rw [div_le_iff₀ hLR]; linarith [hτs (φ x y)]
  -- the ranks, grouping the columns by the answers of each translated tuple
  have hgroup (sel : ℝ → ℝ) (hsel : ∀ v, 0 ≤ sel v) (l : Fin L) (s : Fin m) :
      RankLE (fun x y => sel (H x y l s - c x)) (2^k) := by
    classical
    let ans : Y → Fin k → Bool := fun y r => o (τs l r + s) y
    let h : X → (Fin k → Bool) → ℝ := fun x a =>
      (∑ r, val (a r != d x (τs l r + s))) / k
    have he (x : X) (y : Y) : sel (H x y l s - c x) =
        ∑ a : Fin k → Bool, sel (h x a - c x) * (if ans y = a then 1 else 0) := by
      rw [Finset.sum_eq_single (ans y)]
      · simp only [ite_true, mul_one]; rfl
      · intro a _ ha; simp [Ne.symm ha]
      · intro hn; exact absurd (mem_univ _) hn
    have hsum := RankLE.sum univ (fun a x y => sel (h x a - c x) * (if ans y = a then 1 else 0))
      (fun _ => 1) (fun a _ => RankLE.one _ _ (fun x => hsel _) (fun y => by split_ifs <;> norm_num))
    simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      smul_eq_mul, mul_one] at hsum
    refine (show (fun x y => sel (H x y l s - c x)) =
      (fun x y => ∑ a : Fin k → Bool, sel (h x a - c x) * (if ans y = a then 1 else 0)) from
        funext fun x => funext fun y => he x y) ▸ hsum
  have havg (sel : ℝ → ℝ) (hsel : ∀ v, 0 ≤ sel v) :
      RankLE (fun x y => (∑ l, ∑ s, sel (H x y l s - c x)) / (L * m)) (m * L * 2^k) := by
    have h1 := RankLE.sum univ (fun l x y => ∑ s, sel (H x y l s - c x)) (fun _ => m * 2^k)
      (fun l _ => by
        have := RankLE.sum univ (fun s x y => sel (H x y l s - c x)) (fun _ => 2^k)
          (fun s _ => hgroup sel hsel l s)
        simpa [sum_const, card_univ, Fintype.card_fin] using this)
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
    have h2 := h1.scale (show (0:ℝ) ≤ 1 / (L * m) by positivity)
    refine (RankLE.mono ?_ (by ring_nf; exact le_rfl : L * (m * 2^k) ≤ m * L * 2^k))
    simpa [div_eq_inv_mul, mul_comm] using h2
  have hZ := havg (fun v => max v 0) (fun v => le_max_right _ _)
  have hDr := havg (fun v => max (-v) 0) (fun v => le_max_right _ _)
  have hD₀eq : D₀ = fun x y => (∑ l, ∑ s, max (-(H x y l s - c x)) 0) / (L * m) := by
    funext x y; simp only [D₀, neg_sub]
  refine ⟨fun x y => P x y * D₀ x y, fun x y => ⟨?_, ?_⟩, ?_, ?_⟩
  · exact mul_nonneg (nn hP x y) (div_nonneg (sum_nonneg fun l _ => sum_nonneg fun s _ =>
      le_max_right _ _) (by positivity))
  · have hgP : g * P x y ≤ S x y := by
      rw [hid]; nlinarith [nn hP x y, nn hR x y, hgap x y]
    have hP0 := nn hP x y
    calc P x y * D₀ x y ≤ P x y * (g * ε) := mul_le_mul_of_nonneg_left (hD₀ x y) hP0
      _ = ε * (g * P x y) := by ring
      _ ≤ ε * S x y := mul_le_mul_of_nonneg_left hgP hε.le
  · have he : (fun x y => S x y + P x y * D₀ x y) = (fun x y => P x y * Z x y + R x y) := by
      funext x y; rw [hid, ← sub_eq_iff_eq_add.mpr (hdiff x y).symm]; ring
    rw [he]
    exact ((hP.mul hZ).add hR).mono (by rw [add_comm])
  · rw [hD₀eq]
    exact (hP.mul hDr).mono (Nat.le_add_left _ _)

end Paper.FixedList

end Lemmata.BoundedIndependence

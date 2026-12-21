module

public import Lemmata.RelativeNash.MonitorLower
public import Lemmata.RelativeNash.MultiDuplicate
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Lemmata.RelativeNash.SharpLower

@[expose] public section

/-!
# The multiplayer lower bound in every dimension (Appendix D.4)

In the truncated bound for `k = s + 2 ≥ 3` players, every admissible `d` gives a game
with exactly `n` actions per player in which both designated players need
`c_k (d/ρ²) ln(1 + n ρ²/d)` actions, with `c_k = 2^{-42} for ρ < 1/4096`.
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace Lemmata.RelativeNash.MonitorGame
open Finset Lemmata.RelativeNash.Multi

lemma four_mul_le_two_pow {L : ℕ} (hL : 4 ≤ L) : 4 * L ≤ 2 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L hL ih => rw [pow_succ]; omega

instance (s L h : ℕ) (m : Fin s → ℕ) [NeZero L] [NeZero h] : ∀ i, Nonempty (Act s L h m i)
  | none => ⟨((0 : Fin L), (0 : Fin h))⟩
  | some none => ⟨Sum.inr (0 : Fin L)⟩
  | some (some _) => ⟨⟨∅, by simp⟩⟩

/-- Finite-dimensional monitor lower bound. The threshold and the leading
constant are uniform in the number of players. -/
theorem multi_hybrid_lower {s n : ℕ} {ε δ d : ℝ} (hs : 1 ≤ s) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hρ : 0 < ε + δ) (hρC : ε + δ < 1 / 4096) (hd : 256 ≤ d)
    (hdρ : d * (ε + δ) ^ (s + 1) ≤ 1) (hδd : δ * d ≤ ε + δ)
    (hdn : d ≤ Real.logb 2 (2 * n)) :
    ∃ A : Role s → Pure (fun _ : Role s => Fin n) → ℝ,
      (∀ i σ, 0 ≤ A i σ ∧ A i σ ≤ 1) ∧
      ∀ x : Mixed (fun _ : Role s => Fin n), HybANE ε δ A x →
        Real.log (1 + n * ((ε + δ) ^ 2 / d)) ≤ 2^42 * suppSize (x none) * ((ε + δ) ^ 2 / d) ∧
        Real.log (1 + n * ((ε + δ) ^ 2 / d)) ≤ 2^42 * suppSize (x (some none)) * ((ε + δ) ^ 2 / d) := by
  set ρ := ε + δ with hρdef
  have hd0 : 0 < d := by linarith
  -- the number of labels
  set L := ⌊d⌋₊ - 1 with hLdef
  have hfl : (⌊d⌋₊ : ℝ) ≤ d := Nat.floor_le hd0.le
  have hfl' : d < (⌊d⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one d
  have hfl1 : 1 ≤ ⌊d⌋₊ := by
    have : (1 : ℝ) < (⌊d⌋₊ : ℝ) + 1 := by linarith
    exact_mod_cast (show (0 : ℝ) < ⌊d⌋₊ by linarith)
  have hLR : (L : ℝ) = ⌊d⌋₊ - 1 := by rw [hLdef, Nat.cast_sub hfl1, Nat.cast_one]
  have hLd : (L : ℝ) ≤ d := by linarith
  have hLd2 : d / 2 ≤ (L : ℝ) := by linarith
  have hLC : (128:ℝ) ≤ L := by linarith
  have hL4 : 4 ≤ L := by
    have : (4 : ℝ) ≤ L := by linarith
    exact_mod_cast this
  have hL0 : (0 : ℝ) < L := by linarith
  -- dimension
  have hn2 : 2 ^ (L + 1) ≤ 2 * n := by
    have h1 : (2 : ℝ) ^ d ≤ 2 * n := by
      have hpos : (0 : ℝ) < 2 * n := by
        by_contra hc; push Not at hc
        have : Real.logb 2 (2 * n) ≤ 0 := by
          rcases (show (0 : ℝ) ≤ 2 * n by positivity).lt_or_eq with h | h
          · linarith
          · rw [← h, Real.logb_zero]
        linarith
      exact (Real.le_logb_iff_rpow_le (by norm_num) hpos).mp hdn
    have h2 : (2 : ℝ) ^ (L + 1) ≤ 2 ^ d := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast; linarith
    exact_mod_cast h2.trans h1
  have hnL : 2 ^ L ≤ n := by rw [pow_succ] at hn2; omega
  have h4L : 4 * L ≤ n := (four_mul_le_two_pow hL4).trans hnL
  set h := n / (2 * L) with hhdef
  have hh1 : 0 < h := Nat.div_pos (by omega) (by omega)
  have hhR : (n : ℝ) / (4 * L) ≤ h := by
    have h1 : n < 2 * L * (n / (2 * L) + 1) := Nat.lt_mul_div_succ n (by omega)
    have h2 : (n : ℝ) < 2 * L * (h + 1) := by exact_mod_cast h1
    have h3 : (4 * L : ℝ) ≤ n := by exact_mod_cast h4L
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  -- the game on labels
  have hLρ : (L : ℝ) * ρ ^ (s + 1) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right hLd (by positivity)) hdρ
  have hδL : δ * L ≤ ρ := le_trans (mul_le_mul_of_nonneg_left hLd hδ) hδd
  obtain ⟨a, F, hAF, hlow⟩ := monitor_lower hs hh1 hε hδ hρ hρC hLC hLρ hδL
  have : NeZero L := ⟨by omega⟩
  have : NeZero h := ⟨by omega⟩
  set m := slots s L
  have hcard : ∀ i, Fintype.card (Act s L h m i) ≤ n := by
    intro i
    rcases i with _ | _ | r
    · rw [card_one]
      have := Nat.mul_div_le n (2 * L); rw [← hhdef] at this; nlinarith
    · rw [card_two]
      have := Nat.mul_div_le n (2 * L); rw [← hhdef] at this; nlinarith
    · exact (card_mon r).trans hnL
  have hπ : ∀ i, ∃ f : Fin n → Act s L h m i, Function.Surjective f :=
    fun i => exists_surj (hcard i)
  choose π hπ using hπ
  refine ⟨pull π (game a F), fun i σ => hAF i _, fun x hx => ?_⟩
  have hx' := hyb_push π hπ (game a F) hx
  obtain ⟨h1, h2⟩ := hlow _ hx'
  have hs1 := supp_push π hx.1 none
  have hs2 := supp_push π hx.1 (some none)
  set b := 4096 * ρ with hbdef
  have hb : 0 < b := by positivity
  have ht : (n:ℝ) * (ρ ^ 2/d) ≤ h * b ^ 2 := by
    calc (n:ℝ) * (ρ ^ 2/d) = n / (4*d) * (4*ρ^2) := by ring
      _ ≤ n / (4*(L:ℝ)) * (4*ρ^2) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
          (by positivity) (by linarith)) (by positivity)
      _ ≤ h * b^2 := mul_le_mul hhR (by rw [hbdef]; nlinarith [sq_nonneg ρ])
        (by positivity) (by positivity)
  have hlog := Real.log_le_log (show (0:ℝ) < 1+n*(ρ^2/d) by positivity)
    (show (1:ℝ)+n*(ρ^2/d) ≤ 1+h*b^2 by linarith)
  have conv (S T : ℕ) (hS : L * Scaling.threshold h b ≤ 2048 * S) (hst : S ≤ T) :
      Real.log (1 + n * (ρ ^ 2 / d)) ≤ 2^42 * T * (ρ ^ 2 / d) := by
    refine hlog.trans ?_
    have ht' : (L:ℝ) * Real.log (1+h*b^2) ≤ 2^41 * T * ρ^2 := by
      have hh : (L:ℝ) * Scaling.threshold h b ≤ 2048 * T := hS.trans (by
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hst) (by norm_num))
      rw [Scaling.threshold,← mul_div_assoc,div_le_iff₀ (by positivity)] at hh
      rw [hbdef] at hh ⊢
      linarith only [hh]
    have hlog' := Real.log_nonneg (show (1:ℝ) ≤ 1+h*b^2 by
      exact le_add_of_nonneg_right (by positivity))
    rw [← mul_div_assoc,le_div_iff₀ hd0]
    linarith only [mul_le_mul_of_nonneg_right hLd2 hlog',ht']
  exact ⟨conv _ _ h1 hs1,conv _ _ h2 hs2⟩

/-! ## Embedding two-player games, and Main Theorem 3 (lower bound) -/

section embed
variable {ι : Type} [Fintype ι] [DecidableEq ι] {α : ι → Type}
  [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]

/-- Expectation of a function of one coordinate. -/
lemma ext_coord {x : Mixed α} (hx : Dist x) (j : ι) (g : α j → ℝ) :
    Multi.ext (fun σ => g (σ j)) x = ∑ b, x j b * g b := by
  unfold Multi.ext prob
  set v : ∀ l, α l → ℝ := Function.update x j (fun a => x j a * g a) with hv
  have key : ∀ σ : Pure α, (∏ l, x l (σ l)) * g (σ j) = ∏ l, v l (σ l) := by
    intro σ
    rw [← Finset.mul_prod_erase univ _ (mem_univ j), ← Finset.mul_prod_erase univ _ (mem_univ j)]
    rw [hv, Function.update_self]
    have : ∏ l ∈ univ.erase j, Function.update x j (fun a => x j a * g a) l (σ l) =
        ∏ l ∈ univ.erase j, x l (σ l) :=
      prod_congr rfl fun l hl => by rw [Function.update_of_ne (ne_of_mem_erase hl)]
    rw [this]; ring
  simp only [key]
  rw [← Fintype.prod_sum v, ← Finset.mul_prod_erase univ _ (mem_univ j)]
  have : ∏ l ∈ univ.erase j, ∑ a, v l a = 1 :=
    prod_eq_one fun l hl => by rw [hv, Function.update_of_ne (ne_of_mem_erase hl)]; exact (hx l).2
  rw [this, mul_one, hv, Function.update_self]

end embed

/-- Two-player game `(A, B)` on the first two players; the monitors get zero. -/
def embed2 {s n : ℕ} (A B : Fin n → Fin n → ℝ) : Role s → Pure (fun _ : Role s => Fin n) → ℝ
  | none => fun σ => A (σ none) (σ (some none))
  | some none => fun σ => B (σ (some none)) (σ none)
  | some (some _) => fun _ => 0

lemma embed2_rel {s n : ℕ} {A B : Fin n → Fin n → ℝ} {ε : ℝ}
    {x : Mixed (fun _ : Role s => Fin n)} (hx : RelANE ε (embed2 A B) x) :
    RelativeANE ε A B (x none) (x (some none)) := by
  have hy := hx.1
  have d1 : ∀ c, dev (embed2 A B) x none c = vals A (x (some none)) c := by
    intro c
    rw [← ext_update _ hy]
    have : (fun σ : Pure (fun _ : Role s => Fin n) => embed2 A B none (Function.update σ none c)) =
        fun σ => A c (σ (some none)) := by
      funext σ; simp only [embed2, Function.update_self]
      rw [Function.update_of_ne (by simp)]
    rw [this, ext_coord hy]; rfl
  have d2 : ∀ c, dev (embed2 A B) x (some none) c = vals B (x none) c := by
    intro c
    rw [← ext_update _ hy]
    have : (fun σ : Pure (fun _ : Role s => Fin n) =>
        embed2 A B (some none) (Function.update σ (some none) c)) = fun σ => B c (σ none) := by
      funext σ; simp only [embed2, Function.update_self]
      rw [Function.update_of_ne (by simp)]
    rw [this, ext_coord hy]; rfl
  refine ⟨hy none, hy (some none), fun c => ?_, fun c => ?_⟩
  · have := hx.2 none c
    rw [pay_eq_avg, show dev (embed2 A B) x none = vals A (x (some none)) from funext d1] at this
    exact this
  · have := hx.2 (some none) c
    rw [pay_eq_avg, show dev (embed2 A B) x (some none) = vals B (x none) from funext d2] at this
    exact this

lemma hyb_of_rel {ι : Type} [Fintype ι] [DecidableEq ι] {α : ι → Type}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] {A : ι → Pure α → ℝ} {ε : ℝ} {x : Mixed α}
    (h : RelANE ε A x) : HybANE ε 0 A x :=
  ⟨h.1, fun i c => by have := h.2 i c; linarith⟩

lemma embed2_hyb {s n : ℕ} {A B : Fin n → Fin n → ℝ} {ε δ : ℝ}
    {x : Mixed (fun _ : Role s => Fin n)} (hx : HybANE ε δ (embed2 A B) x) :
    HybridANE ε δ A B (x none) (x (some none)) := by
  have hy := hx.1
  have d1 : ∀ c, dev (embed2 A B) x none c = vals A (x (some none)) c := by
    intro c
    rw [← ext_update _ hy]
    have : (fun σ : Pure (fun _ : Role s => Fin n) => embed2 A B none (Function.update σ none c)) =
        fun σ => A c (σ (some none)) := by
      funext σ; simp only [embed2, Function.update_self]
      rw [Function.update_of_ne (by simp)]
    rw [this, ext_coord hy]; rfl
  have d2 : ∀ c, dev (embed2 A B) x (some none) c = vals B (x none) c := by
    intro c
    rw [← ext_update _ hy]
    have : (fun σ : Pure (fun _ : Role s => Fin n) =>
        embed2 A B (some none) (Function.update σ (some none) c)) = fun σ => B c (σ none) := by
      funext σ; simp only [embed2, Function.update_self]
      rw [Function.update_of_ne (by simp)]
    rw [this, ext_coord hy]; rfl
  refine ⟨hy none, hy (some none), fun c => ?_, fun c => ?_⟩
  · have := hx.2 none c
    rw [pay_eq_avg, show dev (embed2 A B) x none = vals A (x (some none)) from funext d1] at this
    exact this
  · have := hx.2 (some none) c
    rw [pay_eq_avg, show dev (embed2 A B) x (some none) = vals B (x none) from funext d2] at this
    exact this

/-- `u ↦ ln(1+nu)/u` is antitone on `u > 0`. -/
lemma log_ratio_anti {N a b : ℝ} (hN : 0 ≤ N) (ha : 0 < a) (hab : a ≤ b) :
    Real.log (1 + N * b) / b ≤ Real.log (1 + N * a) / a := by
  have hb : 0 < b := ha.trans_le hab
  set t := b / a with ht
  have ht1 : 1 ≤ t := by rw [ht, le_div_iff₀ ha]; linarith
  have hy : 0 ≤ N * a := by positivity
  have bern := one_add_mul_self_le_rpow_one_add (show (-1 : ℝ) ≤ N * a by linarith) ht1
  have hbt : N * b = t * (N * a) := by rw [ht]; field_simp
  have hlog : Real.log (1 + N * b) ≤ t * Real.log (1 + N * a) := by
    rw [hbt, ← Real.log_rpow (by linarith)]
    exact Real.log_le_log (by nlinarith) bern
  rw [div_le_div_iff₀ hb ha]
  calc Real.log (1 + N * b) * a ≤ t * Real.log (1 + N * a) * a :=
        mul_le_mul_of_nonneg_right hlog ha.le
    _ = Real.log (1 + N * a) * b := by rw [ht]; field_simp

lemma embed2_mem {s n : ℕ} {A B : Fin n → Fin n → ℝ} (hAB : Binary.WinLose A B) (i : Role s)
    (σ : Pure (fun _ : Role s => Fin n)) : 0 ≤ embed2 A B i σ ∧ embed2 A B i σ ≤ 1 := by
  rcases i with _ | _ | r
  · simp only [embed2]
    rcases (hAB (σ none) (σ (some none))).1 with h | h <;> rw [h] <;> norm_num
  · simp only [embed2]
    rcases (hAB (σ none) (σ (some none))).2.1 with h | h <;> rw [h] <;> norm_num
  · simp [embed2]

/-- Reciprocal of the coefficient. For small errors it is absolute, even
when the number of players grows. -/
def multiCost (s : ℕ) (ρ : ℝ) : ℝ :=
  if ρ < 1 / 4096 then 2^42 else 921600 * 4096^s

/-- All intermediate hybrid scales, including the two-player endpoint.
If u differs from the two-player scale, the monitor labels must fit. -/
theorem multi_hybrid_at {s n : ℕ} {ε δ u : ℝ} (hs : 1 ≤ s) (hn : 0 < n) (hε : 0 ≤ ε)
    (hδ : 0 ≤ δ) (hρ : 0 < ε+δ) (herr : 3*ε+4*δ < 1)
    (hu : max ((ε+δ)^(s+3)) ((ε+δ)*δ) ≤ u) (hu' : u ≤ hybridScale ε δ)
    (hfit : u = hybridScale ε δ ∨ (ε+δ)^2/u ≤ Real.logb 2 (2*n)) :
    ∃ A : Role s → Pure (fun _ : Role s => Fin n) → ℝ,
      (∀ i σ, 0 ≤ A i σ ∧ A i σ ≤ 1) ∧
      ∀ x : Mixed (fun _ : Role s => Fin n), HybANE ε δ A x →
        Real.log (1+n*u) ≤ multiCost s (ε+δ) * suppSize (x none) * u ∧
        Real.log (1+n*u) ≤ multiCost s (ε+δ) * suppSize (x (some none)) * u := by
  set ρ := ε+δ
  have hup : ρ^(s+3) ≤ u := (le_max_left _ _).trans hu
  have hud : ρ*δ ≤ u := (le_max_right _ _).trans hu
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hup
  have hemb (hcomp : 921600 * hybridScale ε δ ≤ multiCost s ρ * u) :
      ∃ A : Role s → Pure (fun _ : Role s => Fin n) → ℝ,
        (∀ i σ, 0 ≤ A i σ ∧ A i σ ≤ 1) ∧
        ∀ x : Mixed (fun _ : Role s => Fin n), HybANE ε δ A x →
          Real.log (1+n*u) ≤ multiCost s ρ * suppSize (x none) * u ∧
          Real.log (1+n*u) ≤ multiCost s ρ * suppSize (x (some none)) * u := by
    obtain ⟨A,B,hAB,hlow⟩ := sharp_hybrid_lower hn hε hδ hρ herr
    refine ⟨embed2 A B,embed2_mem hAB,fun x hx => ?_⟩
    obtain ⟨h1,h2⟩ := hlow _ _ (embed2_hyb hx)
    have conv (y : Fin n → ℝ) (hy : Large (hybridScale ε δ) y) :
        Real.log (1+n*u) ≤ multiCost s ρ * suppSize y * u := by
      refine (Real.log_le_log (by positivity)
        (add_le_add_right (mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg n)) 1)).trans
        (hy.trans ?_)
      linarith only [mul_le_mul_of_nonneg_right hcomp (Nat.cast_nonneg (α := ℝ) (suppSize y))]
    exact ⟨conv _ h1,conv _ h2⟩
  by_cases hr : ρ < 1/4096
  · have hsmall (h : hybridScale ε δ ≤ 256*u) :=
      hemb (by rw [multiCost,ite_eq_left hr]; linarith only [h,hu0])
    rcases hfit with hfit|hfit
    · exact hsmall (by linarith only [hu0,hfit])
    set d := ρ^2/u
    by_cases hd : 256 ≤ d
    · have hdu : ρ^2/d = u := by unfold d; field_simp
      have hdρ : d*ρ^(s+1) ≤ 1 := by
        rw [show d*ρ^(s+1) = ρ^(s+3)/u by unfold d; ring]
        exact (div_le_one hu0).mpr hup
      have hδd : δ * d ≤ ρ := by
        rw [show δ*d = ρ*(ρ*δ/u) by unfold d; ring]
        exact mul_le_of_le_one_right hρ.le ((div_le_one hu0).mpr hud)
      obtain ⟨A,hA,hlo⟩ := multi_hybrid_lower hs hε hδ hρ hr hd hdρ hδd hfit
      refine ⟨A,hA,fun x hx => ?_⟩
      rw [multiCost,ite_eq_left hr,← hdu]
      exact hlo x hx
    · have hl : ρ^2 < 256*u := (div_lt_iff₀ hu0).mp (lt_of_not_ge hd)
      apply hsmall
      exact max_le ((pow_le_pow_of_le_one hρ.le (by linarith) (by decide : 2 ≤ 3)).trans hl.le)
        (by linarith only [hud,hu0])
  · apply hemb
    rw [multiCost,ite_eq_right hr,mul_assoc]
    have h1 : 1 ≤ (4096*ρ)^s := one_le_pow₀ (by linarith)
    have h2 : 1 ≤ (4096:ℝ)^s := one_le_pow₀ (by norm_num)
    refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) (by norm_num)
    · calc ρ^3 ≤ (4096*ρ)^s * ρ^3 := le_mul_of_one_le_left (by positivity) h1
        _ = 4096^s * ρ^(s+3) := by rw [mul_pow,pow_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hup (by positivity)
    · exact hud.trans (le_mul_of_one_le_left hu0.le h2)

/-- The full hybrid scale once all the labels fit. -/
theorem multi_hybrid_lower_full {s n : ℕ} {ε δ : ℝ} (hs : 1 ≤ s) (hn : 0 < n) (hε : 0 ≤ ε)
    (hδ : 0 ≤ δ) (hρ : 0 < ε+δ) (herr : 3*ε+4*δ < 1)
    (hdn : (ε+δ)^2 / max ((ε+δ)^(s+3)) ((ε+δ)*δ) ≤ Real.logb 2 (2*n)) :
    ∃ A : Role s → Pure (fun _ : Role s => Fin n) → ℝ,
      (∀ i σ, 0 ≤ A i σ ∧ A i σ ≤ 1) ∧
      ∀ x : Mixed (fun _ : Role s => Fin n), HybANE ε δ A x →
        let u := max ((ε+δ)^(s+3)) ((ε+δ)*δ)
        Real.log (1+n*u) ≤ multiCost s (ε+δ) * suppSize (x none) * u ∧
        Real.log (1+n*u) ≤ multiCost s (ε+δ) * suppSize (x (some none)) * u :=
  multi_hybrid_at hs hn hε hδ hρ herr le_rfl
    (max_le_max (pow_le_pow_of_le_one hρ.le (by linarith) (by omega)) le_rfl) (.inr hdn)

/-- Main Theorem 3, for every dimension and all 0 < ε < 1/3. -/
theorem multi_relative_lower {s n : ℕ} {ε : ℝ} (hs : 1 ≤ s) (hn : 0 < n) (hε : 0 < ε)
    (hεC : ε < 1/3) :
    ∃ A : Role s → Pure (fun _ : Role s => Fin n) → ℝ,
      (∀ i σ, 0 ≤ A i σ ∧ A i σ ≤ 1) ∧
      ∀ x : Mixed (fun _ : Role s => Fin n), RelANE ε A x →
        let dstar := max (min ((1 / ε) ^ (s + 1)) (Real.logb 2 (2 * n))) (1 / ε)
        let u := ε ^ 2 / dstar
        Real.log (1+n*u) ≤ multiCost s ε * suppSize (x none) * u ∧
        Real.log (1+n*u) ≤ multiCost s ε * suppSize (x (some none)) * u := by
  let d := min ((1/ε)^(s+1)) (Real.logb 2 (2*n))
  let D := max d (1/ε)
  let u := ε^2/D
  have hD : 1/ε ≤ D := le_max_right _ _
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hu0 : 0 < u := by unfold u; positivity
  have h2 : hybridScale ε 0 = ε^3 := by simp [hybridScale, pow_pos hε 3 |>.le]
  have hu : max ((ε+0)^(s+3)) ((ε+0)*0) ≤ u := by
    rw [add_zero,mul_zero]
    refine max_le ?_ hu0.le
    have hh : D ≤ (1/ε)^(s+1) := max_le (min_le_left _ _)
      (le_self_pow₀ (by rw [le_div_iff₀ hε]; linarith) (by omega))
    calc ε^(s+3) = ε^2/((1/ε)^(s+1)) := by rw [div_pow]; field_simp; ring
      _ ≤ u := div_le_div_of_nonneg_left (by positivity) hD0 hh
  have hu' : u ≤ hybridScale ε 0 := by
    rw [h2]
    calc u ≤ ε^2/(1/ε) := div_le_div_of_nonneg_left (by positivity) (by positivity) hD
      _ = ε^3 := by field_simp
  have hf : u = hybridScale ε 0 ∨ (ε+0)^2/u ≤ Real.logb 2 (2*n) := by
    rcases le_total d (1/ε) with h|h
    · left; rw [h2]; unfold u D; rw [max_eq_right h]; field_simp
    · right; rw [add_zero,show ε^2/u = D by unfold u; field_simp]
      unfold D; rw [max_eq_left h]; exact min_le_right _ _
  obtain ⟨A,hA,hlow⟩ := multi_hybrid_at hs hn hε.le le_rfl (by simpa) (by linarith) hu hu' hf
  refine ⟨A,hA,fun x hx => ?_⟩
  simpa only [add_zero] using hlow x (hyb_of_rel hx)

/-- An empirical strategy of a list of length `T` has support at most `T`. -/
lemma suppSize_emp {ι : Type} [Fintype ι] [DecidableEq ι] {α : ι → Type}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] {T : ℕ} (ω : Fin T → Multi.Pure α) (i : ι) :
    suppSize (Multi.emp ω i) ≤ T := by
  unfold suppSize
  calc (Finset.univ.filter fun c => 0 < Multi.emp ω i c).card
      ≤ (Finset.univ.image fun t => ω t i).card := by
        refine Finset.card_le_card fun c hc => ?_
        have hc' := (Finset.mem_filter.mp hc).2
        simp only [Multi.emp] at hc'
        by_contra hne
        have : ∑ t, (if ω t i = c then (1 : ℝ) else 0) = 0 := Finset.sum_eq_zero fun t _ => by
          have : ω t i ≠ c := fun h => hne (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, h⟩)
          simp [this]
        rw [this, mul_zero] at hc'; exact lt_irrefl _ hc'
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = T := by rw [Finset.card_univ, Fintype.card_fin]

/-- Lower bound on the length of empirical lists. -/
theorem multi_list_lower {s n : ℕ} {ε : ℝ} (hs : 1 ≤ s) (hn : 0 < n) (hε : 0 < ε)
    (hεC : ε < 1/3) :
    ∃ A : Role s → Multi.Pure (fun _ : Role s => Fin n) → ℝ,
      (∀ i σ, 0 ≤ A i σ ∧ A i σ ≤ 1) ∧
      ∀ (T : ℕ) (ω : Fin T → Multi.Pure (fun _ : Role s => Fin n)),
        Multi.RelANE ε A (Multi.emp ω) →
        let dstar := max (min ((1 / ε) ^ (s + 1)) (Real.logb 2 (2 * n))) (1 / ε)
        let u := ε ^ 2 / dstar
        Real.log (1+n*u) ≤ multiCost s ε * T * u := by
  obtain ⟨A, hA, hlow⟩ := multi_relative_lower hs hn hε hεC
  refine ⟨A, hA, fun T ω h => ?_⟩
  have h1 := (hlow _ h).1
  refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ ?_) ?_)
  · exact_mod_cast suppSize_emp ω none
  · unfold multiCost; split <;> positivity
  · exact div_nonneg (by positivity) (le_trans (by positivity) (le_max_right _ (1/ε)))


/-- **Additive approximation with `k = s + 2 ≥ 2` players (lower bound of Table 1).** The
two-player game of Theorem 4.1 with errors `(0, δ)`, with constant payoffs for all further
players, forces `ln(1+nδ²) ≤ 921600 |supp x_i| δ²` for both designated players. -/
theorem multi_additive_lower {s n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ : 0 < δ) (hδ1 : δ < 1/4) :
    ∃ A : Role s → Pure (fun _ : Role s => Fin n) → ℝ,
      (∀ i σ, 0 ≤ A i σ ∧ A i σ ≤ 1) ∧
      ∀ x : Mixed (fun _ : Role s => Fin n), HybANE 0 δ A x →
        Large (δ ^ 2) (x none) ∧ Large (δ ^ 2) (x (some none)) := by
  obtain ⟨A, B, hAB, hlow⟩ := sharp_hybrid_lower hn le_rfl hδ.le (by simpa using hδ)
    (by linarith)
  refine ⟨embed2 A B, embed2_mem hAB, fun x hx => ?_⟩
  have hsc : hybridScale 0 δ = δ ^ 2 := by
    rw [hybridScale, zero_add, max_eq_right]; · ring
    nlinarith [pow_pos hδ 2, mul_le_mul_of_nonneg_right hδ1.le (sq_nonneg δ)]
  rw [← hsc]; exact hlow _ _ (embed2_hyb hx)

/-- **Main Theorem 2 / 3 with any number of further players.** The two-player relative lower
bound `Large (ε³)` holds with `k = s + 2 ≥ 2` players for both designated players. -/
theorem multi_two_relative_lower {s n : ℕ} {ε : ℝ} (hn : 0 < n) (hε : 0 < ε)
    (hε1 : ε < 1/3) :
    ∃ A : Role s → Pure (fun _ : Role s => Fin n) → ℝ,
      (∀ i σ, 0 ≤ A i σ ∧ A i σ ≤ 1) ∧
      ∀ x : Mixed (fun _ : Role s => Fin n), RelANE ε A x →
        Large (ε ^ 3) (x none) ∧ Large (ε ^ 3) (x (some none)) := by
  obtain ⟨A, B, hAB, hlow⟩ := sharp_relative_lower hn hε hε1
  exact ⟨embed2 A B, embed2_mem hAB, fun x hx => hlow _ _ (embed2_rel hx)⟩

/-- A list of length `T` whose empirical strategy satisfies `Large u` has
`ln(1+nu) ≤ 921600 T u`. -/
lemma large_list {s n T : ℕ} {u : ℝ} (hu : 0 ≤ u) (ω : Fin T → Pure (fun _ : Role s => Fin n))
    (i : Role s) (h : Large u (Multi.emp ω i)) :
    Real.log (1 + n * u) ≤ 921600 * T * u := by
  refine h.trans ?_
  have : (suppSize (Multi.emp ω i) : ℝ) ≤ T := by exact_mod_cast suppSize_emp ω i
  have := mul_le_mul_of_nonneg_right this hu
  nlinarith

/-- **Corollary 1.2 for `k = 2` and Table 1 (list lower bounds).** With `k = s + 2 ≥ 2`
players, lists whose empirical strategies form a relative `ε`-approximate equilibrium have
`ln(1+nε³) ≤ 921600 T ε³`; for additive error `δ`, `ln(1+nδ²) ≤ 921600 T δ²`. -/
theorem multi_list_lower_two {s n : ℕ} {ε : ℝ} (hn : 0 < n) (hε : 0 < ε)
    (hε1 : ε < 1/3) :
    ∃ A : Role s → Pure (fun _ : Role s => Fin n) → ℝ,
      (∀ i σ, 0 ≤ A i σ ∧ A i σ ≤ 1) ∧
      ∀ (T : ℕ) (ω : Fin T → Pure (fun _ : Role s => Fin n)), RelANE ε A (Multi.emp ω) →
        Real.log (1 + n * ε ^ 3) ≤ 921600 * T * ε ^ 3 := by
  obtain ⟨A, hA, hlow⟩ := multi_two_relative_lower (s := s) hn hε hε1
  exact ⟨A, hA, fun T ω h => large_list (by positivity) ω none (hlow _ h).1⟩

theorem multi_list_lower_additive {s n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ : 0 < δ)
    (hδ1 : δ < 1/4) :
    ∃ A : Role s → Pure (fun _ : Role s => Fin n) → ℝ,
      (∀ i σ, 0 ≤ A i σ ∧ A i σ ≤ 1) ∧
      ∀ (T : ℕ) (ω : Fin T → Pure (fun _ : Role s => Fin n)), HybANE 0 δ A (Multi.emp ω) →
        Real.log (1 + n * δ ^ 2) ≤ 921600 * T * δ ^ 2 := by
  obtain ⟨A, hA, hlow⟩ := multi_additive_lower (s := s) hn hδ hδ1
  exact ⟨A, hA, fun T ω h => large_list (by positivity) ω none (hlow _ h).1⟩

end Lemmata.RelativeNash.MonitorGame

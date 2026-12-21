module

public import Lemmata.RelativeNash.MonitorGame
public import Lemmata.RelativeNash.MultiUpper
public import Lemmata.RelativeNash.Monitor
public import Lemmata.RelativeNash.Skew
public import Lemmata.RelativeNash.Lower

@[expose] public section

/-!
# The multiplayer lower bound (Appendix D)

We analyse every profile of the monitor game that satisfies the hybrid condition
(4.1), deriving the hypotheses of `Lemmata.RelativeNash.Monitor` from the game itself.
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace Lemmata.RelativeNash.MonitorGame
open Finset Lemmata.RelativeNash.Multi

variable {s L h : ℕ} {m : Fin s → ℕ} {a ε δ : ℝ} {F : Fin h → Fin h → ℝ}

/-- Numerical hypotheses of Appendix D, with `ρ = ε + δ`. -/
structure Hyp (s L h : ℕ) (m : Fin s → ℕ) (a ε δ : ℝ) (F : Fin h → Fin h → ℝ) : Prop where
  s1 : 1 ≤ s
  L1 : 0 < L
  h1 : 0 < h
  cap : ∀ r : Fin s, ⌊1 / (3*a/64 * 4^(s-(r.val+1)))⌋₊ ≤ m r
  sm : 4 * (∑ r, (m r : ℝ)) ≤ L
  aL : a * L = 128
  a0 : 0 < a
  a1 : a ≤ 1
  F0 : ∀ c c', 0 ≤ F c c'
  F1 : ∀ c c', F c c' ≤ 1
  ε0 : 0 ≤ ε
  δ0 : 0 ≤ δ
  ρ0 : 0 < ε + δ
  ρ1 : ε + δ ≤ 1 / 4096
  r2 : (ε + δ) ^ s * (ε + δ) ≤ a / 128
  δa : 128 * δ ≤ (ε + δ) * a

variable (a F) in
/-- Unscaled actual payoffs of the first two players. -/
def P1 (x : Mixed (Act s L h m)) : ℝ := ∑ c : A1 L h, x none c * D1 a F x c.1 c.2

variable (a F) in
def P2 (x : Mixed (Act s L h m)) : ℝ := ∑ c : A2 L h, x (some none) c * D2 a F x c

variable {x : Mixed (Act s L h m)}

lemma pay_one (hx : Dist x) : pay (game a F) x none = P1 a F x / 8 := by
  rw [pay_eq_avg, P1, sum_div]
  exact sum_congr rfl fun c _ => by rw [dev_one a F hx]; ring

lemma pay_two (hx : Dist x) : pay (game a F) x (some none) = P2 a F x / 8 := by
  rw [pay_eq_avg, P2, sum_div]
  exact sum_congr rfl fun c _ => by rw [dev_two a F hx]; ring

lemma hyb_one (hx : HybANE ε δ (game a F) x) (c : A1 L h) :
    (1 - ε) * D1 a F x c.1 c.2 ≤ P1 a F x + 8 * δ := by
  have := hx.2 none c
  rw [dev_one a F hx.1, pay_one hx.1] at this
  linarith

lemma hyb_two (hx : HybANE ε δ (game a F) x) (c : A2 L h) :
    (1 - ε) * D2 a F x c ≤ P2 a F x + 8 * δ := by
  have := hx.2 (some none) c
  rw [dev_two a F hx.1, pay_two hx.1] at this
  linarith

/-! ## Bounds on the deviation payoffs -/

section bounds
variable (H : Hyp s L h m a ε δ F) (hx : Dist x)
include H hx

lemma D1_ge (i : Fin L) (c : Fin h) : o x i * a ≤ D1 a F x i c := by
  unfold D1
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (sum_nonneg fun c' _ => mul_nonneg ((hx (some none)).1 _) (H.F0 c c'))) (o_nonneg hx i)

lemma D1_le (i : Fin L) (c : Fin h) : D1 a F x i c ≤ o x i * (a + q x i) := by
  unfold D1 q
  refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ a) (o_nonneg hx i)
  exact sum_le_sum fun c' _ => by
    have := mul_le_mul_of_nonneg_left (H.F1 c c') ((hx (some none)).1 (Sum.inl (i, c')))
    linarith [(hx (some none)).1 (Sum.inl (i, c'))]

lemma D2_inl_ge (i : Fin L) (c' : Fin h) : o x i * a ≤ D2 a F x (Sum.inl (i, c')) := by
  simp only [D2]
  refine mul_le_mul_of_nonneg_left ?_ (o_nonneg hx i)
  have : 0 ≤ ∑ c, x none (i, c) * (1 - F c c') :=
    sum_nonneg fun c _ => mul_nonneg ((hx none).1 _) (by linarith [H.F1 c c'])
  linarith

lemma D2_inl_le (i : Fin L) (c' : Fin h) :
    D2 a F x (Sum.inl (i, c')) ≤ o x i * (a + p x i) := by
  simp only [D2, p]
  refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ a) (o_nonneg hx i)
  exact sum_le_sum fun c _ => by
    have := mul_le_mul_of_nonneg_left (H.F0 c c') ((hx none).1 (i, c))
    linarith [(hx none).1 (i, c)]

lemma exists_open : ∃ i, 3 / 4 ≤ o x i := by
  by_contra hne
  push Not at hne
  have hL : (0 : ℝ) < L := by exact_mod_cast H.L1
  have h1 := sum_o (s := s) (m := m) hx
  have h2 : ∑ i, o x i < ∑ _i : Fin L, (3 / 4 : ℝ) :=
    Finset.sum_lt_sum_of_nonempty (univ_nonempty_iff.mpr ⟨⟨0, H.L1⟩⟩) fun i _ => hne i
  have hsm := H.sm
  simp at h2
  linarith

end bounds

/-! ## The best responses -/

lemma exists_max {β : Type} [Fintype β] [Nonempty β] (v : β → ℝ) : ∃ c, ∀ c', v c' ≤ v c := by
  obtain ⟨c, -, hc⟩ := Finset.exists_max_image univ v univ_nonempty
  exact ⟨c, fun c' => hc c' (mem_univ c')⟩

/-- The regret bound in unscaled units. -/
lemma loss_of {β : Type} [Fintype β] {w v : β → ℝ} (hw : w ∈ distSet β) {P V : ℝ}
    (hP : P = ∑ c, w c * v c) (_hv : ∀ c, v c ≤ V) {c0 : β} (hc0 : v c0 = V)
    (hyb : (1 - ε) * v c0 ≤ P + 8 * δ) (hε : ε ≤ ε + δ) (h8 : 32 * δ ≤ (ε + δ) * V)
    (hV : 0 ≤ V) : ∑ c, w c * (V - v c) ≤ 5/4 * (ε + δ) * V := by
  have : ∑ c, w c * (V - v c) = V - P := by
    rw [hP]; simp only [mul_sub, sum_sub_distrib, ← sum_mul, hw.2, one_mul]
  rw [this, hc0] at *
  nlinarith

/-! ## Best responses, loss bounds and the budget -/

section budget
variable [NeZero L] [NeZero h]

variable (a F) in
def V1 (x : Mixed (Act s L h m)) : ℝ :=
  (univ : Finset (A1 L h)).sup' univ_nonempty (fun c => D1 a F x c.1 c.2)

variable (a F) in
def W2 (x : Mixed (Act s L h m)) : ℝ :=
  (univ : Finset (A2 L h)).sup' univ_nonempty (fun c => D2 a F x c)

lemma le_V1 (c : A1 L h) : D1 a F x c.1 c.2 ≤ V1 a F x :=
  le_sup' (fun c : A1 L h => D1 a F x c.1 c.2) (mem_univ c)

lemma le_W2 (c : A2 L h) : D2 a F x c ≤ W2 a F x :=
  le_sup' (fun c : A2 L h => D2 a F x c) (mem_univ c)

omit [NeZero L] [NeZero h] in
lemma sum_A1 (f : A1 L h → ℝ) : ∑ c, f c = ∑ i, ∑ c, f (i, c) := Fintype.sum_prod_type _

variable (x) in
def Z1 : ℝ := ∑ i, o x i * ∑ c, ∑ c', x none (i, c) * x (some none) (Sum.inl (i, c')) * F c c'
variable (x) in
def Z2 : ℝ := ∑ i, o x i * ∑ c', ∑ c, x (some none) (Sum.inl (i, c')) * x none (i, c) * (1 - F c c')

lemma P1_eq : P1 a F x = a * ∑ i, o x i * p x i + Z1 (F := F) x := by
  unfold P1 Z1 p
  rw [sum_A1, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [D1, mul_add, mul_sum, sum_add_distrib]
  congr 1
  · exact sum_congr rfl fun _ _ => by ring
  · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma P2_eq : P2 a F x = a * ∑ i, o x i * q x i + Z2 (F := F) x + 8 * M x s := by
  unfold P2 Z2 M q d
  rw [sum_A2]
  simp only [D2, e_s]
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_add, mul_sum, sum_add_distrib]
  congr 1
  · congr 1
    · exact sum_congr rfl fun _ _ => by ring
    · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · ring

variable (H : Hyp s L h m a ε δ F) (hx : HybANE ε δ (game a F) x)
include H hx

lemma V1_ge : 3 * a / 4 ≤ V1 a F x := by
  obtain ⟨i, hi⟩ := exists_open H hx.1
  have h1 := D1_ge H hx.1 i 0
  have h2 := le_V1 (a := a) (F := F) (x := x) (i, 0)
  nlinarith [H.a0]

lemma W2_ge : 3 * a / 4 ≤ W2 a F x := by
  obtain ⟨i, hi⟩ := exists_open H hx.1
  have h1 := D2_inl_ge H hx.1 i 0
  have h2 := le_W2 (a := a) (F := F) (x := x) (Sum.inl (i, 0))
  nlinarith [H.a0]

lemma guard (i : Fin L) : 8 * o x i * p x i ≤ W2 a F x := by
  have := le_W2 (a := a) (F := F) (x := x) (Sum.inr i)
  simp only [D2] at this; linarith

lemma lossV : ∑ c : A1 L h, x none c * (V1 a F x - D1 a F x c.1 c.2) ≤
    5/4 * (ε + δ) * V1 a F x := by
  obtain ⟨c0, -, hc0⟩ := exists_mem_eq_sup' (univ_nonempty (α := A1 L h))
    (fun c => D1 a F x c.1 c.2)
  have hV := V1_ge H hx
  refine loss_of (hx.1 none) rfl le_V1 hc0.symm (hyb_one hx c0) (by linarith [H.δ0]) ?_
    (by linarith [H.a0])
  nlinarith [H.δa, H.ρ0,H.δ0]

lemma lossW : ∑ c : A2 L h, x (some none) c * (W2 a F x - D2 a F x c) ≤
    5/4 * (ε + δ) * W2 a F x := by
  obtain ⟨c0, -, hc0⟩ := exists_mem_eq_sup' (univ_nonempty (α := A2 L h)) (fun c => D2 a F x c)
  have hW := W2_ge H hx
  have hV := V1_ge H hx
  refine loss_of (hx.1 (some none)) rfl le_W2 hc0.symm (hyb_two hx c0) (by linarith [H.δ0]) ?_
    (by linarith [H.a0])
  nlinarith [H.δa, H.ρ0,H.δ0]

lemma P1_ge : (1 - 5/4 * (ε + δ)) * V1 a F x ≤ P1 a F x := by
  have := lossV H hx
  have e : ∑ c : A1 L h, x none c * (V1 a F x - D1 a F x c.1 c.2) = V1 a F x - P1 a F x := by
    unfold P1; simp only [mul_sub, sum_sub_distrib, ← sum_mul, (hx.1 none).2, one_mul]
  linarith

lemma P2_ge : (1 - 5/4 * (ε + δ)) * W2 a F x ≤ P2 a F x := by
  have := lossW H hx
  have e : ∑ c : A2 L h, x (some none) c * (W2 a F x - D2 a F x c) = W2 a F x - P2 a F x := by
    unfold P2; simp only [mul_sub, sum_sub_distrib, ← sum_mul, (hx.1 (some none)).2, one_mul]
  linarith


/-- The second player's loss restricted to regular actions at a set of labels. -/
lemma loss_labels (T : Finset (Fin L)) {U : ℝ}
    (hU : ∀ i ∈ T, ∀ c, D2 a F x (Sum.inl (i, c)) ≤ U) :
    (∑ i ∈ T, q x i) * (W2 a F x - U) ≤ 5/4 * (ε + δ) * W2 a F x := by
  refine le_trans ?_ (lossW H hx)
  rw [sum_A2]
  have hinr : 0 ≤ ∑ g, x (some none) (Sum.inr g) * (W2 a F x - D2 a F x (Sum.inr g)) :=
    sum_nonneg fun g _ => mul_nonneg ((hx.1 (some none)).1 _) (sub_nonneg.mpr (le_W2 _))
  have hall : ∀ i, 0 ≤ ∑ c, x (some none) (Sum.inl (i, c)) *
      (W2 a F x - D2 a F x (Sum.inl (i, c))) :=
    fun i => sum_nonneg fun c _ => mul_nonneg ((hx.1 (some none)).1 _) (sub_nonneg.mpr (le_W2 _))
  calc (∑ i ∈ T, q x i) * (W2 a F x - U)
      = ∑ i ∈ T, ∑ c, x (some none) (Sum.inl (i, c)) * (W2 a F x - U) := by
        unfold q; rw [sum_mul]; exact sum_congr rfl fun i _ => by rw [sum_mul]
    _ ≤ ∑ i ∈ T, ∑ c, x (some none) (Sum.inl (i, c)) * (W2 a F x - D2 a F x (Sum.inl (i, c))) :=
        sum_le_sum fun i hi => sum_le_sum fun c _ =>
          mul_le_mul_of_nonneg_left (by linarith [hU i hi c]) ((hx.1 (some none)).1 _)
    _ ≤ ∑ i, ∑ c, x (some none) (Sum.inl (i, c)) * (W2 a F x - D2 a F x (Sum.inl (i, c))) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ T) fun i _ _ => hall i
    _ ≤ _ := le_add_of_nonneg_right hinr

end budget

/-- Labels heavier than the reciprocal of the unrounded capacity.
This deviation exists even when the rounded capacity is zero. -/
def heavy (H : Hyp s L h m a ε δ F) {y : Mixed (Act s L h m)} (hy : Dist y)
    (r : Fin s) : MSet L (m r) :=
  ⟨univ.filter (fun g => 3*a/64 * 4^(s-(r.val+1)) < p y g), by
    let T := 3*a/64 * 4^(s-(r.val+1))
    have ht : 0 < T := by have := H.a0; unfold T; positivity
    have hc : ((univ.filter (fun g => T < p y g)).card : ℝ) * T ≤ 1 := by
      calc ((univ.filter (fun g => T < p y g)).card : ℝ) * T
          = ∑ _g ∈ univ.filter (fun g => T < p y g), T := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ g ∈ univ.filter (fun g => T < p y g), p y g :=
            sum_le_sum fun g hg => (mem_filter.mp hg).2.le
        _ ≤ ∑ g, p y g := sum_le_sum_of_subset_of_nonneg (subset_univ _)
            fun g _ _ => p_nonneg hy g
        _ = 1 := sum_p hy
    exact (Nat.le_floor ((le_div_iff₀ ht).mpr hc)).trans (H.cap r)⟩

/-- Missed guard matches. The benchmark changes with the monitor. -/
lemma missed (H : Hyp s L h m a ε δ F) (hx : HybANE ε δ (game a F) x) {pstar : ℝ}
    (hp : ∀ i, p x i ≤ pstar) :
    M x s ≤ ((ε + δ) ^ s * pstar + 25*a/512) * (∑ i, d x i) + 2*δ := by
  have hy := hx.1
  refine Monitor.catch_bound (M x) s H.ρ0.le H.ρ1 H.a0 H.δ0
    (sum_nonneg fun i _ => d_nonneg hy i) ?_ ?_
  · unfold M
    simp only [e_zero hy, mul_one]
    rw [mul_comm pstar, sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hp i) (d_nonneg hy i)
  intro t ht
  let r : Fin s := ⟨t,ht⟩
  let S := heavy H hy r
  let T := 3*a/64 * 4^(s-(t+1))
  have hT : 0 < T := by have := H.a0; unfold T; positivity
  have hg := hx.2 (some (some r)) S
  rw [pay_mon, dev_mon a F hy] at hg
  change (1-ε)*(∑ g, d x g*p x g*(ind (g ∈ S.1)*e x t g)) ≤ M x t - M x (t+1) + δ at hg
  have hb : M x t - ∑ g, d x g*p x g*(ind (g ∈ S.1)*e x t g) ≤ T * ∑ g, d x g := by
    unfold M
    rw [← sum_sub_distrib,mul_comm T,sum_mul]
    refine sum_le_sum fun g _ => ?_
    by_cases h : g ∈ S.1
    · simp only [ind,h,ite_true,one_mul,sub_self]
      exact mul_nonneg (d_nonneg hy g) hT.le
    · simp only [ind,h,ite_false,zero_mul,mul_zero,sub_zero]
      have hp' : p x g ≤ T := le_of_not_gt fun hc => h (mem_filter.mpr ⟨mem_univ g,hc⟩)
      exact (mul_le_of_le_one_right (mul_nonneg (d_nonneg hy g) (p_nonneg hy g))
        (e_le_one hy t g)).trans (mul_le_mul_of_nonneg_left hp' (d_nonneg hy g))
  have hu : (∑ g, d x g*p x g*(ind (g ∈ S.1)*e x t g)) ≤ M x t :=
    sum_le_sum fun g _ => mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (e_nonneg hy t g) (ind_le_one _))
      (mul_nonneg (d_nonneg hy g) (p_nonneg hy g))
  unfold T at hb
  linarith only [hg,hb,mul_le_mul_of_nonneg_left hu H.ε0,mul_nonneg H.δ0 (M_nonneg hy t)]

section scale
variable [NeZero L] [NeZero h] (H : Hyp s L h m a ε δ F) (hx : HybANE ε δ (game a F) x)
include H hx

lemma Q_le : ∑ i, q x i ≤ 1 := by
  have := sum_qd hx.1; have := sum_nonneg fun i (_ : i ∈ univ) => d_nonneg hx.1 i; linarith

lemma op_le (i : Fin L) : o x i * p x i ≤ W2 a F x / 8 := by
  have := guard H hx i; linarith

lemma D2_inl_le' (i : Fin L) (c : Fin h) :
    D2 a F x (Sum.inl (i, c)) ≤ o x i * a + W2 a F x / 8 := by
  have := D2_inl_le H hx.1 i c; have := op_le H hx i; nlinarith

lemma P2_le : P2 a F x ≤ (∑ i, q x i) * W2 a F x + 8 * M x s := by
  unfold P2
  rw [sum_A2]
  refine add_le_add ?_ (le_of_eq ?_)
  · unfold q; rw [sum_mul]
    exact sum_le_sum fun i _ => by
      rw [sum_mul]; exact sum_le_sum fun c _ =>
        mul_le_mul_of_nonneg_left (le_W2 _) ((hx.1 (some none)).1 _)
  · unfold M d; rw [mul_sum]
    exact sum_congr rfl fun g _ => by simp only [D2, e_s]; ring

lemma P1_le : P1 a F x ≤ a + W2 a F x / 8 := by
  have hy := hx.1
  have h1 : P1 a F x ≤ ∑ i, (p x i * a + (W2 a F x / 8) * q x i) := by
    unfold P1; rw [sum_A1]
    refine sum_le_sum fun i _ => ?_
    calc ∑ c, x none (i, c) * D1 a F x (i, c).1 (i, c).2
        ≤ ∑ c, x none (i, c) * (o x i * (a + q x i)) :=
          sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (D1_le H hy i c) ((hy none).1 _)
      _ = p x i * o x i * (a + q x i) := by
          unfold p; rw [sum_mul, sum_mul]; exact sum_congr rfl fun _ _ => by ring
      _ ≤ p x i * a + (W2 a F x / 8) * q x i := by
          have h1 := mul_le_mul_of_nonneg_right (op_le H hx i) (q_nonneg hy i)
          have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (o_le_one hy i)
            (p_nonneg hy i)) H.a0.le
          nlinarith
  rw [sum_add_distrib, ← sum_mul, sum_p hy, one_mul, ← mul_sum] at h1
  have hW := W2_ge H hx
  have := Q_le H hx
  nlinarith [H.a0]

/-- The budget of `Monitor.lean`, derived from the game. -/
theorem budget : ∃ i₀ : Fin L, (∀ i, p x i ≤ p x i₀) ∧
    Monitor.Budget (ε + δ) ((ε + δ) ^ s) a (p x i₀) (q x i₀) (o x i₀) (∑ i, q x i) (M x s)
      (V1 a F x) (W2 a F x) := by
  have hy := hx.1
  obtain ⟨i₀, hi₀⟩ := exists_max (p x)
  have hρ1 : ε + δ ≤ 1 := by linarith [H.ρ1]
  have hW := W2_ge H hx
  have hV := V1_ge H hx
  refine ⟨i₀, hi₀, ?_⟩
  exact {
    ρ0 := H.ρ0.le
    ρ1 := H.ρ1
    r0 := pow_nonneg H.ρ0.le _
    r1 := pow_le_of_le_one H.ρ0.le hρ1 (by have := H.s1; omega)
    r2 := H.r2
    a0 := H.a0
    p0 := p_nonneg hy i₀
    q0 := q_nonneg hy i₀
    Q1 := Q_le H hx
    first := hV
    second := hW
    guardCap := guard H hx i₀
    firstLoss := by
      have hl := lossV H hx
      rw [sum_A1] at hl
      refine le_trans ?_ (le_trans (single_le_sum (fun i _ => sum_nonneg fun c _ =>
        mul_nonneg ((hy none).1 (i, c)) (sub_nonneg.mpr (le_V1 (i, c))))
        (mem_univ i₀)) hl)
      unfold p; rw [sum_mul]
      exact sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
        (by have := D1_le H hy i₀ c; simp only; linarith) ((hy none).1 _)
    regularLoss := by
      have := loss_labels H hx univ (U := a + W2 a F x / 8) fun i _ c => by
        have := D2_inl_le' H hx i c; have := o_le_one hy i
        nlinarith [H.a0]
      linarith
    labelLoss := by
      have := loss_labels H hx {i₀} (U := o x i₀ * a + W2 a F x / 8) fun i hi c => by
        rw [mem_singleton.mp hi]; exact D2_inl_le' H hx i₀ c
      rw [sum_singleton] at this; linarith
    secondTotal := (P2_ge H hx).trans (P2_le H hx)
    monitor := by
      have := missed H hx hi₀
      rw [← show (∑ i, d x i) = 1 - ∑ i, q x i by linarith [sum_qd hy]]
      linarith only [this,H.δa]
    firstTotal := (P1_ge H hx).trans (P1_le H hx) }

end scale

lemma Z12 : Z1 (F := F) x + Z2 (F := F) x = ∑ i, o x i * p x i * q x i := by
  unfold Z1 Z2 p q
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (f := fun c' c => x (some none) (Sum.inl (i, c')) * x none (i, c) * (1 - F c c')),
    ← mul_add, ← sum_add_distrib, mul_assoc, sum_mul_sum]
  congr 1
  exact sum_congr rfl fun c _ => by rw [← sum_add_distrib]; exact sum_congr rfl fun c' _ => by ring

/-- Normalizing a nonnegative vector keeps its support. -/
lemma small_norm {u : Fin h → ℝ} {t : ℝ} (ht : 0 < t) {k : ℕ} :
    Small k (fun c => u c / t) ↔ Small k u := by
  unfold Small
  refine exists_congr fun S => and_congr_right fun _ => forall_congr' fun c => ?_
  rw [div_pos_iff_of_pos_right ht]

section local_game
variable [NeZero L] [NeZero h] {Hm : Fin h → Fin h → ℝ} {k : ℕ} {b : ℝ}

omit [NeZero L] [NeZero h] in
lemma supp_one (y : Mixed (Act s L h m)) :
    suppSize (y none) = ∑ i : Fin L, suppSize (fun c => y none (i, c)) := by
  unfold suppSize
  simp only [Finset.card_filter]
  exact Fintype.sum_prod_type _

omit [NeZero L] [NeZero h] in
lemma supp_two (y : Mixed (Act s L h m)) :
    ∑ i : Fin L, suppSize (fun c => y (some none) (Sum.inl (i, c))) ≤ suppSize (y (some none)) := by
  unfold suppSize
  simp only [Finset.card_filter]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  exact Nat.le_add_right _ _

open Binary

omit [NeZero L] in
/-- A best reply to an unnormalized local vector. The statement includes
zero vectors, so missing labels can be kept in the copy deviations. -/
lemma local_hard (hHm : HardSkew Hm k b) (hF : F = fun c c' => (1 + Hm c c') / 2)
    {u : Fin h → ℝ} (hu : ∀ c, 0 ≤ u c) :
    ∃ c, (1 + bonus k b u) * (∑ j, u j) / 2 ≤ ∑ j, u j * F c j := by
  let t := ∑ j, u j
  have ht0 : 0 ≤ t := sum_nonneg fun c _ => hu c
  have hm : ∃ c, bonus k b u * t ≤ ∑ j, u j * Hm c j := by
    rcases ht0.eq_or_lt with ht|ht
    · have hz (c : Fin h) : u c = 0 := le_antisymm
        ((single_le_sum (f := u) (fun j _ => hu j) (mem_univ c)).trans ht.ge) (hu c)
      exact ⟨0, by simp only [← ht,hz,mul_zero,zero_mul,sum_const_zero,le_refl]⟩
    let v := fun j => u j / t
    have hv : v ∈ distSet _ := ⟨fun j => div_nonneg (hu _) ht.le, by
      simp only [v,← sum_div]; exact div_self ht.ne'⟩
    obtain ⟨i,hi⟩ : ∃ i, bonus k b u ≤ avg v (Hm i) := by
      rcases bonus_cases k b u with h|⟨h,hs⟩
      · rw [h]; exact neutral hHm hv
      · rw [h]
        obtain ⟨i,hi⟩ := hHm.beat v hv ((small_norm ht).mpr hs)
        exact ⟨i,hi.le⟩
    simp only [avg,v,div_mul_eq_mul_div,← sum_div] at hi
    exact ⟨i,(le_div_iff₀ ht).mp hi⟩
  obtain ⟨i,hi⟩ := hm
  refine ⟨i,?_⟩
  rw [hF]
  simp only [← mul_div_assoc, mul_add, mul_one, ← sum_div, sum_add_distrib]
  unfold t at hi
  linarith only [hi]

omit [NeZero L] [NeZero h] in
/-- Payoff from copying the opponent's label weights, without normalizing. -/
lemma copy (o x z : Fin L → ℝ) {V : ℝ} (hx : ∀ i, 0 ≤ x i)
    (hd : ∀ i, o i * (a + (1 + z i) * x i / 2) ≤ V) :
    a * (∑ i, o i * x i) + ((∑ i, o i * (x i)^2) + (∑ i, o i * z i * (x i)^2))/2 ≤
      (∑ i, x i) * V := by
  rw [mul_sum, ← sum_add_distrib, sum_div, ← sum_add_distrib, sum_mul]
  exact sum_le_sum fun i _ => by linarith only [mul_le_mul_of_nonneg_left (hd i) (hx i)]

variable (H : Hyp s L h m a ε δ F) (hx : HybANE ε δ (game a F) x)
include H hx

lemma guard_mass : 8 * M x s ≤ (1-∑ i, q x i) * W2 a F x := by
  rw [← show (∑ i, d x i) = 1 - ∑ i, q x i by linarith [sum_qd hx.1]]
  unfold M
  rw [mul_sum,sum_mul]
  exact sum_le_sum fun i _ => by
    rw [e_s]; linarith only [mul_le_mul_of_nonneg_left (guard H hx i) (d_nonneg hx.1 i)]

lemma base_moments :
    0 ≤ Z1 (F := F) x ∧ 0 ≤ Z2 (F := F) x ∧
    Z1 (F := F) x + Z2 (F := F) x ≤ W2 a F x/8 ∧
    (∑ i, o x i * (p x i)^2) ≤ W2 a F x/8 ∧
    2*(Z1 (F := F) x + Z2 (F := F) x) ≤
      (∑ i, o x i * (p x i)^2) + ∑ i, o x i * (q x i)^2 := by
  have hy := hx.1
  have hW : 0 ≤ W2 a F x := by linarith [W2_ge H hx,H.a0]
  have hcap (u : Fin L → ℝ) (hu : ∀ i, 0 ≤ u i) (hu1 : ∑ i, u i ≤ 1) :
      ∑ i, o x i*p x i*u i ≤ W2 a F x/8 := by
    refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (op_le H hx i) (hu i)) ?_
    rw [← mul_sum]
    exact mul_le_of_le_one_right (by positivity) hu1
  refine ⟨sum_nonneg fun i _ => mul_nonneg (o_nonneg hy i) (sum_nonneg fun c _ =>
      sum_nonneg fun c' _ => mul_nonneg (mul_nonneg ((hy none).1 _) ((hy (some none)).1 _)) (H.F0 c c')),
    sum_nonneg fun i _ => mul_nonneg (o_nonneg hy i) (sum_nonneg fun c' _ =>
      sum_nonneg fun c _ => mul_nonneg (mul_nonneg ((hy (some none)).1 _) ((hy none).1 _))
        (sub_nonneg.mpr (H.F1 c c'))),?_,?_,?_⟩
  · rw [Z12]; exact hcap _ (q_nonneg hy) (Q_le H hx)
  · simpa only [sq,mul_assoc] using hcap _ (p_nonneg hy) (sum_p hy).le
  · rw [Z12,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun i _ => by linarith only [mul_nonneg (o_nonneg hy i) (sq_nonneg (p x i-q x i))]

/-- Both supports are large. The sets of labels contributing to the two
counts need not coincide. -/
theorem monitor_support (hHm : HardSkew Hm k b)
    (hF : F = fun c c' => (1 + Hm c c') / 2) (hb : b = 4096*(ε+δ)) :
    (L : ℝ) * ((k:ℝ)+1) ≤ 2048 * suppSize (x none) ∧
    (L : ℝ) * ((k:ℝ)+1) ≤ 2048 * suppSize (x (some none)) := by
  have hy := hx.1
  have hb0 : 0 < b := by linarith only [hb,H.ρ0]
  let u := fun (i : Fin L) (c : Fin h) => x none (i,c)
  let v := fun (i : Fin L) (c : Fin h) => x (some none) (Sum.inl (i,c))
  let zp := fun i => bonus k b (u i)
  let zq := fun i => bonus k b (v i)
  have hp0 (i) := bonus_nonneg k hb0.le (u i)
  have hq0 (i) := bonus_nonneg k hb0.le (v i)
  have hdV (i : Fin L) : o x i * (a + (1 + zq i) * q x i / 2) ≤ V1 a F x := by
    obtain ⟨c,hc⟩ := local_hard hHm hF (u := v i) fun c => (hy (some none)).1 _
    exact (mul_le_mul_of_nonneg_left (add_le_add_right hc a)
      (o_nonneg hy i)).trans (le_V1 (i,c))
  have hdW (i : Fin L) : o x i * (a + (1 + zp i) * p x i / 2) ≤ W2 a F x := by
    have hF' : (fun c c' => 1-F c' c) = fun c c' => (1+Hm c c')/2 := by
      funext c c'
      rw [hF,hHm.skew c c']; ring
    obtain ⟨c,hc⟩ := local_hard hHm hF' (u := u i) fun c => (hy none).1 _
    exact (mul_le_mul_of_nonneg_left (add_le_add_right hc a)
      (o_nonneg hy i)).trans (le_W2 (Sum.inl (i,c)))
  obtain ⟨i₀,-,hbud⟩ := budget H hx
  obtain ⟨hv,hw,-⟩ := Monitor.scale hbud
  obtain ⟨hZ₁,hZ₂,hZ,hX,hXY⟩ := base_moments H hx
  have hP := P1_ge H hx
  have hR := P2_ge H hx
  rw [P1_eq] at hP
  rw [P2_eq] at hR
  have hg := guard_mass H hx
  have hcopy := copy _ _ _ (p_nonneg hy) hdW
  rw [sum_p hy,one_mul] at hcopy
  have hQ0 : 0 ≤ ∑ i, q x i := sum_nonneg fun i _ => q_nonneg hy i
  have hcopy' := add_le_add (mul_le_mul_of_nonneg_left hcopy hQ0) hg
  rw [show (∑ i, q x i)*W2 a F x+(1-∑ i, q x i)*W2 a F x = W2 a F x by ring] at hcopy'
  obtain ⟨hmp,hmq,hBp,hBq⟩ := Monitor.moment hbud hZ₁ hZ₂ hZ hX hXY hg hP hR
    (copy _ _ _ (q_nonneg hy) hdV) hcopy'
    (sum_nonneg fun i _ => mul_nonneg (mul_nonneg (o_nonneg hy i) (hp0 i)) (sq_nonneg _))
    (sum_nonneg fun i _ => mul_nonneg (mul_nonneg (o_nonneg hy i) (hq0 i)) (sq_nonneg _))
  rw [← hb] at hBp hBq
  have hcp (i : Fin L) : o x i * p x i ≤ 3/20*a := by linarith only [op_le H hx i, hw]
  have hcq (i : Fin L) : o x i * q x i ≤ 12/5*a := by
    linarith only [hdV i,hv, mul_nonneg (o_nonneg hy i) H.a0.le,
      mul_nonneg (mul_nonneg (o_nonneg hy i) (show 0 ≤ zq i from hq0 i)) (q_nonneg hy i)]
  have hs (g : Fin L → Fin h → ℝ) (i : Fin L) (hi : suppSize (g i) ≤ k) :
      bonus k b (g i) = b := by simp [bonus,small_iff.mpr hi]
  have h1 := Monitor.many_labels (p x) (o x) zp (fun i => suppSize (u i)) hb0 H.a0 H.aL
    (o_nonneg hy) (o_le_one hy) hp0 (hs u) (by norm_num) hcp hmp (by norm_num) hBp
  have h2 := Monitor.many_labels (q x) (o x) zq (fun i => suppSize (v i)) hb0 H.a0 H.aL
    (o_nonneg hy) (o_le_one hy) hq0 (hs v) (by norm_num) hcq hmq (by norm_num) hBq
  rw [supp_one, Nat.cast_sum]
  refine ⟨h1,h2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))⟩
  rw [← Nat.cast_sum]; exact_mod_cast supp_two x

end local_game

lemma game_mem {a : ℝ} {F : Fin h → Fin h → ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1)
    (hF0 : ∀ c c', 0 ≤ F c c') (hF1 : ∀ c c', F c c' ≤ 1) (i : Role s) (σ : Pure (Act s L h m)) :
    0 ≤ game a F i σ ∧ game a F i σ ≤ 1 := by
  have hi0 := fun P [Decidable P] => ind_nonneg P
  have hi1 := fun P [Decidable P] => ind_le_one P
  rcases i with _ | _ | r
  · show 0 ≤ U1 a F _ _ _ / 8 ∧ U1 a F _ _ _ / 8 ≤ 1
    unfold U1
    have hl : 0 ≤ loc1 F (σ none).1 (σ none).2 (σ (some none)) ∧
        loc1 F (σ none).1 (σ none).2 (σ (some none)) ≤ 1 := by
      rcases σ (some none) with b | g
      · simp only [loc1]
        exact ⟨mul_nonneg (hi0 _) (hF0 _ _), by
          have := hi1 (b.1 = (σ none).1); have := hF1 (σ none).2 b.2; have := hi0 (b.1 = (σ none).1)
          nlinarith [hF0 (σ none).2 b.2]⟩
      · simp [loc1]
    constructor
    · exact div_nonneg (mul_nonneg (hi0 _) (by linarith [hl.1])) (by norm_num)
    · rw [div_le_one (by norm_num)]
      have := hi1 (Opn (fun r => σ (some (some r))) (σ none).1)
      have := hi0 (Opn (fun r => σ (some (some r))) (σ none).1)
      nlinarith [hl.2]
  · show 0 ≤ U2 a F _ _ _ / 8 ∧ U2 a F _ _ _ / 8 ≤ 1
    rcases hσ : σ (some none) with b | g
    · simp only [U2]
      have h1 := hF0 (σ none).2 b.2
      have h2 := hF1 (σ none).2 b.2
      have := hi0 ((σ none).1 = b.1); have := hi1 ((σ none).1 = b.1)
      have hk : 0 ≤ ind ((σ none).1 = b.1) * (1 - F (σ none).2 b.2) ∧
          ind ((σ none).1 = b.1) * (1 - F (σ none).2 b.2) ≤ 1 :=
        ⟨mul_nonneg (hi0 _) (by linarith), by nlinarith⟩
      have := hi0 (Opn (fun r => σ (some (some r))) b.1)
      have := hi1 (Opn (fun r => σ (some (some r))) b.1)
      constructor
      · exact div_nonneg (mul_nonneg (hi0 _) (by linarith [hk.1])) (by norm_num)
      · rw [div_le_one (by norm_num)]; nlinarith [hk.2]
    · simp only [U2]
      have := hi0 (g = (σ none).1); have := hi1 (g = (σ none).1)
      have := hi0 (Opn (fun r => σ (some (some r))) g)
      have := hi1 (Opn (fun r => σ (some (some r))) g)
      constructor
      · positivity
      · rw [div_le_one (by norm_num)]; nlinarith
  · show 0 ≤ UM r _ _ _ ∧ UM r _ _ _ ≤ 1
    rcases σ (some none) with b | g
    · simp [UM]
    · simp only [UM]
      have := hi0 (g = (σ none).1); have := hi1 (g = (σ none).1)
      have := hi0 (g ∈ (σ (some (some r))).1); have := hi1 (g ∈ (σ (some (some r))).1)
      have := hi0 (Miss (fun r => σ (some (some r))) r.val g)
      have := hi1 (Miss (fun r => σ (some (some r))) r.val g)
      constructor
      · positivity
      · have h1 : ind (g = (σ none).1) * ind (g ∈ (σ (some (some r))).1) ≤ 1 := by nlinarith
        have h2 : 0 ≤ ind (g = (σ none).1) * ind (g ∈ (σ (some (some r))).1) := by positivity
        nlinarith

lemma card_one : Fintype.card (Act s L h m none) = L * h := by
  show Fintype.card (Fin L × Fin h) = _; simp
lemma card_two : Fintype.card (Act s L h m (some none)) = L * h + L := by
  show Fintype.card ((Fin L × Fin h) ⊕ Fin L) = _; simp
lemma card_mon (r : Fin s) : Fintype.card (Act s L h m (some (some r))) ≤ 2 ^ L := by
  show Fintype.card {S : Finset (Fin L) // S.card ≤ m r} ≤ _
  calc Fintype.card {S : Finset (Fin L) // S.card ≤ m r} ≤ Fintype.card (Finset (Fin L)) :=
        Fintype.card_subtype_le _
    _ = 2 ^ L := by simp

/-- Geometric capacities. The last monitor has at most L/6 slots.
Some earlier monitors may have no slots. -/
def slots (s L : ℕ) (r : Fin s) : ℕ :=
  ⌊1 / (3*(128 / (L:ℝ))/64 * 4^(s-(r.val+1)))⌋₊

lemma total_capacity (s : ℕ) {a : ℝ} (ha : 0 < a) :
    (∑ r : Fin s, 1 / (3*a/64 * 4^(s-(r.val+1)))) ≤ 32/a := by
  induction s with
  | zero => simp; positivity
  | succ s ih =>
    rw [Fin.sum_univ_castSucc]
    have h : ∀ r : Fin s, 1 / (3*a/64 * 4^(s+1-((Fin.castSucc r).val+1))) =
        (1 / (3*a/64 * 4^(s-(r.val+1)))) / 4 := by
      intro r
      rw [Fin.val_castSucc, show s+1-(r.val+1) = s-(r.val+1)+1 by omega, pow_succ]
      field_simp
    simp_rw [h]
    rw [← sum_div,Fin.val_last,Nat.sub_self,pow_zero,mul_one]
    have ht : 1/(3*a/64) ≤ 24/a := by field_simp; norm_num
    linarith only [ih,ht,show 32 / a / 4 + 24/a = 32/a by ring]

lemma sum_slots (s L : ℕ) (hL : (0:ℝ) < L) :
    4 * (∑ r, (slots s L r : ℝ)) ≤ L := by
  have hh : (∑ r, (slots s L r : ℝ)) ≤ 32 / (128/(L:ℝ)) :=
    (sum_le_sum fun r _ => Nat.floor_le (by positivity)).trans
      (total_capacity s (show 0 < 128/(L:ℝ) by positivity))
  rw [show 32 / (128/(L:ℝ)) = L/4 by field_simp; ring] at hh
  linarith

/-- Uniform structural bound for every number of monitors. -/
theorem monitor_lower {s L h : ℕ} {ε δ : ℝ} (hs : 1 ≤ s) (hh : 0 < h)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hρ : 0 < ε + δ) (hρC : ε + δ < 1 / 4096)
    (hLC : (128:ℝ) ≤ L) (hLρ : (L : ℝ) * (ε + δ) ^ (s + 1) ≤ 1)
    (hδL : δ * L ≤ ε + δ) :
    ∃ (a : ℝ) (F : Fin h → Fin h → ℝ),
      (∀ i σ, 0 ≤ game (s := s) (L := L) (m := slots s L) a F i σ ∧
        game (s := s) (L := L) (m := slots s L) a F i σ ≤ 1) ∧
      ∀ x : Mixed (Act s L h (slots s L)), HybANE ε δ (game a F) x →
        (L : ℝ) * Scaling.threshold h (4096 * (ε + δ)) ≤ 2048 * suppSize (x none) ∧
        (L : ℝ) * Scaling.threshold h (4096 * (ε + δ)) ≤ 2048 * suppSize (x (some none)) := by
  have hL0 : (0 : ℝ) < L := by linarith
  have hL1 : 0 < L := by exact_mod_cast hL0
  have : NeZero L := ⟨by omega⟩
  have : NeZero h := ⟨by omega⟩
  set b := 4096 * (ε + δ) with hbdef
  have hb0 : 0 < b := by linarith
  have hb1 : b < 1 := by linarith
  have hth0 : 0 ≤ Scaling.threshold h b := by
    unfold Scaling.threshold
    have : 0 ≤ Real.log (1 + h * b ^ 2) := Real.log_nonneg (by
      have : (0 : ℝ) ≤ h * b ^ 2 := by positivity
      linarith)
    positivity
  obtain ⟨Hm, hHm⟩ := hard_skew (Fin h) (k := ⌊Scaling.threshold h b⌋₊) hb0 hb1
    (by rw [Fintype.card_fin]; exact Nat.floor_le hth0)
  set F : Fin h → Fin h → ℝ := fun c c' => (1 + Hm c c') / 2 with hFdef
  have hHb : ∀ c c', -1 ≤ Hm c c' ∧ Hm c c' ≤ 1 := fun c c' => by
    by_cases hcc : c = c'
    · subst hcc; rw [hHm.diag]; norm_num
    · rcases hHm.off c c' hcc with h1 | h1 <;> rw [h1] <;> norm_num
  set a := 128 / (L:ℝ) with hadef
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := by rw [hadef, div_le_one hL0]; exact hLC
  have haL : a * L = 128 := div_mul_cancel₀ _ hL0.ne'
  have hH : Hyp s L h (slots s L) a ε δ F := {
    s1 := hs
    L1 := hL1
    h1 := hh
    cap := fun _ => le_rfl
    sm := sum_slots s L hL0
    aL := haL
    a0 := ha0
    a1 := ha1
    F0 := fun c c' => by simp only [hFdef]; linarith [hHb c c']
    F1 := fun c c' => by simp only [hFdef]; linarith [hHb c c']
    ε0 := hε
    δ0 := hδ
    ρ0 := hρ
    ρ1 := hρC.le
    r2 := by rw [← pow_succ]; apply le_of_mul_le_mul_left _ hL0; linarith only [hLρ,haL]
    δa := by
      apply le_of_mul_le_mul_right _ hL0
      rw [mul_assoc (ε+δ),haL]; linarith only [hδL] }
  refine ⟨a,F,game_mem ha0.le ha1 hH.F0 hH.F1, fun x hx => ?_⟩
  obtain ⟨h1,h2⟩ := monitor_support hH hx hHm rfl rfl
  have ht := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (Scaling.threshold h b)).le hL0.le
  exact ⟨ht.trans h1,ht.trans h2⟩

end Lemmata.RelativeNash.MonitorGame

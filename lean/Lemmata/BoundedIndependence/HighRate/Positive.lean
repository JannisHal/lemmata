module

public import Lemmata.BoundedIndependence.HighRate.Cutoff
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! Minimum-cost bases with two positive integer costs, `1` and `1 + t` (Theorem D.1(2) and its
analogue in Theorem D.2). A formulation is exact on bases for every cost function `1 + t·1_W`
and, for each feasible point, some basis has cost at most `α` times the value of the point. For
the factor `α` we take the integer `t = ⌊4(α - 1)⌋ + 1`, which depends on `α` alone. -/
noncomputable section
open Finset
open FixedHost FixedHost.Rank FixedHost.Rank.SplitMatroid FixedHost.Rank.Local
open scoped Classical
open Real (exp log)
set_option linter.unusedSectionVars false
namespace HighRate

section Models
variable {E P : Type} [DecidableEq E] [AddCommGroup P] [Module ℝ P]

/-- Formulations of minimum-cost bases for the costs `1 + t·1_W`, `W ⊆ E`, at factor `α`. -/
structure PosModel (M : Matroid E) (ok : P → Prop) (α t : ℝ) where
  point : Finset E → P
  price : Finset E → Form P
  feasible : ∀ B : Finset E, M.IsBase B → ok (point B)
  exact_on : ∀ W B : Finset E, M.IsBase B →
    (price W).atPt (point B) = (B.card : ℝ) + t * (W ∩ B).card
  guarantee : ∀ W p, ok p → ∃ B : Finset E, M.IsBase B ∧
    (B.card : ℝ) + t * (W ∩ B).card ≤ α * (price W).atPt p

structure PosLP (M : Matroid E) (P R : Type) [AddCommGroup P] [Module ℝ P] (α t : ℝ) where
  H : R → Form P
  data : PosModel M (Feasible H) α t

structure PosSDP (M : Matroid E) (P R : Type) [AddCommGroup P] [Module ℝ P] (α t : ℝ) where
  pencil : PSD.Pencil P R
  data : PosModel M pencil.ok α t

/-- An affine rescaling `s·g - c` of a form. -/
def affine (s c : ℝ) (g : Form P) : Form P where
  lin := s • g.lin
  offset := s * g.offset - c

lemma affine_at (s c : ℝ) (g : Form P) (p : P) : (affine s c g).atPt p = s * g.atPt p - c := by
  simp only [affine, Form.atPt, LinearMap.smul_apply, smul_eq_mul]; ring

/-- The normalized objective for a center of a rank-`m` matroid: costs `1 + t` outside it. -/
def posObjective (m : ℕ) (t β : ℝ) (g : Form P) : Form P :=
  affine ((m : ℝ) * t)⁻¹ (β + 1/t) g

end Models

section Bounds
variable {F E P R : Type} [_root_.Field F] [Fintype F] [DecidableEq E] [Fintype E]
  [AddCommGroup P] [Module ℝ P] {K L Q h : ℕ}
variable {v : Fin K ≃ F} {k d : ℕ} {e : Fin K × Fin L × Fin Q ↪ E}
  {U : F → (Fin L → Fin Q)} {σ : Cube (Fin h) ≃ F} (hA : Admissible K h k d U)
  {α β t : ℝ}

lemma pos_column (hm : 0 < K * L) (ht : 0 < t) {ok : P → Prop}
    (D : PosModel (matroid v (e := e) (σ := σ) hA) ok α t) (x y : rs v k) :
    (posObjective (K * L) t β (D.price (center v (e := e) (U := U) (σ := σ) x)ᶜ)).atPt
      (D.point (column v (e := e) (U := U) (σ := σ) y)) =
        slack v (k := k) (U := U) (σ := σ) β x y := by
  have hB := column_isBase v (e := e) (σ := σ) hA y
  obtain ⟨hcard, -⟩ := (isBase v hA (column v (e := e) (U := U) (σ := σ) y)).mp hB
  rw [posObjective, affine_at, D.exact_on _ _ hB, outside_count, hcard, slack, igap_eq U σ e hm,
    rowWord_eq, colWord_eq, center, column]
  have hm' : (0:ℝ) < (K * L : ℕ) := by exact_mod_cast hm
  rw [inter_comm]
  field_simp
  ring

lemma pos_valid (hm : 0 < K * L) (ht : 0 < t) {ok : P → Prop}
    (D : PosModel (matroid v (e := e) (σ := σ) hA) ok α t) (hα : 0 < α)
    (hc : α * ((K * L : ℕ) + t * (β * (K * L : ℕ))) ≤ (K * L : ℕ) + t * d)
    (x : rs v k) (p : P) (hp : ok p) :
    0 ≤ (posObjective (K * L) t β
      (D.price (center v (e := e) (U := U) (σ := σ) x)ᶜ)).atPt p := by
  obtain ⟨B, hB, hv⟩ := D.guarantee (center v (e := e) (U := U) (σ := σ) x)ᶜ p hp
  obtain ⟨hcard, hcap⟩ := (isBase v hA B).mp hB
  have hh := hcap x
  rw [outside_count, hcard] at hv
  have hd : (d:ℝ) ≤ (K * L : ℕ) - (B ∩ center v (e := e) (U := U) (σ := σ) x).card := by
    have : (B ∩ center v (e := e) (U := U) (σ := σ) x).card + d ≤ K * L := by
      have := hA.room
      have h2 : (K - k) * (L - h) ≤ K * L := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
      omega
    have : ((B ∩ center v (e := e) (U := U) (σ := σ) x).card : ℝ) + d ≤ (K * L : ℕ) := by
      exact_mod_cast this
    linarith
  have hm' : (0:ℝ) < (K * L : ℕ) := by exact_mod_cast hm
  set g := (D.price (center v (e := e) (U := U) (σ := σ) x)ᶜ).atPt p with hg
  -- α g ≥ m + t d ≥ α (m + t β m)
  have h1 : (K * L : ℕ) + t * d ≤ α * g := by
    have : t * d ≤ t * ((K * L : ℕ) - (B ∩ center v (e := e) (U := U) (σ := σ) x).card) :=
      mul_le_mul_of_nonneg_left hd ht.le
    linarith
  have h2 : (K * L : ℕ) + t * (β * (K * L : ℕ)) ≤ g := by
    have := hc.trans h1
    exact le_of_mul_le_mul_left this hα
  rw [posObjective, affine_at, sub_nonneg]
  rw [← hg]
  have hpos : (0:ℝ) < ((K * L : ℕ) : ℝ) * t := by positivity
  rw [inv_mul_eq_div, le_div_iff₀ hpos]
  have e1 : (β + 1/t) * (((K * L : ℕ) : ℝ) * t) = (K * L : ℕ) + t * (β * (K * L : ℕ)) := by
    field_simp; ring
  linarith

def posLinear (hm : 0 < K * L) (ht : 0 < t) (hα : 0 < α)
    (hc : α * ((K * L : ℕ) + t * (β * (K * L : ℕ))) ≤ (K * L : ℕ) + t * d)
    (D : PosLP (matroid v (e := e) (σ := σ) hA) P R α t) :
    AffineLP (slack v (k := k) (U := U) (σ := σ) β) P R where
  H := D.H
  point y := D.data.point (column v (e := e) (U := U) (σ := σ) y)
  objective x := posObjective (K * L) t β
    (D.data.price (center v (e := e) (U := U) (σ := σ) x)ᶜ)
  feasible _ := D.data.feasible _ (column_isBase v hA _)
  exact_on := pos_column hA hm ht D.data
  valid := pos_valid hA hm ht D.data hα hc

def posPSD (hm : 0 < K * L) (ht : 0 < t) (hα : 0 < α)
    (hc : α * ((K * L : ℕ) + t * (β * (K * L : ℕ))) ≤ (K * L : ℕ) + t * d)
    (D : PosSDP (matroid v (e := e) (σ := σ) hA) P R α t) :
    PSD.AffineSDP (slack v (k := k) (U := U) (σ := σ) β) P R where
  pencil := D.pencil
  point y := D.data.point (column v (e := e) (U := U) (σ := σ) y)
  objective x := posObjective (K * L) t β
    (D.data.price (center v (e := e) (U := U) (σ := σ) x)ᶜ)
  feasible _ := D.data.feasible _ (column_isBase v hA _)
  exact_on := pos_column hA hm ht D.data
  valid := pos_valid hA hm ht D.data hα hc

variable [Fintype R]

/-- **Finite lower bound, minimum cost with two positive costs.** -/
theorem pos_finite (hm : 0 < K * L) {s : ℕ} (hs : 2 * s ≤ k) (hhs : h ≤ s) (ht : 0 < t)
    (hα : 0 < α) (hc : α * ((K * L : ℕ) + t * (β * (K * L : ℕ))) ≤ (K * L : ℕ) + t * d)
    {u δ : ℝ} (hb : 0 ≤ β) (hu : 0 < u) (hg : 0 + h*u + δ ≤ β) :
    (PosLP (matroid v (e := e) (σ := σ) hA) P R α t →
      δ * exp (speed u * s) ≤ 54 * (Fintype.card R + 1 : ℝ)^2) ∧
    (PosSDP (matroid v (e := e) (σ := σ) hA) P R α t →
      δ * exp (speed u * s) ≤ 54 * (Fintype.card R + 1 : ℝ)^2) := by
  have hw : Witness (rowWord (σ := σ) v (k := k)) (colWord (σ := σ) v (k := k))
      (slack v (k := k) (U := U) (σ := σ) β) s u δ := test_witness hm hb hu hhs hg
  have hφ := row_uniform (σ := σ) v hs
  have hψ := col_uniform (σ := σ) v hs
  have : Nonempty (rs v k) := ⟨0⟩
  constructor
  · intro D
    exact (hw.lp hφ hψ le_rfl hu (posLinear hA hm ht hα hc D)).trans
      (by nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card R)])
  · intro D
    exact hw.sdp hφ hψ le_rfl hu (posPSD hA hm ht hα hc D)

end Bounds

namespace Family
open FixedHost.Rank.SplitMatroid.Power

/-- Size bounds for minimum cost with the costs `1` and `1 + t` at factor `α`. -/
def PosBounds {N : ℕ} (α t c : ℝ) (M : Matroid (Fin N)) : Prop :=
  ∀ (P R : Type) [AddCommGroup P] [Module ℝ P] [Fintype R],
    (PosLP M P R α t → exp (c * N) ≤ Fintype.card R) ∧
    (PosSDP M P R α t → exp (c * N) ≤ Fintype.card R)

lemma posBounds_mono {N : ℕ} {M : Matroid (Fin N)} {α t c c' : ℝ} (h : PosBounds α t c M)
    (hc : c' ≤ c) : PosBounds α t c' M := by
  intro P R _ _ _
  obtain ⟨hL, hS⟩ := h P R
  have hm : exp (c' * N) ≤ exp (c * N) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg N))
  exact ⟨fun D => hm.trans (hL D), fun D => hm.trans (hS D)⟩

/-- **Positive costs at one level.** -/
theorem pos_bounds {a n N : ℕ} (ha : 2 ≤ a) (C : Choice a n) (hN : grid a n ≤ N) {α t β₀ : ℝ}
    (hα : 1 ≤ α)
    (ht : 0 < t) (hβ₀ : 0 < β₀) (hβ : α * (1 + t * β₀) ≤ 1 + t / 4)
    (hq : 1/(a : ℝ) + 1/(rank a n : ℝ) ≤ 1/4) (hh : bits n ≤ half a n)
    (hX : 4 * log (432 / β₀) ≤ expo β₀ a n) :
    PosBounds α t (expo β₀ a n / (4 * N)) (mat ha C N hN) := by
  intro P R _ _ _
  have hm := rank_pos ha n
  have hmr : (0:ℝ) < rank a n := by exact_mod_cast hm
  have hNpos : 0 < N := lt_of_lt_of_le (grid_pos ha n) hN
  have hdm := deficiency_ratio ha n
  have hquarter : (1:ℝ)/4 ≤ (deficiency a n : ℝ) / rank a n := by linarith
  have hc : α * ((rank a n : ℕ) + t * (β₀ * (rank a n : ℕ))) ≤ (rank a n : ℕ) + t * deficiency a n := by
    have h1 : (rank a n : ℝ) / 4 ≤ deficiency a n := by
      rw [le_div_iff₀ hmr] at hquarter; linarith
    calc α * ((rank a n : ℕ) + t * (β₀ * (rank a n : ℕ)))
        = α * (1 + t * β₀) * (rank a n : ℝ) := by ring
      _ ≤ (1 + t / 4) * (rank a n : ℝ) := mul_le_mul_of_nonneg_right hβ hmr.le
      _ = (rank a n : ℝ) + t * ((rank a n : ℝ) / 4) := by ring
      _ ≤ (rank a n : ℕ) + t * deficiency a n := by
          have := mul_le_mul_of_nonneg_left h1 ht.le; linarith
  set u : ℝ := β₀ / (2 * bits n) with hu
  have hbits : (0:ℝ) < bits n := by positivity
  have hup : 0 < u := by rw [hu]; positivity
  have hβ₀1 : β₀ ≤ 1 := by
    by_contra hcon
    push Not at hcon
    have h1 : 1 + t * β₀ ≤ α * (1 + t * β₀) := le_mul_of_one_le_left (by positivity) hα
    have h2 : t < t * β₀ := lt_mul_of_one_lt_right ht hcon
    linarith
  have hu1 : u ≤ 1 := by
    rw [hu, div_le_one (by positivity)]
    have : (1:ℝ) ≤ bits n := by simp
    linarith
  have hg : 0 + (bits n : ℝ) * u + β₀/2 ≤ β₀ := by
    rw [hu]; field_simp; linarith
  have hfin := pos_finite (P := P) (R := R) (v := C.nodes) (e := embed a n N hN) (σ := C.serial)
    (admissible ha C) hm (s := half a n)
    (by show 2 * (degree a n / 2) ≤ degree a n; have := Nat.div_mul_le_self (degree a n) 2; omega)
    hh ht (by linarith) hc hβ₀.le hup hg
  have hspeed : Rank.rate * u^(3/2:ℝ) ≤ speed u := speed_bound hup hu1
  have hexpo : expo β₀ a n ≤ speed u * half a n := by
    unfold expo
    rw [← hu]
    exact mul_le_mul_of_nonneg_right hspeed (Nat.cast_nonneg _)
  have hXpos : 0 < expo β₀ a n := by
    have h1 : 0 < half a n := by
      have : 1 ≤ bits n := by simp
      omega
    unfold expo; have := Rank.rate_pos; positivity
  have key : ∀ s : ℕ, β₀/2 * exp (speed u * half a n) ≤ 54 * ((s:ℝ) + 1)^2 →
      exp (expo β₀ a n / (4 * N) * N) ≤ s := by
    intro s hs
    have hNr : (0:ℝ) < N := by exact_mod_cast hNpos
    have e1 : expo β₀ a n / (4 * N) * N = expo β₀ a n / 4 := by field_simp
    rw [e1]
    have hlog : 4 * log (216 / (β₀/2)) ≤ expo β₀ a n := by
      have : 216 / (β₀/2) = 432 / β₀ := by field_simp; ring
      rw [this]; exact hX
    have hs' : β₀/2 * exp (expo β₀ a n) ≤ 54 * ((s:ℝ) + 1)^2 :=
      le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexpo) (by positivity)) hs
    exact absorb (by positivity) le_rfl hXpos hlog (Nat.cast_nonneg _) hs'
  exact ⟨fun D => key _ (hfin.1 D), fun D => key _ (hfin.2 D)⟩

/-- **Assembly, positive costs.** -/
theorem assemble_pos (A : ℕ → ℕ) (hA : ∀ n, 2 ≤ A n) (C : ∀ n, Choice (A n) n) {α t β₀ : ℝ}
    (hα : 1 ≤ α) (ht : 0 < t)
    (hβ₀ : 0 < β₀) (hβ : α * (1 + t * β₀) ≤ 1 + t / 4)
    (hsucc : ∀ n, grid (A (n + 1)) (n + 1) ≤ 256 * nodeCount n * A n ^ 2 * bits n)
    {n₀ : ℕ} (hcond : ∀ n ≥ n₀, 8 * A n ≤ nodeCount n ∧ bits n ≤ half (A n) n ∧
      1/(A n : ℝ) + 1/(rank (A n) n : ℝ) ≤ 1/4 ∧ 4 * log (432 / β₀) ≤ expo β₀ (A n) n)
    {N : ℕ} (hN : grid (A n₀) n₀ ≤ N) (hN0 : grid (A 0) 0 ≤ N) :
    PosBounds α t (Rank.rate * (β₀/2)^(3/2:ℝ) /
      (4096 * (A (level A N) : ℝ)^3 * (bits (level A N) : ℝ)^(5/2:ℝ))) (family A hA C N) := by
  set n := level A N with hn
  have hfit := level_fits A hA hN0
  have hge : n₀ ≤ n := level_ge A hA hN
  obtain ⟨hK, hh, hq, hX⟩ := hcond n hge
  have ha := hA n
  rw [family_eq A hA C hfit]
  have H := pos_bounds ha (C n) hfit hα ht hβ₀ hβ hq hh hX
  refine posBounds_mono H ?_
  have hNpos : 0 < N := lt_of_lt_of_le (grid_pos ha n) hfit
  have hNle : N ≤ 256 * nodeCount n * A n ^ 2 * bits n := (lt_next A hA N).le.trans (hsucc n)
  exact expo_rate ha hβ₀.le n N hK hNpos hNle

/-- The integer cost increment used at factor `α`. -/
def posStep (α : ℝ) : ℕ := ⌊4 * (α - 1)⌋₊ + 1

/-- The margin at factor `α` with the increment `posStep α`. -/
def posMargin (α : ℝ) : ℝ := (1 + (posStep α : ℝ) / 4 - α) / (α * posStep α)

lemma posStep_pos (α : ℝ) : (0:ℝ) < posStep α := by unfold posStep; positivity

lemma posMargin_pos {α : ℝ} (hα : 1 ≤ α) : 0 < posMargin α := by
  unfold posMargin
  have h1 : 4 * (α - 1) < (posStep α : ℝ) := by
    unfold posStep; push_cast; exact Nat.lt_floor_add_one _
  have := posStep_pos α
  apply div_pos _ (by positivity)
  linarith

lemma posMargin_spec {α : ℝ} (hα : 1 ≤ α) :
    α * (1 + (posStep α : ℝ) * posMargin α) ≤ 1 + (posStep α : ℝ) / 4 := by
  unfold posMargin
  have := posStep_pos α
  have hαp : 0 < α := by linarith
  apply le_of_eq
  field_simp
  ring

/-- **Theorem D.1(2), positive costs**: minimum-cost bases for the costs `1` and
`1 + posStep α` at factor `α` need size `exp(c N / ((log N)^{5/2} (log log N)^3))`. -/
theorem explicit_pos {α : ℝ} (hα : 1 ≤ α) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (C : ∀ n, Choice (ratio n) n), ∀ N ≥ N₀,
      PosBounds α (posStep α) (c / nearLog N) (explicitMatroid C N) := by
  have hβ₀ := posMargin_pos hα
  obtain ⟨n₁, h₁⟩ := ratio_cond (γ := 1/4) (by norm_num)
  obtain ⟨n₂, h₂⟩ := expo_cond ratio ratio_ge hβ₀ (4 * log (432 / posMargin α)) (n₁ := 1)
    (fun n hn => ratio_le_bits n hn)
  set n₀ := max (max n₁ n₂) 9 with hn₀
  have hcond : ∀ n ≥ n₀, 8 * ratio n ≤ nodeCount n ∧ bits n ≤ half (ratio n) n ∧
      1/(ratio n : ℝ) + 1/(rank (ratio n) n : ℝ) ≤ 1/4 ∧
      4 * log (432 / posMargin α) ≤ expo (posMargin α) (ratio n) n := by
    intro n hn
    have hn9 : 9 ≤ n := le_trans (le_max_right _ _) hn
    obtain ⟨hK, hh⟩ := shape_cond ratio ratio_ge hn9 (ratio_le_bits n (by omega))
    exact ⟨hK, hh, h₁ n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn),
      h₂ n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)⟩
  have hr := Rank.rate_pos
  set c₁ := Rank.rate * (posMargin α / 2)^(3/2:ℝ) with hc₁
  have hc₁p : 0 < c₁ := by rw [hc₁]; positivity
  refine ⟨c₁ / (4096 * 384), div_pos hc₁p (by norm_num),
    max (max (grid (ratio n₀) n₀) (grid (ratio 0) 0)) 16, fun C N hN => ?_⟩
  have hNa : grid (ratio n₀) n₀ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNb : grid (ratio 0) 0 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNc : 16 ≤ N := le_trans (le_max_right _ _) hN
  have H := assemble_pos ratio ratio_ge C hα (posStep_pos α) hβ₀ (posMargin_spec hα) grid_succ_le
    hcond hNa hNb
  refine posBounds_mono H ?_
  have hconv := explicit_conversion hNc hNb
  have hpos : 0 < (ratio (level ratio N) : ℝ)^3 * (bits (level ratio N) : ℝ)^(5/2:ℝ) := by
    have : (0:ℝ) < ratio (level ratio N) := by exact_mod_cast (show 0 < ratio (level ratio N) by
      have := ratio_ge (level ratio N); omega)
    positivity
  have hnl := nearLog_pos N (loglog_ge hNc)
  rw [div_div, div_le_div_iff₀ (by positivity) (by rw [mul_assoc]; exact mul_pos (by norm_num) hpos)]
  nlinarith

/-- **Theorem D.2 (explicit part), positive costs.** -/
theorem cutoff_pos (b : ℝ) {α : ℝ} (hα : 1 ≤ α) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (C : ∀ n, Choice (cutoffRatio b) n), ∀ N ≥ N₀,
      PosBounds α (posStep α) (c / (log N)^(5/2:ℝ)) (cutoffMatroid b C N) := by
  have hβ₀ := posMargin_pos hα
  set a := cutoffRatio b with ha
  have ha8 : 8 ≤ a := cutoffRatio_ge b
  obtain ⟨n₁, h₁⟩ := fixed_cond (cutoffRatio_quarter b) (by omega)
  obtain ⟨n₂, h₂⟩ := expo_cond (fun _ => a) (cutoff_two b) hβ₀ (4 * log (432 / posMargin α))
    (n₁ := a) (fun n hn => by unfold bits; omega)
  set n₀ := max (max n₁ n₂) (max 9 a) with hn₀
  have hcond : ∀ n ≥ n₀, 8 * a ≤ nodeCount n ∧ bits n ≤ half a n ∧
      1/(a : ℝ) + 1/(rank a n : ℝ) ≤ 1/4 ∧
      4 * log (432 / posMargin α) ≤ expo (posMargin α) a n := by
    intro n hn
    have hn9 : 9 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hna : a ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    obtain ⟨hK, hh⟩ := shape_cond (fun _ => a) (cutoff_two b) hn9 (by unfold bits; omega)
    exact ⟨hK, hh, h₁ n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn),
      h₂ n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)⟩
  have hr := Rank.rate_pos
  set c₁ := Rank.rate * (posMargin α / 2)^(3/2:ℝ) with hc₁
  have hc₁p : 0 < c₁ := by rw [hc₁]; positivity
  have har : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  refine ⟨c₁ / (4096 * (6 * (a:ℝ)^3)), div_pos hc₁p (by positivity),
    max (max (grid a n₀) (grid a 0)) 16, fun C N hN => ?_⟩
  have hNa : grid a n₀ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNb : grid a 0 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNc : 16 ≤ N := le_trans (le_max_right _ _) hN
  have H := assemble_pos (fun _ => a) (cutoff_two b) C hα (posStep_pos α) hβ₀ (posMargin_spec hα)
    (fun n => grid_succ_le_fixed a n) hcond hNa hNb
  refine posBounds_mono H ?_
  have hconv := cutoff_conversion b hNb
  have hpos : 0 < (a : ℝ)^3 * (bits (level (fun _ => a) N) : ℝ)^(5/2:ℝ) := by positivity
  have hl := logpow_pos hNc
  rw [div_div, div_le_div_iff₀ (by positivity) (by rw [mul_assoc]; exact mul_pos (by norm_num) hpos)]
  nlinarith

end Family
end HighRate

module
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-! Appendix B, equations (J), (block), (growth), (N). Volumes here are
positive real numbers. A block ends before the change of center or scale. -/
@[expose] public section
noncomputable section
namespace Lemmata.LogarithmicLinearOracleComplexity
open Real

structure Parameters where
  d : ℕ
  β : ℝ
  dim : 0 < d
  depth : 0 < β
  half : β ≤ 1/2
  /-- Allow a primal-dual gap of α/4 in the archive test only. -/
  relaxed : Bool := false

namespace Parameters
variable (p : Parameters)
def α := p.β / (2 * (p.d : ℝ)^2)
def b := -log (1-p.β)
def c := -log (1-p.β/2)
def k := 1 + p.d / p.β
def divisor : ℝ := if p.relaxed then 8 else 4
def threshold := if p.relaxed then 3*p.α/4 else p.α
theorem divisorBounds : 4 ≤ p.divisor ∧ p.divisor ≤ 8 := by
  unfold divisor
  split <;> norm_num

theorem divisorPos : 0 < p.divisor := lt_of_lt_of_le (by norm_num) p.divisorBounds.1

theorem weaker {m : ℝ} (h : p.α ≤ m) (ha : 0 ≤ p.α) : p.threshold ≤ m := by
  unfold threshold
  split <;> linarith

def overhead := 1 + (p.d : ℝ) / p.b * log (p.divisor/p.α)

theorem constants : 0 < p.α ∧ p.α ≤ 1 ∧ 0 < p.b ∧ 0 < p.c ∧ 0 < p.k := by
  have hd : (1:ℝ) ≤ p.d := by exact_mod_cast p.dim
  have hb := p.depth
  have hu := p.half
  unfold α b c k
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by nlinarith),
    neg_pos.mpr (log_neg (by linarith) (by linarith)),
    neg_pos.mpr (log_neg (by linarith) (by linarith)), by positivity⟩

/-- Either no call, or the volumes of P up to the last call. Only calls
strictly before the last are required to contract P. -/
structure Block (V W : ℝ) (n : ℕ) : Prop where
  positive : 0 < W
  shrink : W ≤ V
  calls : n = 0 ∨ ∃ P : ℕ → ℝ, P 0 ≤ V ∧
    (∀ i, i+1 < n → P (i+1) ≤ (1-p.β)*P i) ∧ (p.α/p.divisor)^p.d * W ≤ P (n-1)

variable {p} {V W : ℝ} {n : ℕ}

theorem Block.cost (h : p.Block V W n) :
    (n:ℝ) ≤ p.overhead + (log V - log W)/p.b := by
  have hw := h.positive
  have hv := hw.trans_le h.shrink
  obtain ⟨ha, ha', hb, _, _⟩ := p.constants
  have hβ : 0 < 1-p.β := by linarith [p.half]
  have hdiv := p.divisorPos
  have hd := p.divisorBounds.1
  have hel : (n-1:ℝ)*p.b ≤ p.d * log (p.divisor/p.α) + log V - log W := by
    rcases n with _|m
    · have hlog := log_nonneg (show 1 ≤ p.divisor/p.α from (le_div_iff₀ ha).mpr (by linarith))
      push_cast
      linarith [log_le_log hw h.shrink, mul_nonneg (Nat.cast_nonneg (α := ℝ) p.d) hlog]
    · obtain ⟨P,hP,hstep,hlast⟩ := h.calls.resolve_left (Nat.succ_ne_zero m)
      have iter (j : ℕ) (hj : j ≤ m) : P j ≤ (1-p.β)^j * V := by
        induction j with
        | zero => simpa using hP
        | succ j ih =>
          rw [pow_succ', mul_assoc]
          exact (hstep j (by omega)).trans
            (mul_le_mul_of_nonneg_left (ih (by omega)) hβ.le)
      have hlog := log_le_log (by positivity) (hlast.trans (iter m le_rfl))
      rw [log_mul (by positivity) hw.ne', log_pow, log_div ha.ne' hdiv.ne',
        log_mul (by positivity) hv.ne', log_pow] at hlog
      rw [log_div hdiv.ne' ha.ne']
      unfold b
      push_cast
      linarith
  unfold overhead
  field_simp
  linarith

/-- A trace of whole blocks. X and Y are initial and final primal volumes.
V and W are the corresponding relaxed volumes. J, H, N count cuts,
halvings and LMO calls, respectively. -/
inductive Trace (p : Parameters) : ℝ → ℝ → ℝ → ℝ → ℕ → ℕ → ℕ → Prop
  | last {X V W n} (hx : 0 < X) (block : p.Block V W n) : Trace p X V X W 0 0 n
  | cut {X V X' U V' Y W n J H N} (hx : 0 < X) (block : p.Block V U n)
      (shrink : X' ≤ (1-p.β/2)*X) (growth : V' ≤ p.k^p.d * U)
      (tail : Trace p X' V' Y W J H N) : Trace p X V Y W (J+1) H (n+N)
  | halve {X V U V' Y W n J H N} (block : p.Block V U n)
      (growth : V' ≤ 2^p.d * U)
      (tail : Trace p X V' Y W J H N) : Trace p X V Y W J (H+1) (n+N)

variable {X Y : ℝ} {J H N : ℕ}

theorem Trace.telescope (h : p.Trace X V Y W J H N) :
    0 < X ∧ 0 < V ∧ 0 < Y ∧ 0 < W ∧
    J*p.c ≤ log X - log Y ∧
    (N:ℝ) ≤ (1+J+H : ℝ)*p.overhead +
      (log V - log W + p.d*(J*log p.k + H*log 2))/p.b := by
  obtain ⟨_,_,hb,_,hk⟩ := p.constants
  have jump {U V' k : ℝ} (hu : 0 < U) (hv : 0 < V') (h₁ : 0 < k)
      (hg : V' ≤ k^p.d * U) :
      log V' / p.b ≤ (p.d * log k + log U)/p.b := by
    have hl := log_le_log hv hg
    rw [log_mul (by positivity) hu.ne', log_pow] at hl
    exact div_le_div_of_nonneg_right hl hb.le
  induction h with
  | last hx block =>
    refine ⟨hx, block.positive.trans_le block.shrink, hx, block.positive, ?_, ?_⟩
    · simp
    · simpa using block.cost
  | cut hx block shrink growth _ ih =>
    obtain ⟨hx',hv',hy,hw,hj,hn⟩ := ih
    refine ⟨hx, block.positive.trans_le block.shrink, hy, hw, ?_, ?_⟩
    · have hlog := log_le_log hx' shrink
      rw [log_mul (by linarith [p.half]) hx.ne'] at hlog
      unfold c at *
      push_cast
      linarith
    · push_cast
      linear_combination hn + block.cost + jump block.positive hv' hk growth
  | halve block growth _ ih =>
    obtain ⟨hx,hv',hy,hw,hj,hn⟩ := ih
    refine ⟨hx, block.positive.trans_le block.shrink, hy, hw, hj, ?_⟩
    push_cast
    linear_combination hn + block.cost + jump block.positive hv' (by norm_num) growth

def cutLimit (p : Parameters) (D r : ℝ) :=
  p.d * log (4*D*√p.d/(p.α*r)) / p.c

def lmoLimit (p : Parameters) (j h : ℝ) :=
  (1+j+h)*p.overhead + p.d/p.b * (log (4*√p.d) + j*log p.k + h*log 2)

/-- The two volume ratios follow from enclosing and surviving balls.
The scale argument is independent of both volumes. -/
theorem Trace.bounds (h : p.Trace X V Y W J H N) {D r : ℝ} (hr : 0 < r)
    (primal : X/Y ≤ (4*D*√p.d/(p.α*r))^p.d)
    (dual : V/W ≤ (4*√p.d)^p.d) (scale : r ≤ D/2^H) :
    (J:ℝ) ≤ p.cutLimit D r ∧ (H:ℝ) ≤ log (D/r)/log 2 ∧
    (N:ℝ) ≤ p.lmoLimit J H := by
  obtain ⟨hx,hv,hy,hw,hj,hn⟩ := h.telescope
  obtain ⟨_,_,hb,hc,_⟩ := p.constants
  have h₁ := log_le_log (div_pos hx hy) primal
  have h₂ := log_le_log (div_pos hv hw) dual
  rw [log_div hx.ne' hy.ne', log_pow] at h₁
  rw [log_div hv.ne' hw.ne', log_pow] at h₂
  refine ⟨(le_div_iff₀ hc).mpr (hj.trans h₁), ?_, ?_⟩
  · have hs : (2:ℝ)^H ≤ D/r := by
      rw [le_div_iff₀ hr, mul_comm]
      exact (le_div_iff₀ (by positivity)).mp scale
    have hl := log_le_log (by positivity) hs
    rw [log_pow] at hl
    exact (le_div_iff₀ (log_pos (by norm_num))).mpr hl
  · refine hn.trans (add_le_add le_rfl ?_)
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) hb.le
end Parameters
end Lemmata.LogarithmicLinearOracleComplexity

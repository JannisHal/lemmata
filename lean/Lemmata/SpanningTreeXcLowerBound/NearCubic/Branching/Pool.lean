module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Branching.Local

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
Budget for pruning, including all stored alternatives and the shared choice
of the comparison pool. All rank bounds here refer to counts of products.
-/
namespace BranchingScale
open Real BranchingPrune
noncomputable section

def target (n : ℕ) (L : ℝ) := (n:ℝ)^3/L^17
def limit (n : ℕ) (L : ℝ) := (n:ℝ)^2/L^10
def delta (n : ℕ) (L : ℝ) := ⌊limit n L⌋₊
def removals (n : ℕ) (L : ℝ) := ⌈(n:ℝ)/L^2⌉₊
def labelsMax (L : ℝ) := (K L + 1)*K L

variable {n s k r h : ℕ} {L l : ℝ}

namespace Scale
variable (c : Scale n s k L l)
include c

lemma limit_pos : 0 < limit n L := by
  have := c.Lp
  have := c.np
  unfold limit
  positivity

lemma delta_le : (delta n L : ℝ) ≤ limit n L := Nat.floor_le c.limit_pos.le

lemma removals_le : (removals n L:ℝ) ≤ 2*n/L^2 := by
  have hL := c.Lp
  have hp := c.np
  have h : L^2 ≤ n := by simpa using c.dom (x := 1) (by norm_num) (by decide : 2 ≤ 19)
  unfold removals
  refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
  field_simp
  linarith

lemma few : 4*(removals n L:ℝ) ≤ n := by
  have hL := c.Lp
  have hp := c.np
  have h : 8 ≤ L^2 := by nlinarith [c.Lbig]
  refine le_trans (mul_le_mul_of_nonneg_left c.removals_le (by norm_num : (0:ℝ) ≤ 4)) ?_
  field_simp
  linarith

lemma stable : 2*(removals n L:ℝ)*((3*k-2:ℕ):ℝ) ≤ (n:ℝ)/2 := by
  have hL := c.Lp
  have hp := c.np
  have hu : ((3*k-2:ℕ):ℝ) ≤ L :=
    le_trans (by exact_mod_cast (show 3*k-2 ≤ 3*k+1 by omega)) c.core
  have hm := c.removals_le
  calc
    _ ≤ 2*(2*n/L^2)*L := by gcongr
    _ ≤ _ := by field_simp; linarith [c.Lbig]

lemma labels_le : (labelsMax L:ℝ) ≤ L^5 := by
  have hu := c.K_le
  have hv : (K L:ℝ) ≤ 130*L^2 := by linarith
  unfold labelsMax
  push_cast
  calc
    _ ≤ 130*L^2*(130*L^2) := by gcongr
    _ ≤ _ := by
      have ha : (16900:ℝ) ≤ L := by linarith [c.Lbig]
      linarith [mul_le_mul_of_nonneg_right ha (by positivity : (0:ℝ) ≤ L^4)]

lemma very_small : ((3*k-2:ℕ):ℝ) * 10^12 ≤ L := by
  have hu := mul_le_mul_of_nonneg_left (by linarith [c.big] : 6*10^12 ≤ l)
    (Nat.cast_nonneg (α := ℝ) (3*k-2))
  linarith [c.subcore]

lemma local_risk :
    2*(((3*k-2:ℕ):ℝ)*epsilon n L) + ((n:ℝ)+1)*failure n ≤ L^5/(1000*n) := by
  have hp := c.np
  have hL := c.Lp
  have he : 2*(((3*k-2:ℕ):ℝ)*epsilon n L) ≤ L^5/(2000*n) := by
    unfold epsilon
    field_simp
    linarith [c.very_small,Nat.cast_nonneg (α := ℝ) (3*k-2)]
  have hf : ((n:ℝ)+1)*failure n ≤ L^5/(2000*n) := by
    have hu : (4000:ℝ) ≤ (n:ℝ)^10 :=
      le_trans (by linarith [c.nbig] : (4000:ℝ) ≤ n)
        (by
          have h1 : (1:ℝ) ≤ n := by linarith [c.nbig]
          simpa using pow_le_pow_right₀ h1 (by decide : 1 ≤ 10))
    have hv : (4000:ℝ)*n ≤ L^5*(n:ℝ)^11 := calc
      _ ≤ (n:ℝ)^10*n := by gcongr
      _ = (n:ℝ)^11 := by ring
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ c.L1)
    unfold failure
    field_simp
    linarith [c.nbig]
  have hu := add_le_add he hf
  refine hu.trans ?_
  field_simp
  linarith

variable (hr : (r:ℝ) ≤ target n L)
include hr

lemma rank_le : (r:ℝ) ≤ (n:ℝ)^3 :=
  hr.trans (div_le_self (by positivity) (one_le_pow₀ c.L1))

lemma cap_real : (r:ℝ)*labelsMax L ≤ (n:ℝ)^3/L^12 := by
  have hp := c.Lp
  calc
    _ ≤ target n L * L^5 := mul_le_mul hr c.labels_le (by positivity)
      ((Nat.cast_nonneg _).trans hr)
    _ = _ := by unfold target; field_simp

lemma cap : r*labelsMax L ≤ removals n L * (delta n L + 1) := by
  have hp := c.Lp
  have hm : (n:ℝ)/L^2 ≤ (removals n L:ℝ) := Nat.le_ceil _
  have hd : limit n L ≤ (delta n L:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have h : (r:ℝ)*labelsMax L ≤ (removals n L:ℝ)*((delta n L:ℝ)+1) := by
    calc
      _ ≤ (n:ℝ)^3 / L^12 := c.cap_real hr
      _ = (n:ℝ)/L^2 * limit n L := by unfold limit; field_simp
      _ ≤ _ := mul_le_mul hm hd c.limit_pos.le (by positivity)
  exact_mod_cast h

lemma rare : (r:ℝ)*(((K L:ℝ)+1)*
    (2*(((3*k-2:ℕ):ℝ)*epsilon n L)+((n:ℝ)+1)*failure n)) ≤ limit n L := by
  have hp := c.Lp
  have hn := c.np
  have hu := c.K_le
  have hv := c.local_risk
  have ht := (Nat.cast_nonneg _).trans hr
  have hx : 0 ≤ 2*(((3*k-2:ℕ):ℝ)*epsilon n L) + ((n:ℝ)+1)*failure n := by
    unfold epsilon failure
    positivity
  calc
    _ ≤ target n L * ((130*L^2)*(L^5/(1000*n))) := by gcongr
    _ ≤ _ := by unfold target limit; field_simp; norm_num

lemma small : (r:ℝ)*(n*(((n:ℝ)+1)*gamma n)) ≤ tiny n / 2 := by
  have hn := c.np
  have hr' := c.rank_le hr
  unfold gamma tiny
  calc
    _ ≤ (n:ℝ)^3 * (n*(((n:ℝ)+1)*(1/(n:ℝ)^14))) := by gcongr
    _ ≤ _ := by
      field_simp
      nlinarith [c.nbig]

variable (hh : 3*n ≤ 4*h) (hu : h ≤ n)
include hh hu

def poolParameters : Parameters n h r s (3*k-2) (2*s) where
  K := K L
  Δ := delta n L
  M := removals n L
  γ := gamma n
  β := failure n
  ε := epsilon n L
  ν := tiny n
  Λ := limit n L
  cap := c.cap hr
  stable := by
    have hs := c.stable
    have hb : 3*(n:ℝ) ≤ 4*h := by exact_mod_cast hh
    exact_mod_cast (by linarith : 2*(removals n L:ℝ)*((3*k-2:ℕ):ℝ) ≤ h)
  poolSize := by
    have hm : 4*removals n L ≤ n := by exact_mod_cast c.few
    have hs : 16*(2*s) ≤ n := by exact_mod_cast c.bmax
    omega
  a_lt := by have := c.fits; omega
  s_le := by omega
  γpos := by have := c.np; unfold gamma; positivity
  βnn := by unfold failure; positivity
  εnn := by unfold epsilon; positivity
  νpos := by have := c.np; unfold tiny; positivity
  Λpos := c.limit_pos
  small := c.small hr
  rare := c.rare hr
  each := by
    intro g hg hmg
    have hm : 4*removals n L ≤ n := by exact_mod_cast c.few
    have hgn : n ≤ 2*g := by omega
    exact c.localParameters (by exact_mod_cast hgn) (hg.trans hu)

end Scale
end
end BranchingScale

end Lemmata.SpanningTreeXcLowerBound

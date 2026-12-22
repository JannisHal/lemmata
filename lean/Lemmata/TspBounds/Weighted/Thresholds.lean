module

public import Lemmata.TspBounds.Weighted.Locality
public import Lemmata.TspBounds.Common.Project
public import Lemmata.TspBounds.Common.LocalLower

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! Explicit cost thresholds after padding. The normalizer covers every
selected cost on every input, and the sum of the individual oscillations. -/
noncomputable section
namespace TspWeighted
open Finset TspCount TspCount.Road
open FixedHost.Rank.Local (Budget)
variable {k n q K : ℕ} {w : Wiring (k+1) n}

def scaleCost (n : ℕ) : ℝ := 200000000000*n
def β : ℝ := 1314000400/200000000000
def γ : ℝ := 1314000300/200000000000
def cutoff : ℕ := 1000000000

lemma strict : γ < β := by norm_num [γ,β]

lemma four (hk : k+1 = blocks) (y : Clean w)
    (hs : small (label w) K ≤ allowance (6*blocks) K)
    (hl : (K:ℝ) * allowance (6*blocks) K ≤ n) (ha : cutoff ≤ K) (hn : K ≤ n) :
    (#(classes y):ℝ) ≤ 4*n := by
  have hh := cycle_bound y (K := K) (by rw [name_card]; omega)
  have he : (k:ℝ)+1 = 1000000 := by exact_mod_cast hk
  have hu : (1000000000:ℝ) ≤ K := by exact_mod_cast ha
  have ht := (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg K)).trans hl
  have hp : (0:ℝ) < K := by linarith
  apply le_of_mul_le_mul_left _ hp
  rw [he] at hh
  linarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg n)]

lemma card_scale (hk : k+1 = blocks) :
    (Fintype.card (City (k+1) n):ℝ) * radius = 162000000000*n := by
  rw [city_card,hk]
  push_cast
  norm_num [radius,blocks]
  ring

lemma bound_total {y : Clean w} {C : Tour (City (k+1) n)} (h : Selected y C)
    (t : Twists (k+1) n) :
    C.cost (dist w t) ≤ Fintype.card (City (k+1) n) * (radius:ℝ) := by
  refine (sum_le_sum (s := univ) (fun x _ => h.short t x)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul]

def padded (q : ℕ) (w : Wiring (k+1) n) (v : City (k+1) n) (t : Twists (k+1) n) :=
  Pad.extend (q := q) v (dist w t)

structure Scale (n K q : ℕ) : Prop where
  high : cutoff ≤ K
  many : K ≤ n
  sparse : (K:ℝ) * allowance (6*blocks) K ≤ n
  extra : q ≤ n

variable [NeZero n]

lemma padded_metric (hw : Connected w) (v : City (k+1) n) (t : Twists (k+1) n) :
    TspCount.Metric (padded q w v t) := Pad.metric _ (metric hw t)

lemma padded_no (hk : k+1 = blocks) (hw : Connected w) (v : City (k+1) n)
    {t : Twists (k+1) n} (ht : expensive w t) (C : Tour (Pad.More (City (k+1) n) q)) :
    1.022088 * (scaleCost n * β) ≤ C.cost (padded q w v t) := by
  obtain ⟨m,hm,hu⟩ := project_padding (routes hw t) v C
  have hh := walk_cost ht hm
  refine le_trans ?_ ((Nat.cast_le.mpr hh).trans hu)
  rw [hk]
  unfold scaleCost β blocks target
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) n]

lemma padded_yes (hk : k+1 = blocks) (hw : Connected w) (v : City (k+1) n)
    (hs : small (label w) K ≤ allowance (6*blocks) K) (a : Scale n K q)
    (y : Clean w) :
    ∃ T : Tour (Pad.More (City (k+1) n) q),
      Budget arity (scaleCost n) (fun t => T.cost (padded q w v t)) ∧
      (∀ t, T.cost (padded q w v t) ≤ scaleCost n) ∧
      T.cost (padded q w v (twist y.val)) ≤ scaleCost n * γ := by
  obtain ⟨C,h⟩ := select_tour hw y
  obtain ⟨T,ht⟩ := Pad.order q v C
  have hp (t) : T.cost (padded q w v t) = C.cost (dist w t) + 2*q := ht _ (metric hw t)
  have hq : (q:ℝ) ≤ n := by exact_mod_cast a.extra
  refine ⟨T,?_,?_,?_⟩
  · have hb := (tour_budget hw h).unit (a := 1) (b := -(2*(q:ℝ))) (by norm_num)
    simp only [one_mul,sub_neg_eq_add,card_scale hk] at hb
    simp only [hp]
    exact hb.mono (by unfold scaleCost; linarith [Nat.cast_nonneg (α := ℝ) n]) le_rfl (by positivity)
  · intro t
    rw [hp]
    have hb := bound_total h t
    rw [card_scale hk] at hb
    unfold scaleCost
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · rw [hp]
    have hc := four hk y hs a.sparse a.high a.many
    have hh := h.cost
    have hu : ((2*73*(9*(k+1)*n):ℕ):ℝ) = 1314000000*n := by
      rw [hk]; unfold blocks; push_cast; ring
    rw [hu] at hh
    unfold scaleCost γ
    linarith [Nat.cast_nonneg (α := ℝ) n]

end TspWeighted

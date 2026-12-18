module

public import Lemmata.BoundedIndependence.LPPCP.TSP.Xor
public import Lemmata.BoundedIndependence.LPPCP.TSP.Program

/-! A fixed-factor lower bound for symmetric (1,2)-TSP. This imports neither
the weighted reduction nor any PCP of proximity. The degree-27 specialization
uses the same host and coset-rank estimates as `LPPCP.single_coset`. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Filter Real
namespace LPPCP.TSP

/-- The objective on each assignment before shifting. -/
def violations {v m : ℕ} (A : System v m) (b : Cube m) (x y : Cube v) : ℝ :=
  wt (rhs A b (xor x y))

/-- Finite transfer, including padding. The shift is *not* subtracted from
simulated tour costs, only from the threshold to which LP validity is applied. -/
theorem transfer {n L N : ℕ} {A : System (3*n) (n*L)} {b : Cube (n*L)} {d : ℝ}
    (hA : Regular3Xor A L) (hd : Minimum A b d) (hn : 0 < n) (hL : 0 < L)
    (hN : (18+336*L)*n ≤ N) : Simulates (Fin N) (violations A b)
      (((18+336*L)*n:ℕ) + d/(2*L:ℝ)) := by
  obtain ⟨D⟩ := Xor.index_exists hL hA
  have hm := Nat.mul_pos hn hL
  have : Nonempty (City (Xor.Vertex (3*n) (n*L) L)) := Fintype.card_pos_iff.mp
    (by rw [Xor.city_card]; positivity)
  apply Simulates.enlarge (V := City (Xor.Vertex (3*n) (n*L) L)) _ (by rwa [Xor.city_card])
  refine ⟨fun x => Xor.distance D (rhs A b x),?_,?_⟩
  · intro x T; simpa only [Xor.city_card] using Xor.reverse D hm (hd.translate x) T
  · intro y
    obtain ⟨T,z,hT⟩ := Xor.forward D hm y
    exact ⟨T,z,fun x => by simpa only [violations,rhs,eval_xor,xor_assoc] using hT (rhs A b x)⟩

/-- A concrete bounded-degree source: `m=27n`, violation fraction at least 1/6,
normalized positive shift 1/27000. -/
theorem source27 : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∃ (A : System (3*n) (n*27)) (b : Cube (n*27)) (d : ℝ),
      Regular3Xor A 27 ∧ Minimum A b d ∧ 9*(n:ℝ)/2 ≤ d ∧
      RankLB (raw A b (n/1000)) (exp (c*((n*27:ℕ):ℝ)^(1/7:ℝ))) := by
  have hf := Host.fraction_pos 27
  obtain ⟨c,hc,hr⟩ := coset_power (a := 0) (show 0 < Host.fraction 27 / 54 by positivity)
    (show (0:ℝ) < 1/27000 by norm_num) le_rfl (by norm_num)
  refine ⟨c,hc,?_⟩
  have ht := Tendsto.const_mul_atTop hf (tendsto_natCast_atTop_atTop (R := ℝ))
  have hm : Tendsto (fun n : ℕ => n*27) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right n (by decide)) tendsto_id
  filter_upwards [ht.eventually (eventually_ge_atTop 2),hm.eventually hr,
    eventually_gt_atTop (0:ℕ)] with n h hn hp
  change 2 ≤ Host.fraction 27 * (n:ℝ) at h
  let t := ⌊Host.fraction 27 * n⌋₊
  have h₂ : 2 ≤ t := Nat.le_floor (by simpa using h)
  obtain ⟨A,hA,hdual⟩ := Host.regular_host (n := n) (L := 27) (by decide)
    (Nat.floor_le (by positivity)) h₂
  obtain ⟨b,d,hd,hd'⟩ := distant_coset (δ := 1/6) (by norm_num) (by norm_num) (by norm_num) A
  have hdist : 9*(n:ℝ)/2 ≤ d := by push_cast at hd'; linarith only [hd']
  refine ⟨A,b,d,hA,hd,hdist,raw_rank (by positivity) ?_⟩
  have hl : Host.fraction 27 / 54 * (n*27:ℕ) ≤ (t:ℝ) := by
    have hb : Host.fraction 27*n < (t:ℝ)+1 := Nat.lt_floor_add_one _
    push_cast; linarith only [h,hb]
  have he : (n:ℝ)/1000/(n*27:ℕ) = 1/27000 := by push_cast; field_simp; ring
  rw [he]
  simpa only [mul_zero,sub_zero] using hn b (η := 1/27000) hdual hl (by simp) (by norm_num)

/-- The numerical margin includes up to 9089 padded cities. -/
lemma margin {n N : ℕ} {α d : ℝ} (hn : 20000000 ≤ n) (hN : N < 9090*(n+1))
    (hd : 9*(n:ℝ)/2 ≤ d) (hα : α ≤ 1.000009) :
    α*((N:ℝ)+n/1000) ≤ (((18+336*27)*n:ℕ):ℝ) + d/(2*(27:ℕ):ℝ) := by
  have hn' : 20000000 ≤ (n:ℝ) := by exact_mod_cast hn
  have hN' : (N:ℝ) < 9090*(n+1:ℝ) := by exact_mod_cast hN
  apply (mul_le_mul_of_nonneg_right hα (show 0 ≤ (N:ℝ)+n/1000 by positivity)).trans
  push_cast; linarith only [hn',hN',hd]

/-- Every common LP for symmetric TSP even on (1,2) metrics, at any factor from
1 through 1.000009, needs exp(Ω(N^(1/7))) inequalities, for **all** sufficiently
large N. No external verifier or other unproved premise is used. -/
theorem metric_tsp : ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ α : ℝ,
    1 ≤ α → α ≤ 1.000009 → Needs N α (exp (c*(N:ℝ)^(1/7:ℝ))) := by
  obtain ⟨c,hc,hs⟩ := source27
  refine ⟨c/2/(18180:ℝ)^(1/7:ℝ),by positivity,?_⟩
  have ht : Tendsto (fun N : ℕ => N/9090) atTop atTop := by
    apply tendsto_atTop.2
    intro k; filter_upwards [eventually_ge_atTop (k*9090)] with N h
    exact (Nat.le_div_iff_mul_le (by decide)).mpr h
  have hm : Tendsto (fun N : ℕ => N/9090*27) atTop atTop :=
    tendsto_atTop_mono (fun N => Nat.le_mul_of_pos_right _ (by decide)) ht
  filter_upwards [ht.eventually hs,ht.eventually (eventually_ge_atTop 20000000),
    hm.eventually (absorb_one hc (show (0:ℝ) < 1/7 by norm_num))] with N hs hn hab
  let n := N/9090
  change 20000000 ≤ n at hn
  obtain ⟨A,b,d,hA,hd,hfar,hr⟩ := hs
  have hN : 9090*n ≤ N := by rw [mul_comm]; exact Nat.div_mul_le_self ..
  have hN' : N < 9090*(n+1) := Nat.lt_mul_div_succ _ (by decide)
  have sim := transfer hA hd (by change 0 < n; omega) (by decide) hN
  intro α hα hα' I J E _ _ _ P
  have hh := sim.lower (by linarith : 0 < α) (by rw [Fintype.card_fin]; exact margin hn hN' hfar hα')
    (s := (n:ℝ)/1000) hr P
  have hb : exp (c/2*((n*27:ℕ):ℝ)^(1/7:ℝ)) ≤ Fintype.card I := by linarith only [hab,hh]
  apply le_trans _ hb
  rw [exp_le_exp,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_assoc,mul_comm _ ((18180:ℝ)^(1/7:ℝ)),
    ← mul_rpow (by norm_num) (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact rpow_le_rpow (by positivity) (by exact_mod_cast (show N ≤ 18180*(n*27) by omega)) (by norm_num)
end LPPCP.TSP

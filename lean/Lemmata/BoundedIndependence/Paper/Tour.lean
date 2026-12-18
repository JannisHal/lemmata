module

public import Lemmata.BoundedIndependence.Paper.Exponent
public import Lemmata.BoundedIndependence.LPPCP.Applications.PCPTour
public import Mathlib

/-!
# Metric TSP via amplification (Theorem 9.1 of the companion paper)

The linear-size simulation of `LPPCP.Conflict` turns the amplified checks into `(1,2)`-TSP. Here
it is applied to the hosts of `Paper.shrinking_gap`, with exponent `41/44`.
-/

@[expose] public section

namespace Lemmata.BoundedIndependence
open Filter Topology Finset Real

namespace Paper
open LPPCP LPPCP.Conflict LPPCP.TSP

/-- **Theorem 9.1 of the companion paper, exponent `41/44`.** There are `α₀ > 1` and `κ > 0` such
that for all large `n`, with `m = L n` equations in the base instance, there is a number `N` of
cities, `m ≤ N ≤ B ((1+d) M (M+1)^t (K+1))` for the sample size `M` of the amplifier, for which
every common `α`-approximate linear program for symmetric `(1,2)`-TSP on `N` cities,
`1 ≤ α ≤ α₀`, has at least `exp(κ m^(41/44))` inequalities. -/
theorem pcp_tsp : ∃ (L K d t B : ℕ) (α₀ κ : ℝ), 0 < L ∧ 1 < α₀ ∧ 0 < κ ∧
    ∀ᶠ n : ℕ in atTop,
      let m := L*n
      let M := sampleSize m (1/16)
      ∃ N : ℕ, m ≤ N ∧ N ≤ B*((1+d)*M*(M+1)^t*(K+1)) ∧
        ∀ α : ℝ, 1 ≤ α → α ≤ α₀ → Needs N α (exp (κ*(m:ℝ)^(41/44:ℝ))) := by
  obtain ⟨B, k, _, hk, h⟩ := Host.linear_size
  obtain ⟨K, d, t, c, s, hc, hcs, hs, reduce⟩ :=
    amplify_linear (ρ := 1/2) (by norm_num) (by norm_num)
  have hv := hc.trans hcs
  let ρ := 1/(2*k:ℝ)*(1/2)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρ1 : ρ ≤ 1 := by
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    unfold ρ; rw [div_mul_eq_mul_div, div_le_one (by positivity)]; linarith
  obtain ⟨L, κ₀, S, D, hL, hκ₀, hgood, -⟩ :=
    FixedHost.Rank.linked_families (δ := 1/4) (by norm_num) (by norm_num)
  obtain ⟨c', hc', M₀, hnear⟩ := near_rank (a := 1/22) (ρ := ρ) (κ := κ₀) (by norm_num)
    (by norm_num) hρ hρ1 hκ₀
  refine ⟨L, K, d, t, B, factor B k (mix 1 d*s/(K+1:ℝ)), c'/2, hL, ?_, by positivity, ?_⟩
  · unfold factor; exact lt_add_of_pos_right _ (by positivity)
  have ht : Tendsto (fun n : ℕ => L*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hL) tendsto_id
  have habs := exponential_absorbs (by norm_num : (0:ℝ) < 41/44) hc'
    (by positivity : (0:ℝ) < 7+128/(1/16:ℝ)^4)
  norm_num only [show ((1:ℝ)-1/2)/8 = 1/16 by norm_num] at reduce
  filter_upwards [hgood, ht.eventually habs, ht.eventually (eventually_ge_atTop (max 1 M₀)),
    ht.eventually (near_bounds (a := 1/22) (δ := 1/4) (by norm_num) (by norm_num)
      (by norm_num))] with n hG habs hm hk'
  set m := L*n with hmdef
  have hm1 : 1 ≤ m := le_of_max_le_left hm
  have hm' : 0 < m := hm1
  set e := nearDistance (1/22) m with hedef
  have hle : e ≤ (D n).card := by
    have h1 : (e:ℝ) < (1/4)*m := hk'.2.2
    have h2 := hG.far
    have : (e:ℝ) < (D n).card := by linarith
    exact_mod_cast this.le
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hle
  have hdist := hG.nearest T hT
  rw [hTc] at hdist
  let A : System (3*n) m := S n
  let b : Cube m := FixedHost.Rank.word T
  have hmin : Minimum A b e := minimum_of_distance hdist
  let δ := (e:ℝ)/m
  have hmr : (0:ℝ) < m := by exact_mod_cast hm'
  have he : δ*m = e := div_mul_cancel₀ _ hmr.ne'
  have hδ' : δ ≤ 1 := by
    have : (e:ℝ) < (1/4)*m := hk'.2.2
    exact (div_le_one hmr).mpr (by linarith)
  have hsep (x y) : δ ≤ dist (rhs A b x) (eval A y) / m :=
    (le_div_iff₀ hmr).mpr (he.trans_le ((hmin.translate x).1 y))
  obtain ⟨Q⟩ := reduce _ A hm' (show 1 ≤ δ*m by rw [he]; exact hk'.1) hδ' hsep
  obtain ⟨d₀, hd₀, hu⟩ := hG.independent
  have : Nonempty (Fin m) := ⟨⟨0, hm'⟩⟩
  have hd' : κ₀ * Fintype.card (Fin m) ≤ (d₀:ℝ) := by rw [Fintype.card_fin]; exact hd₀
  have hr' : FixedHost.Rank.radiusAt (m:ℝ) (1/22) = e := by rw [hedef]; rfl
  have hη : ρ * (FixedHost.Rank.radiusAt (m:ℝ) (1/22) : ℝ) / m = 1/(2*k:ℝ) * (1/2 * δ) := by
    rw [hr']; simp only [ρ, δ]; ring
  have hrank : RankLB (slack (rhs A b) (eval A) (1/(2*k:ℝ) * (1/2 * δ)))
      (exp (c' * (m:ℝ)^(41/44:ℝ))) := by
    rintro r ⟨J, _, hJ, ⟨F⟩⟩
    have G : FixedHost.Rank.NNFactors (fun x y => FixedHost.Rank.gap
        (ρ * FixedHost.Rank.radiusAt (Fintype.card (Fin m)) (1/22) / Fintype.card (Fin m))
        (FixedHost.Rank.translate A b x) (FixedHost.Rank.evaluate A y)) J :=
      ⟨F.left, F.right, F.left_nn, F.right_nn, fun x y => by
        rw [← F.expand, slack_eq, Fintype.card_fin, hη]⟩
    have hsize : M₀ ≤ Fintype.card (Fin m) := by
      rw [Fintype.card_fin]; exact le_of_max_le_right hm
    have hb := hnear (Fin m) (Fin (3*n)) hsize A d₀ hd' hu b J G
    rw [Fintype.card_fin, show FixedHost.Rank.nearDegree (1/22) = 41/44 by
      norm_num [FixedHost.Rank.nearDegree]] at hb
    exact hb.trans (by exact_mod_cast hJ)
  have hM := sampleSize_pos hm' (by norm_num : (0:ℝ) < 1/16)
  obtain ⟨N, hl, hh, hα⟩ := amplified_tour (H := exp (c'/2*(m:ℝ)^(41/44:ℝ))) Q hM h hk hc hcs hs
    hrank (by linarith only [habs, cost_polynomial hm' (by norm_num : (0:ℝ) < 1/16) Q.B])
  exact ⟨N, (sample_lower hm').trans hl, hh, hα⟩

end Paper

end Lemmata.BoundedIndependence

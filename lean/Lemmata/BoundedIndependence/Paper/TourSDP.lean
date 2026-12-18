module

public import Lemmata.BoundedIndependence.Paper.Transfer
public import Lemmata.BoundedIndependence.Paper.Tour
public import Mathlib

/-!
# Metric TSP via amplification, linear and semidefinite (Theorem 9.1 of the companion paper)

The linear-size simulation writes every host assignment as a tour of length `N` plus the number
of failed checks, on metrics whose tours all have length at least `N + q v / k`. Measured against
the optimum, an `α`-approximate formulation of `(1,2)`-TSP is therefore a target of the amplified
host, at the lowered threshold `u / (2k)`.
-/

@[expose] public section

namespace Lemmata.BoundedIndependence
open Filter Topology Finset Real Lemmata.ExtendedFormulations
open scoped Classical

namespace Paper
open LPPCP LPPCP.Conflict LPPCP.TSP

/-- The length of a shortest tour. -/
noncomputable def tourOpt {N : ℕ} (d : Metric12 (Fin N)) : ℝ := ⨅ T : Tour (Fin N), length d T

lemma tourOpt_le {N : ℕ} (d : Metric12 (Fin N)) (T : Tour (Fin N)) : tourOpt d ≤ length d T :=
  ciInf_le (Set.finite_range _).bddBelow T

/-- **Theorem 9.1 of the companion paper, linear and semidefinite.** There are `α₀ > 1` and
`κ, κ' > 0` such that for all large `n`, with `m = L n` equations in the base instance, there is
a number `N` of cities, `m ≤ N ≤ B ((1+d) M (M+1)^t (K+1))` for the sample size `M` of the
amplifier, for which, for every `1 ≤ α ≤ α₀`, every common `α`-approximate linear program for
symmetric `(1,2)`-TSP on `N` cities has at least `exp(κ m^(41/44))` inequalities, and every
`α`-approximate semidefinite formulation (certifying `OPT/α`, with `OPT` the length of a shortest
tour) has size at least `exp(κ' m^(41/44))`. -/
theorem pcp_tsp_sdp : ∃ (L K d t B : ℕ) (α₀ κ κ' : ℝ), 0 < L ∧ 1 < α₀ ∧ 0 < κ ∧ 0 < κ' ∧
    ∀ᶠ n : ℕ in atTop,
      let m := L*n
      let M := sampleSize m (1/16)
      ∃ N : ℕ, m ≤ N ∧ N ≤ B*((1+d)*M*(M+1)^t*(K+1)) ∧
        ∀ α : ℝ, 1 ≤ α → α ≤ α₀ →
          Needs N α (exp (κ*(m:ℝ)^(41/44:ℝ))) ∧
          (⌈exp (κ'*(m:ℝ)^(41/44:ℝ))⌉₊ : ℕ∞) ≤
            fcSDP (-1) (fun (d : Metric12 (Fin N)) (T : Tour (Fin N)) => length d T)
              (fun d => tourOpt d / α) tourOpt := by
  obtain ⟨B, k, _, hk, h⟩ := Host.linear_size
  obtain ⟨K, d, t, c, s, hc, hcs, hs, reduce⟩ :=
    amplify_linear (ρ := 1/2) (by norm_num) (by norm_num)
  have hv := hc.trans hcs
  let ρ := 1/(2*k:ℝ)*(1/2)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hρ1 : ρ ≤ 1 := by
    unfold ρ; rw [div_mul_eq_mul_div, div_le_one (by positivity)]; linarith
  obtain ⟨L, κ₀, S, D, hL, hκ₀, hgood, -⟩ :=
    FixedHost.Rank.linked_families (δ := 1/4) (by norm_num) (by norm_num)
  obtain ⟨c', hc', M₀, hnear⟩ := near_rank (a := 1/22) (ρ := ρ) (κ := κ₀) (by norm_num)
    (by norm_num) hρ hρ1 hκ₀
  obtain ⟨c₂, hc₂, M₂, hnear₂⟩ := near_rank_psd (a := 1/22) (ρ := ρ) (κ := κ₀) (by norm_num)
    (by norm_num) hρ hρ1 hκ₀
  refine ⟨L, K, d, t, B, factor B k (mix 1 d*s/(K+1:ℝ)), c'/2, c₂/2, hL, ?_, by positivity,
    by positivity, ?_⟩
  · unfold factor; exact lt_add_of_pos_right _ (by positivity)
  have ht : Tendsto (fun n : ℕ => L*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hL) tendsto_id
  have habs := exponential_absorbs (by norm_num : (0:ℝ) < 41/44) hc'
    (by positivity : (0:ℝ) < 7+128/(1/16:ℝ)^4)
  have habs₂ := exponential_absorbs (by norm_num : (0:ℝ) < 41/44) hc₂
    (by positivity : (0:ℝ) < 10+128/(1/16:ℝ)^4)
  norm_num only [show ((1:ℝ)-1/2)/8 = 1/16 by norm_num] at reduce
  filter_upwards [hgood, ht.eventually habs, ht.eventually habs₂,
    ht.eventually (eventually_ge_atTop (max 1 (max M₀ M₂))),
    ht.eventually (near_bounds (a := 1/22) (δ := 1/4) (by norm_num) (by norm_num)
      (by norm_num))] with n hG habs habs₂ hm hk'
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
  have hdeg : FixedHost.Rank.nearDegree (1/22) = 41/44 := by
    norm_num [FixedHost.Rank.nearDegree]
  have hlp : ∀ r : ℕ, nonnegRank
      (slack (rhs A b) (eval A) (1/(2*k:ℝ) * (1/2 * δ)) : Matrix _ _ ℝ) ≤ r →
      exp (c' * (m:ℝ)^(41/44:ℝ)) ≤ r := by
    intro r hrk
    obtain ⟨F⟩ := Method.nnFactors_of_rank hrk
    have G : FixedHost.Rank.NNFactors (fun x y => FixedHost.Rank.gap
        (ρ * FixedHost.Rank.radiusAt (Fintype.card (Fin m)) (1/22) / Fintype.card (Fin m))
        (FixedHost.Rank.translate A b x) (FixedHost.Rank.evaluate A y)) (Fin r) :=
      ⟨F.left, F.right, F.left_nn, F.right_nn, fun x y => by
        rw [← F.value, slack_eq, Fintype.card_fin, hη]⟩
    have hsize : M₀ ≤ Fintype.card (Fin m) := by
      rw [Fintype.card_fin]; exact le_trans (le_max_left _ _) (le_of_max_le_right hm)
    have hb := hnear (Fin m) (Fin (3*n)) hsize A d₀ hd' hu b (Fin r) G
    rwa [Fintype.card_fin, Fintype.card_fin, hdeg] at hb
  have hpsd : ∀ r : ℕ, psdRank
      (slack (rhs A b) (eval A) (1/(2*k:ℝ) * (1/2 * δ)) : Matrix _ _ ℝ) ≤ r →
      exp (c₂ * (m:ℝ)^(41/44:ℝ)) ≤ r + 2 := by
    intro r hrk
    obtain ⟨F⟩ := Method.psdFactors_of_rank hrk
    have G : FixedHost.Rank.PSD.Factors (fun x y => FixedHost.Rank.gap
        (ρ * FixedHost.Rank.radiusAt (Fintype.card (Fin m)) (1/22) / Fintype.card (Fin m))
        (FixedHost.Rank.translate A b x) (FixedHost.Rank.evaluate A y)) (Fin r) :=
      ⟨F.left, F.right, F.left_pos, F.right_pos, fun x y => by
        rw [← F.value, slack_eq, Fintype.card_fin, hη]⟩
    have hsize : M₂ ≤ Fintype.card (Fin m) := by
      rw [Fintype.card_fin]; exact le_trans (le_max_right _ _) (le_of_max_le_right hm)
    have hb := hnear₂ (Fin m) (Fin (3*n)) hsize A d₀ hd' hu b (Fin r) G
    rwa [Fintype.card_fin, Fintype.card_fin, hdeg] at hb
  have hrank : RankLB (slack (rhs A b) (eval A) (1/(2*k:ℝ) * (1/2 * δ)))
      (exp (c' * (m:ℝ)^(41/44:ℝ))) := fun r hle' => hlp r (LemmataBridge.rankLE_iff.mp hle')
  -- the conflict host of the amplified checks
  have hM := sampleSize_pos hm' (by norm_num : (0:ℝ) < 1/16)
  let Dh := compiled d Q.C (eval Q.B ∘ rhs A b) hM
  have hR := Q.tapes
  have : Nonempty (Checks (sampleSize m (1/16)) K Q.R 1 d) :=
    Fintype.card_pos_iff.mp (by rw [checks_card]; positivity)
  have hs' (x : Cube (3*n)) (y : Quadratic.Var (sampleSize m (1/16)) Q.p K Q.R → Bool) :
      mix 1 d*s/(K+1:ℝ) ≤ Dh.bad x y := by
    obtain ⟨w, rfl⟩ := Quadratic.assignment.surjective y
    unfold Dh; rw [compiled_eq]; exact Q.sound x w
  have hr2 : RankLB (fun x y => Dh.bad x y - 1/(2*k:ℝ)*(mix 1 d*c/(K+1:ℝ)))
      (exp (c' * (m:ℝ)^(41/44:ℝ)) - LPPCP.cost Q.B) := by
    intro i hi
    apply ((Q.retarget (1/(2*k:ℝ))).rank hrank) i
    have he : output 1 d Q.C (eval Q.B ∘ rhs A b) (1/(2*k:ℝ)*c) =
        fun x w => Dh.bad x (Quadratic.assignment w) - 1/(2*k:ℝ)*(mix 1 d*c/(K+1:ℝ)) := by
      funext x w; unfold Dh output; rw [compiled_eq]; ring
    change RankLE (output 1 d Q.C (eval Q.B ∘ rhs A b) (1/(2*k:ℝ)*c)) i
    rw [he]; exact hi.restrict id Quadratic.assignment
  -- the simulation by tours
  let q := Fintype.card (Checks (sampleSize m (1/16)) K Q.R 1 d)
  have hq : (0:ℝ) < q := by unfold q; positivity
  set u := mix 1 d*c/(K+1:ℝ) with hudef
  set v := mix 1 d*s/(K+1:ℝ) with hvdef
  obtain ⟨N, hl, hh, sim⟩ := h _ _ _ Dh (q*v) (fun x y => by
    rw [Dh.count_bad]; exact mul_le_mul_of_nonneg_left (hs' x y) hq.le)
  have hQs := Q.size
  refine ⟨N, ?_, ?_, fun α ha ha' => ⟨?_, ?_⟩⟩
  · refine (sample_lower hm').trans (le_trans ?_ hl)
    rw [checks_card]
    exact (Nat.le_mul_of_pos_left _ (by omega : 0 < 1+d)).trans
      ((Nat.le_mul_of_pos_right _ hR).trans (Nat.le_mul_of_pos_right _ (by omega)))
  · refine hh.trans ?_
    rw [checks_card]; gcongr; omega
  · -- linear programs
    intro I J E _ _ _ P
    let shift := (q:ℝ)*(1/(2*k:ℝ)*u)
    have he (x : Cube (3*n)) (y : Quadratic.Var (sampleSize m (1/16)) Q.p K Q.R → Bool) :
        Dh.bad x y - 1/(2*k:ℝ)*u = (q:ℝ)⁻¹ * (((Dh.errors x y).card:ℝ) - shift) := by
      rw [Dh.count_bad]; unfold shift; field_simp; ring
    have hg : α*(Fintype.card (Fin N)+shift) ≤ N + ((q:ℝ)*v)/k := by
      rw [Fintype.card_fin]
      exact (mul_le_mul_of_nonneg_right ha' (by unfold shift; positivity)).trans
        (margin hk hc hcs hs hh)
    have h' : RankLB (fun x y => ((Dh.errors x y).card:ℝ) - shift)
        (exp (c' * (m:ℝ)^(41/44:ℝ)) - LPPCP.cost Q.B) := by
      intro j hlow; apply hr2 j; rw [funext fun x => funext (he x)]
      exact hlow.scale (by positivity)
    have hi := sim.lower (by linarith : 0 < α) hg h' P
    linarith only [hi, habs, cost_polynomial hm' (by norm_num : (0:ℝ) < 1/16) Q.B]
  · -- semidefinite programs, through the target of the tours
    obtain ⟨Dm, hB, hTour⟩ := sim
    choose Tr z hTr using hTour
    have : Nonempty (Tour (Fin N)) := ⟨Tr (fun _ => false)⟩
    let shift := (q:ℝ)*(1/(2*k:ℝ)*u)
    have hg : α*(N + shift) ≤ N + ((q:ℝ)*v)/k :=
      (mul_le_mul_of_nonneg_right ha' (by unfold shift; positivity)).trans
        (margin hk hc hcs hs hh)
    have hopt (x : Cube (3*n)) : (N:ℝ) + ((q:ℝ)*v)/k ≤ tourOpt (Dm x) := by
      exact le_ciInf fun T => hB x T
    have hα0 : 0 < α := by linarith
    have hmix : (0:ℝ) ≤ (K+1:ℝ) / mix 1 d := by unfold mix; positivity
    have hRk : nonnegRank (fun x y => LPPCP.residual Q.B Q.α
        (xor (rhs A b x) (eval A y)) : Matrix _ _ ℝ) ≤ LPPCP.cost Q.B :=
      LemmataBridge.rankLE_iff.mp Q.loss
    obtain ⟨-, hp⟩ := rank_via_target (slack (rhs A b) (eval A) (1/(2*k:ℝ) * (1/2 * δ)))
      (output 1 d Q.C (eval Q.B ∘ rhs A b) (1/(2*k:ℝ)*c)) Q.E _ Q.pos hmix
      (Q.retarget (1/(2*k:ℝ))).identity hRk (τ := -1) (by norm_num)
      (fun (dm : Metric12 (Fin N)) (T : Tour (Fin N)) => length dm T)
      (fun dm => tourOpt dm / α) tourOpt Dm
      (fun x T => by simp only [neg_mul, one_mul, neg_le_neg_iff]; exact tourOpt_le _ _)
      (fun w => Tr (Quadratic.assignment w)) (lam := (q:ℝ)⁻¹) (inv_nonneg.mpr hq.le)
      (fun x => (tourOpt (Dm x) / α - N) / q - 1/(2*k:ℝ)*u)
      (fun x => by
        have h1 := hopt x
        have h2 : α * (N + shift) ≤ tourOpt (Dm x) := hg.trans h1
        have h3 : (N:ℝ) + shift ≤ tourOpt (Dm x) / α := by rw [le_div_iff₀ hα0]; linarith
        have h4 : shift / q = 1/(2*k:ℝ)*u := by unfold shift; field_simp
        rw [sub_nonneg, ← h4, div_le_div_iff_of_pos_right hq]; linarith)
      (fun x w => by
        have hl1 := (hTr (Quadratic.assignment w) x).1
        simp only [Fintype.card_fin] at hl1
        rw [Dh.count_bad] at hl1
        have hout : output 1 d Q.C (eval Q.B ∘ rhs A b) (1/(2*k:ℝ)*c) x w =
            Dh.bad x (Quadratic.assignment w) - 1/(2*k:ℝ)*u := by
          unfold Dh output; rw [compiled_eq]; simp only [hudef]; ring
        rw [hout, hl1]; field_simp; ring)
    have hc3 := cost_polynomial hm' (by norm_num : (0:ℝ) < 1/16) Q.B
    have hm3 : (1:ℝ) ≤ (m:ℝ)^3 := one_le_pow₀ (by exact_mod_cast hm1)
    apply enat_le_of_forall_nat
    intro r hrk
    have hchain : psdRank
        (slack (rhs A b) (eval A) (1/(2*k:ℝ) * (1/2 * δ)) : Matrix _ _ ℝ) ≤
        ((r + 1 + LPPCP.cost Q.B : ℕ) : ℕ∞) := by
      refine hp.trans ?_
      push_cast
      gcongr
    have hb := hpsd _ hchain
    have hfin : exp (c₂/2*(m:ℝ)^(41/44:ℝ)) ≤ r := by
      push_cast at hb
      nlinarith [habs₂, hb, hc3, hm3]
    exact_mod_cast Nat.ceil_le.mpr hfin

end Paper

end Lemmata.BoundedIndependence

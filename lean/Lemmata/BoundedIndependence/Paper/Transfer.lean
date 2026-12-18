module

public import Lemmata.BoundedIndependence.Paper.Exponent
public import Mathlib

/-!
# Transferring the amplified bounds to target problems

An exact reduction `α S = b · out ∘ E + R` with a cheap remainder `R` bounds both ranks of the
source slack `S` by the formulation complexities of every target problem whose slack, on selected
solutions, is a nonnegative multiple of `out` plus a nonnegative row shift. Applied to the
amplified hosts, this gives linear and semidefinite lower bounds for every such target at once.
-/

@[expose] public section

namespace Lemmata.BoundedIndependence
open Filter Topology Finset Real Lemmata.ExtendedFormulations

namespace Paper

/-- **Rank transfer through an exact reduction and a target.** -/
theorem rank_via_target {X Y Z Inst Sol : Type} (S : X → Y → ℝ) (out : X → Z → ℝ) (E : Y → Z)
    (Rm : X → Y → ℝ) {α b : ℝ} (hα : 0 < α) (hb : 0 ≤ b)
    (hid : ∀ x y, α * S x y = b * out x (E y) + Rm x y) {K₀ : ℕ}
    (hR : nonnegRank (Rm : Matrix X Y ℝ) ≤ K₀) {τ : ℝ} (hτ : τ ≠ 0) (val : Inst → Sol → ℝ)
    (C Sd : Inst → ℝ) (f : X → Inst) (hf : ∀ x, IsSoundInstance τ val Sd (f x)) (W : Z → Sol)
    {lam : ℝ} (hlam : 0 ≤ lam) (σ : X → ℝ) (hσ : ∀ x, 0 ≤ σ x)
    (hout : ∀ x z, out x z = lam * (τ * (C (f x) - val (f x) (W z))) + σ x) :
    nonnegRank (S : Matrix X Y ℝ) ≤ fcLP τ val C Sd + 1 + K₀ ∧
      psdRank (S : Matrix X Y ℝ) ≤ fcSDP τ val C Sd + 1 + K₀ := by
  let N : X → Y → ℝ := fun x y => b * out x (E y)
  have hN := Method.reduction_ranks hτ val C Sd f hf (W ∘ E) (fun _ => b * lam)
    (fun x => b * σ x) (fun _ => mul_nonneg hb hlam) (fun x => mul_nonneg hb (hσ x)) N
    (fun x y => by simp only [N, hout, Function.comp]; ring)
  have hsplit : (fun x y => α * S x y : Matrix X Y ℝ) = (N : Matrix X Y ℝ) + (Rm : Matrix X Y ℝ) := by
    funext x y; simp only [N]; exact hid x y
  have heq : (S : Matrix X Y ℝ) = (fun x y => α⁻¹ * (α * S x y) : Matrix X Y ℝ) := by
    funext x y; field_simp [hα.ne']
  have hn1 : nonnegRank (S : Matrix X Y ℝ) ≤ nonnegRank (fun x y => α * S x y : Matrix X Y ℝ) :=
    (congrArg (fun M : Matrix X Y ℝ => nonnegRank M) heq).le.trans
      (HighRate.nonnegRank_smul α⁻¹ (inv_nonneg.mpr hα.le) _)
  have hp1 : psdRank (S : Matrix X Y ℝ) ≤ psdRank (fun x y => α * S x y : Matrix X Y ℝ) :=
    (congrArg (fun M : Matrix X Y ℝ => psdRank M) heq).le.trans
      (HighRate.psdRank_smul α⁻¹ (inv_nonneg.mpr hα.le) _)
  constructor
  · refine hn1.trans ?_
    rw [hsplit]
    exact (rank_add _ _).1.trans (add_le_add hN.1 hR)
  · refine hp1.trans ?_
    rw [hsplit]
    exact (psdRank_add _ _).1.trans
      (add_le_add hN.2 ((Proof.psdRank_le_nonnegRank _).trans hR))

/-- A **target of the amplified host** `A`: a problem with guarantees whose slack, on the
solutions `W w` selected for the assignments `w`, is a nonnegative multiple of the amplified
slack plus a nonnegative row shift, on sound instances `f x`. -/
structure Target {n m L M K d t : ℕ} {ρ c h H : ℝ}
    (A : LPPCP.Amplified n m L M K d t ρ c h H) (Inst Sol : Type) where
  τ : ℝ
  val : Inst → Sol → ℝ
  C : Inst → ℝ
  Sd : Inst → ℝ
  f : LPPCP.Cube n → Inst
  W : LPPCP.Assignment M A.Q.p K A.Q.R → Sol
  lam : ℝ
  σ : LPPCP.Cube n → ℝ
  ne : τ ≠ 0
  lam_nn : 0 ≤ lam
  σ_nn : ∀ x, 0 ≤ σ x
  sound : ∀ x, IsSoundInstance τ val Sd (f x)
  exact : ∀ x w, LPPCP.output 1 d A.Q.C (LPPCP.eval A.Q.B ∘ LPPCP.rhs A.A A.b) c x w =
    lam * (τ * (C (f x) - val (f x) (W w))) + σ x

/-- **The amplified hosts, with all their targets.** For every `0 < ρ < 1` there are amplifier
constants `0 < u < v < 1` and, for all large `n`, amplified hosts `A` with `m = L n` equations of
the base instance such that every target of `A` needs linear formulations of size
`exp(κ m^(41/44))` and semidefinite formulations of size `exp(κ' m^(41/44))`. -/
theorem amplified_targets {ρ : ℝ} (hρ : 0 < ρ) (hr : ρ < 1) :
    let γ := (1-ρ)/8
    ∃ (L K d t : ℕ) (c h κ κ' : ℝ), 0 < L ∧ 0 < κ ∧ 0 < κ' ∧
      0 < LPPCP.mix 1 d * c / (K+1:ℝ) ∧
      LPPCP.mix 1 d * c / (K+1:ℝ) < LPPCP.mix 1 d * h / (K+1:ℝ) ∧
      LPPCP.mix 1 d * h / (K+1:ℝ) < 1 ∧ ∀ᶠ n : ℕ in atTop,
      ∃ A : LPPCP.Amplified (3*n) (L*n) L (LPPCP.sampleSize (L*n) γ) K d t ρ c h
          (exp (κ*((L*n:ℕ):ℝ)^(41/44:ℝ))),
        ∀ {Inst Sol : Type} (T : Target A Inst Sol),
          (⌈exp (κ*((L*n:ℕ):ℝ)^(41/44:ℝ))⌉₊ : ℕ∞) ≤ fcLP T.τ T.val T.C T.Sd ∧
          (⌈exp (κ'*((L*n:ℕ):ℝ)^(41/44:ℝ))⌉₊ : ℕ∞) ≤ fcSDP T.τ T.val T.C T.Sd := by
  intro γ
  have hg : 0 < γ := by unfold γ; linarith
  obtain ⟨K, d, t, c, h, h₁, h₂, h₃, reduce⟩ := LPPCP.amplify_linear hρ hr
  obtain ⟨L, κ₀, S, D, hL, hκ₀, hgood, -⟩ :=
    FixedHost.Rank.linked_families (δ := 1/4) (by norm_num) (by norm_num)
  obtain ⟨c', hc', M₀, hnear⟩ := near_rank (a := 1/22) (ρ := ρ) (κ := κ₀) (by norm_num)
    (by norm_num) hρ hr.le hκ₀
  obtain ⟨c₂, hc₂, M₂, hnear₂⟩ := near_rank_psd (a := 1/22) (ρ := ρ) (κ := κ₀) (by norm_num)
    (by norm_num) hρ hr.le hκ₀
  refine ⟨L, K, d, t, c, h, c'/2, c₂/2, hL, by positivity, by positivity, h₁, h₂, h₃, ?_⟩
  have ht : Tendsto (fun n : ℕ => L*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hL) tendsto_id
  have habs := LPPCP.exponential_absorbs (by norm_num : (0:ℝ) < 41/44) hc'
    (by positivity : (0:ℝ) < 10+128/γ^4)
  have habs₂ := LPPCP.exponential_absorbs (by norm_num : (0:ℝ) < 41/44) hc₂
    (by positivity : (0:ℝ) < 10+128/γ^4)
  filter_upwards [hgood, ht.eventually habs, ht.eventually habs₂,
    ht.eventually (eventually_ge_atTop (max 1 (max M₀ M₂))),
    ht.eventually (LPPCP.near_bounds (a := 1/22) (δ := 1/4) (by norm_num) (by norm_num)
      (by norm_num))] with n hG habs habs₂ hm hk
  set m := L*n with hmdef
  have hm1 : 1 ≤ m := le_of_max_le_left hm
  have hm' : 0 < m := hm1
  set e := LPPCP.nearDistance (1/22) m with hedef
  have hle : e ≤ (D n).card := by
    have h1 : (e:ℝ) < (1/4)*m := hk.2.2
    have h2 := hG.far
    have : (e:ℝ) < (D n).card := by linarith
    exact_mod_cast this.le
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hle
  have hdist := hG.nearest T hT
  rw [hTc] at hdist
  let A : LPPCP.System (3*n) m := S n
  let b : LPPCP.Cube m := FixedHost.Rank.word T
  have hmin : LPPCP.Minimum A b e := minimum_of_distance hdist
  have hreg : LPPCP.Regular3Xor A L := ⟨hG.triple, hG.regular, hG.simple⟩
  let δ := (e:ℝ)/m
  have hmr : (0:ℝ) < m := by exact_mod_cast hm'
  have he : δ*m = e := div_mul_cancel₀ _ hmr.ne'
  have hδ' : δ ≤ 1 := by
    have : (e:ℝ) < (1/4)*m := hk.2.2
    exact (div_le_one hmr).mpr (by linarith)
  have hsep (x y) : δ ≤ LPPCP.dist (LPPCP.rhs A b x) (LPPCP.eval A y) / m :=
    (le_div_iff₀ hmr).mpr (he.trans_le ((hmin.translate x).1 y))
  obtain ⟨Q⟩ := reduce _ A hm' (show 1 ≤ δ*m by rw [he]; exact hk.1) hδ' hsep
  obtain ⟨d₀, hd₀, hu⟩ := hG.independent
  have : Nonempty (Fin m) := ⟨⟨0, hm'⟩⟩
  have hd' : κ₀ * Fintype.card (Fin m) ≤ (d₀:ℝ) := by rw [Fintype.card_fin]; exact hd₀
  have hr' : FixedHost.Rank.radiusAt (m:ℝ) (1/22) = e := by rw [hedef]; rfl
  have hη : ρ * (FixedHost.Rank.radiusAt (m:ℝ) (1/22) : ℝ) / m = ρ * δ := by
    rw [hr']; simp only [δ]; ring
  have hdeg : FixedHost.Rank.nearDegree (1/22) = 41/44 := by
    norm_num [FixedHost.Rank.nearDegree]
  have hlp : ∀ r : ℕ, nonnegRank
      (LPPCP.slack (LPPCP.rhs A b) (LPPCP.eval A) (ρ*δ) : Matrix _ _ ℝ) ≤ r →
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
      (LPPCP.slack (LPPCP.rhs A b) (LPPCP.eval A) (ρ*δ) : Matrix _ _ ℝ) ≤ r →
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
  have hrank : LPPCP.RankLB (LPPCP.slack (LPPCP.rhs A b) (LPPCP.eval A) (ρ*δ))
      (exp (c' * (m:ℝ)^(41/44:ℝ))) := by
    rintro r hle'
    exact hlp r (LemmataBridge.rankLE_iff.mp hle')
  have hard : ∀ {I V : Type} [Fintype I] [AddCommGroup V] [Module ℝ V],
      LPPCP.Formulation (LPPCP.output 1 d Q.C (LPPCP.eval Q.B ∘ LPPCP.rhs A b) c) I V →
      exp (c'/2*(m:ℝ)^(41/44:ℝ)) ≤ Fintype.card I := by
    intro I V _ _ _ P
    have : Nonempty (LPPCP.Assignment (LPPCP.sampleSize m γ) Q.p K Q.R) :=
      ⟨Q.E (LPPCP.zeroWord _)⟩
    have hlp' := P.size (Q.rank hrank)
    have hc := LPPCP.cost_polynomial hm' hg Q.B
    have hm3 : (1:ℝ) ≤ (m:ℝ)^3 := one_le_pow₀ (by exact_mod_cast hm1)
    nlinarith [hlp', habs, hc, hm3]
  let Amp : LPPCP.Amplified (3*n) m L (LPPCP.sampleSize m γ) K d t ρ c h
      (exp (c'/2*(m:ℝ)^(41/44:ℝ))) := ⟨A, hreg, b, hmin, Q, hard⟩
  refine ⟨Amp, fun {Inst Sol} Tg => ?_⟩
  have hmix : (0:ℝ) ≤ (K+1:ℝ) / LPPCP.mix 1 d := by unfold LPPCP.mix; positivity
  have hR : nonnegRank (fun x y => LPPCP.residual Q.B Q.α
      (LPPCP.xor (LPPCP.rhs A b x) (LPPCP.eval A y)) : Matrix _ _ ℝ) ≤ LPPCP.cost Q.B :=
    LemmataBridge.rankLE_iff.mp Q.loss
  obtain ⟨hn, hp⟩ := rank_via_target (LPPCP.slack (LPPCP.rhs A b) (LPPCP.eval A) (ρ*δ))
    (LPPCP.output 1 d Q.C (LPPCP.eval Q.B ∘ LPPCP.rhs A b) c) Q.E _ Q.pos hmix Q.identity hR
    Tg.ne Tg.val Tg.C Tg.Sd Tg.f Tg.sound Tg.W Tg.lam_nn Tg.σ Tg.σ_nn Tg.exact
  have hc := LPPCP.cost_polynomial hm' hg Q.B
  have hm3 : (1:ℝ) ≤ (m:ℝ)^3 := one_le_pow₀ (by exact_mod_cast hm1)
  constructor
  · apply enat_le_of_forall_nat
    intro r hrk
    have hchain : nonnegRank
        (LPPCP.slack (LPPCP.rhs A b) (LPPCP.eval A) (ρ*δ) : Matrix _ _ ℝ) ≤
        ((r + 1 + LPPCP.cost Q.B : ℕ) : ℕ∞) := by
      refine hn.trans ?_
      push_cast
      gcongr
    have hb := hlp _ hchain
    have hfin : exp (c'/2*(m:ℝ)^(41/44:ℝ)) ≤ r := by
      push_cast at hb
      nlinarith [habs, hb, hc, hm3]
    exact_mod_cast Nat.ceil_le.mpr hfin
  · apply enat_le_of_forall_nat
    intro r hrk
    have hchain : psdRank
        (LPPCP.slack (LPPCP.rhs A b) (LPPCP.eval A) (ρ*δ) : Matrix _ _ ℝ) ≤
        ((r + 1 + LPPCP.cost Q.B : ℕ) : ℕ∞) := by
      refine hp.trans ?_
      push_cast
      gcongr
    have hb := hpsd _ hchain
    have hfin : exp (c₂/2*(m:ℝ)^(41/44:ℝ)) ≤ r := by
      push_cast at hb
      nlinarith [habs₂, hb, hc, hm3]
    exact_mod_cast Nat.ceil_le.mpr hfin

end Paper

end Lemmata.BoundedIndependence

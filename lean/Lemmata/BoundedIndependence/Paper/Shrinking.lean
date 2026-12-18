module

public import Lemmata.BoundedIndependence.Paper.Exponent
public import Lemmata.BoundedIndependence.LPPCP.Applications.Amplified
public import Mathlib

/-!
# Corollary 5.2 of the companion paper with scaled certificates

The amplified hosts of `Paper.shrinking_gap` are fixed before the certificate: for every fixed
`0 < a ≤ 1` the linear and semidefinite lower bounds `exp(Ω(m^{41/44}))` persist when the
certificate `u` is replaced by `a u`. The retargeted reduction (`Reduction.retarget`) has the
same system, encoding and remainder, at the source shift `a ρ δ`, where the source bound of the
good hosts still has exponent `41/44`.
-/

@[expose] public section

namespace Lemmata.BoundedIndependence
open Filter Topology Finset Real

namespace Paper

/-- The source bounds at the shift `a ρ e/m` on a good host. -/
theorem source_bounds {n L e : ℕ} {ρ a κ₀ c' c₂ : ℝ} {M₀ M₂ : ℕ}
    (A : LPPCP.System (3*n) (L*n)) (b : LPPCP.Cube (L*n))
    {d₀ : ℕ} (hd₀ : κ₀ * ((L*n : ℕ) : ℝ) ≤ d₀) (hu : FixedHost.Rank.IndependentTo A (2*d₀))
    (he : FixedHost.Rank.radiusAt ((L*n:ℕ):ℝ) (1/22) = e)
    (hnear : ∀ (I V : Type) [DecidableEq I] [Fintype I]
      [Nonempty I] [DecidableEq V] [Fintype V], M₀ ≤ Fintype.card I →
      ∀ (S : I → Finset V) (d : ℕ), κ₀*Fintype.card I ≤ (d:ℝ) →
        FixedHost.Rank.IndependentTo S (2*d) → ∀ (b : I → Bool) (J : Type) [Fintype J],
        FixedHost.Rank.NNFactors (fun x y => FixedHost.Rank.gap
            ((a*ρ) * FixedHost.Rank.radiusAt (Fintype.card I) (1/22) / Fintype.card I)
            (FixedHost.Rank.translate S b x) (FixedHost.Rank.evaluate S y)) J →
        exp (c' * (Fintype.card I:ℝ)^FixedHost.Rank.nearDegree (1/22)) ≤ Fintype.card J)
    (hnear₂ : ∀ (I V : Type) [DecidableEq I] [Fintype I]
      [Nonempty I] [DecidableEq V] [Fintype V], M₂ ≤ Fintype.card I →
      ∀ (S : I → Finset V) (d : ℕ), κ₀*Fintype.card I ≤ (d:ℝ) →
        FixedHost.Rank.IndependentTo S (2*d) → ∀ (b : I → Bool) (J : Type) [Fintype J],
        FixedHost.Rank.PSD.Factors (fun x y => FixedHost.Rank.gap
            ((a*ρ) * FixedHost.Rank.radiusAt (Fintype.card I) (1/22) / Fintype.card I)
            (FixedHost.Rank.translate S b x) (FixedHost.Rank.evaluate S y)) J →
        exp (c₂ * (Fintype.card I:ℝ)^FixedHost.Rank.nearDegree (1/22)) ≤ Fintype.card J + 2)
    (hm1 : 1 ≤ L*n) (hM₀ : M₀ ≤ L*n) (hM₂ : M₂ ≤ L*n) :
    LPPCP.RankLB (LPPCP.slack (LPPCP.rhs A b) (LPPCP.eval A) (a*(ρ*((e:ℝ)/((L*n:ℕ):ℝ)))))
        (exp (c' * ((L*n:ℕ):ℝ)^(41/44:ℝ))) ∧
      ∀ r : ℕ, Lemmata.ExtendedFormulations.psdRank
        (LPPCP.slack (LPPCP.rhs A b) (LPPCP.eval A) (a*(ρ*((e:ℝ)/((L*n:ℕ):ℝ)))) :
          Matrix _ _ ℝ) ≤ r → exp (c₂ * ((L*n:ℕ):ℝ)^(41/44:ℝ)) ≤ r + 2 := by
  have hm' : 0 < L*n := hm1
  have : Nonempty (Fin (L*n)) := ⟨⟨0, hm'⟩⟩
  have hd' : κ₀ * Fintype.card (Fin (L*n)) ≤ (d₀:ℝ) := by rw [Fintype.card_fin]; exact hd₀
  have hη : (a*ρ) * (FixedHost.Rank.radiusAt ((L*n:ℕ):ℝ) (1/22) : ℝ) / ((L*n:ℕ):ℝ) =
      a*(ρ*((e:ℝ)/((L*n:ℕ):ℝ))) := by
    rw [he]; ring
  have hdeg : FixedHost.Rank.nearDegree (1/22) = 41/44 := by
    norm_num [FixedHost.Rank.nearDegree]
  refine ⟨?_, ?_⟩
  · rintro r ⟨J, _, hJ, ⟨F⟩⟩
    have G : FixedHost.Rank.NNFactors (fun x y => FixedHost.Rank.gap
        ((a*ρ) * FixedHost.Rank.radiusAt (Fintype.card (Fin (L*n))) (1/22) /
          Fintype.card (Fin (L*n)))
        (FixedHost.Rank.translate A b x) (FixedHost.Rank.evaluate A y)) J :=
      ⟨F.left, F.right, F.left_nn, F.right_nn, fun x y => by
        rw [← F.expand, slack_eq, Fintype.card_fin, hη]⟩
    have hsize : M₀ ≤ Fintype.card (Fin (L*n)) := by rw [Fintype.card_fin]; exact hM₀
    have hb := hnear (Fin (L*n)) (Fin (3*n)) hsize A d₀ hd' hu b J G
    rw [Fintype.card_fin, hdeg] at hb
    exact hb.trans (by exact_mod_cast hJ)
  · intro r hrk
    obtain ⟨F⟩ := Method.psdFactors_of_rank hrk
    have G : FixedHost.Rank.PSD.Factors (fun x y => FixedHost.Rank.gap
        ((a*ρ) * FixedHost.Rank.radiusAt (Fintype.card (Fin (L*n))) (1/22) /
          Fintype.card (Fin (L*n)))
        (FixedHost.Rank.translate A b x) (FixedHost.Rank.evaluate A y)) (Fin r) :=
      ⟨F.left, F.right, F.left_pos, F.right_pos, fun x y => by
        rw [← F.value, slack_eq, Fintype.card_fin, hη]⟩
    have hsize : M₂ ≤ Fintype.card (Fin (L*n)) := by rw [Fintype.card_fin]; exact hM₂
    have hb := hnear₂ (Fin (L*n)) (Fin (3*n)) hsize A d₀ hd' hu b (Fin r) G
    rwa [Fintype.card_fin, Fintype.card_fin, hdeg] at hb

/-- The bounds of Corollary 5.2 on one host at the certificate `a u`: the retargeted reduction
transfers the source bounds at the shift `a η` to linear and semidefinite formulations. -/
theorem host_bounds {n L K d t : ℕ} {ρ c h a η κa κa' : ℝ} (hρ : 0 < ρ) (hr : ρ < 1)
    (A : LPPCP.System (3*n) (L*n)) (b : LPPCP.Cube (L*n))
    (Q : LPPCP.Reduction (LPPCP.rhs A b) (LPPCP.eval A) η
      (LPPCP.sampleSize (L*n) ((1-ρ)/8)) K d t c h)
    (hm1 : 1 ≤ L*n)
    (hrank : LPPCP.RankLB (LPPCP.slack (LPPCP.rhs A b) (LPPCP.eval A) (a*η))
      (exp (κa * ((L*n:ℕ):ℝ)^(41/44:ℝ))))
    (hpsd : ∀ r : ℕ, Lemmata.ExtendedFormulations.psdRank
      (LPPCP.slack (LPPCP.rhs A b) (LPPCP.eval A) (a*η) : Matrix _ _ ℝ) ≤ r →
        exp (κa' * ((L*n:ℕ):ℝ)^(41/44:ℝ)) ≤ r + 2)
    (habs : exp (κa/2*((L*n:ℕ):ℝ)^(41/44:ℝ)) + (7+128/((1-ρ)/8)^4)*((L*n:ℕ):ℝ)^3 ≤
      exp (κa*((L*n:ℕ):ℝ)^(41/44:ℝ)))
    (habs₂ : exp (κa'/2*((L*n:ℕ):ℝ)^(41/44:ℝ)) + (10+128/((1-ρ)/8)^4)*((L*n:ℕ):ℝ)^3 ≤
      exp (κa'*((L*n:ℕ):ℝ)^(41/44:ℝ))) :
    (⌈exp (κa/2*((L*n:ℕ):ℝ)^(41/44:ℝ))⌉₊ : ℕ∞) ≤
      Lemmata.ExtendedFormulations.fcLP (-1)
        (fun x w => LPPCP.violation 1 d Q.C (LPPCP.eval Q.B (LPPCP.rhs A b x)) w)
        (fun _ => LPPCP.mix 1 d * (a*c) / (K+1:ℝ)) (fun _ => LPPCP.mix 1 d * h / (K+1:ℝ)) ∧
    (⌈exp (κa'/2*((L*n:ℕ):ℝ)^(41/44:ℝ))⌉₊ : ℕ∞) ≤
      Lemmata.ExtendedFormulations.fcSDP (-1)
        (fun x w => LPPCP.violation 1 d Q.C (LPPCP.eval Q.B (LPPCP.rhs A b x)) w)
        (fun _ => LPPCP.mix 1 d * (a*c) / (K+1:ℝ)) (fun _ => LPPCP.mix 1 d * h / (K+1:ℝ)) := by
  have hg : 0 < (1-ρ)/8 := by linarith
  have hm' : 0 < L*n := hm1
  let Q' := Q.retarget a
  have hsound₀ (x) (w) : LPPCP.mix 1 d * h / (K+1:ℝ) ≤
      LPPCP.violation 1 d Q.C (LPPCP.eval Q.B (LPPCP.rhs A b x)) w := Q.sound x w
  refine ⟨?_, ?_⟩
  · -- linear programs: every row is sound, and the slack is the retargeted output
    have hsound : ∀ x, Lemmata.ExtendedFormulations.IsSoundInstance (-1)
        (fun x w => LPPCP.violation 1 d Q.C (LPPCP.eval Q.B (LPPCP.rhs A b x)) w)
        (fun _ => LPPCP.mix 1 d * h / (K+1:ℝ)) x := by
      intro x s; have := hsound₀ x s; simp only; linarith
    refine LemmataBridge.allRows_fcLP (by norm_num) _ _ _ hsound ?_
    intro I V _ _ _ P
    have hfun : (fun x w => (-1:ℝ) * (LPPCP.mix 1 d * (a*c) / (K+1:ℝ) -
        LPPCP.violation 1 d Q.C (LPPCP.eval Q.B (LPPCP.rhs A b x)) w)) =
        LPPCP.output 1 d Q.C (LPPCP.eval Q.B ∘ LPPCP.rhs A b) (a*c) := by
      funext x w; simp only [LPPCP.output, Function.comp]; ring
    rw [hfun] at P
    have : Nonempty (LPPCP.Assignment (LPPCP.sampleSize (L*n) ((1-ρ)/8)) Q.p K Q.R) :=
      ⟨Q.E (LPPCP.zeroWord _)⟩
    have hlp := P.size (Q'.rank hrank)
    linarith only [hlp, habs, LPPCP.cost_polynomial hm' hg Q'.B]
  · -- semidefinite programs: Theorem 2.4 for the encoded columns, plus the remainder
    have hsound : ∀ x, Lemmata.ExtendedFormulations.IsSoundInstance (-1)
        (fun x w => LPPCP.violation 1 d Q.C (LPPCP.eval Q.B (LPPCP.rhs A b x)) w)
        (fun _ => LPPCP.mix 1 d * h / (K+1:ℝ)) (id x) := by
      intro x s; have := hsound₀ x s; simp only [id]; linarith
    have hmix : (0:ℝ) ≤ (K+1:ℝ) / LPPCP.mix 1 d := by unfold LPPCP.mix; positivity
    let N : LPPCP.Cube (3*n) → LPPCP.Cube (3*n) → ℝ := fun x y =>
      (K+1:ℝ) / LPPCP.mix 1 d *
        LPPCP.output 1 d Q.C (LPPCP.eval Q.B ∘ LPPCP.rhs A b) (a*c) x (Q.E y)
    have hN := (Method.reduction_ranks (τ := -1) (by norm_num)
      (fun x w => LPPCP.violation 1 d Q.C (LPPCP.eval Q.B (LPPCP.rhs A b x)) w)
      (fun _ => LPPCP.mix 1 d * (a*c) / (K+1:ℝ)) (fun _ => LPPCP.mix 1 d * h / (K+1:ℝ)) id
      hsound Q.E (fun _ => (K+1:ℝ) / LPPCP.mix 1 d) (fun _ => 0) (fun _ => hmix)
      (fun _ => le_rfl) N
      (fun x y => by simp only [N, LPPCP.output, Function.comp, id]; ring)).2
    let Rm : LPPCP.Cube (3*n) → LPPCP.Cube (3*n) → ℝ := fun x y =>
      LPPCP.residual Q.B Q.α (LPPCP.xor (LPPCP.rhs A b x) (LPPCP.eval A y))
    have hR : Lemmata.ExtendedFormulations.nonnegRank (Rm : Matrix _ _ ℝ) ≤ LPPCP.cost Q.B :=
      LemmataBridge.rankLE_iff.mp Q.loss
    have hsplit : (fun x y => Q.α * LPPCP.slack (LPPCP.rhs A b) (LPPCP.eval A) (a*η) x y :
        Matrix _ _ ℝ) = (N : Matrix _ _ ℝ) + (Rm : Matrix _ _ ℝ) := by
      funext x y; simp only [N, Rm]; exact Q'.identity x y
    have hsmul : Lemmata.ExtendedFormulations.psdRank
        (LPPCP.slack (LPPCP.rhs A b) (LPPCP.eval A) (a*η) : Matrix _ _ ℝ) ≤
        Lemmata.ExtendedFormulations.psdRank
          (fun x y => Q.α * LPPCP.slack (LPPCP.rhs A b) (LPPCP.eval A) (a*η) x y :
            Matrix _ _ ℝ) := by
      have := HighRate.psdRank_smul (Q.α)⁻¹ (inv_nonneg.mpr Q.pos.le)
        (fun x y => Q.α * LPPCP.slack (LPPCP.rhs A b) (LPPCP.eval A) (a*η) x y : Matrix _ _ ℝ)
      have heq : (LPPCP.slack (LPPCP.rhs A b) (LPPCP.eval A) (a*η) : Matrix _ _ ℝ) =
          (fun x y => (Q.α)⁻¹ * (Q.α * LPPCP.slack (LPPCP.rhs A b) (LPPCP.eval A) (a*η) x y) :
            Matrix _ _ ℝ) := by
        funext x y; field_simp [Q.pos.ne']
      exact (congrArg (fun M : Matrix _ _ ℝ => Lemmata.ExtendedFormulations.psdRank M) heq).le.trans
        this
    apply Lemmata.ExtendedFormulations.enat_le_of_forall_nat
    intro r hrk
    have hchain : Lemmata.ExtendedFormulations.psdRank
        (LPPCP.slack (LPPCP.rhs A b) (LPPCP.eval A) (a*η) : Matrix _ _ ℝ) ≤
        ((r + 1 + LPPCP.cost Q.B : ℕ) : ℕ∞) := by
      refine hsmul.trans ?_
      rw [hsplit]
      refine (Lemmata.ExtendedFormulations.psdRank_add _ _).1.trans ?_
      have h1 : Lemmata.ExtendedFormulations.psdRank (N : Matrix _ _ ℝ) ≤ (r:ℕ∞) + 1 :=
        hN.trans (by gcongr)
      have h2 := (Lemmata.ExtendedFormulations.Proof.psdRank_le_nonnegRank _).trans hR
      push_cast
      exact add_le_add h1 h2
    have hb := hpsd _ hchain
    have hc := LPPCP.cost_polynomial hm' hg Q.B
    have hm3 : (1:ℝ) ≤ ((L*n:ℕ):ℝ)^3 := one_le_pow₀ (by exact_mod_cast hm1)
    have hfin : exp (κa'/2*((L*n:ℕ):ℝ)^(41/44:ℝ)) ≤ r := by
      simp only [Nat.cast_add, Nat.cast_one] at hb
      nlinarith [habs₂, hb, hc, hm3]
    exact_mod_cast Nat.ceil_le.mpr hfin

/-- **Corollary 5.2 of the companion paper, as printed.** For every `0 < ρ < 1` there are
amplifier constants `0 < u < v < 1` (`u = mix 1 d * c / (K+1)`, `v = mix 1 d * h / (K+1)`) and
fixed hosts `A n` (`LPPCP.Amplified`) with `m = L n` equations on `3 n` variables, chosen once
for all `n ≥ N₀`, on which every assignment fails at least the fraction `v` of the quadratic checks,
and such that for every fixed `0 < a ≤ 1` certifying failure at least `a u` needs linear
formulations of size `exp(κ_a m^(41/44))` and semidefinite formulations of size
`exp(κ'_a m^(41/44))` for all large `n`. -/
theorem shrinking_scaled {ρ : ℝ} (hρ : 0 < ρ) (hr : ρ < 1) :
    let γ := (1-ρ)/8
    ∃ (L K d t : ℕ) (c h κ : ℝ) (N₀ : ℕ), 0 < L ∧ 0 < κ ∧
      0 < LPPCP.mix 1 d * c / (K+1:ℝ) ∧
      LPPCP.mix 1 d * c / (K+1:ℝ) < LPPCP.mix 1 d * h / (K+1:ℝ) ∧
      LPPCP.mix 1 d * h / (K+1:ℝ) < 1 ∧
      ∃ A : (n : ℕ) → N₀ ≤ n → LPPCP.Amplified (3*n) (L*n) L (LPPCP.sampleSize (L*n) γ) K d t
          ρ c h (exp (κ*((L*n:ℕ):ℝ)^(41/44:ℝ))),
      ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ κa κa' : ℝ, 0 < κa ∧ 0 < κa' ∧ ∃ N₁ : ℕ,
        ∀ (n : ℕ) (hn : N₀ ≤ n), N₁ ≤ n →
        (⌈exp (κa*((L*n:ℕ):ℝ)^(41/44:ℝ))⌉₊ : ℕ∞) ≤
          Lemmata.ExtendedFormulations.fcLP (-1)
            (fun x w => LPPCP.violation 1 d (A n hn).Q.C
              (LPPCP.eval (A n hn).Q.B (LPPCP.rhs (A n hn).A (A n hn).b x)) w)
            (fun _ => LPPCP.mix 1 d * (a*c) / (K+1:ℝ)) (fun _ => LPPCP.mix 1 d * h / (K+1:ℝ)) ∧
        (⌈exp (κa'*((L*n:ℕ):ℝ)^(41/44:ℝ))⌉₊ : ℕ∞) ≤
          Lemmata.ExtendedFormulations.fcSDP (-1)
            (fun x w => LPPCP.violation 1 d (A n hn).Q.C
              (LPPCP.eval (A n hn).Q.B (LPPCP.rhs (A n hn).A (A n hn).b x)) w)
            (fun _ => LPPCP.mix 1 d * (a*c) / (K+1:ℝ)) (fun _ => LPPCP.mix 1 d * h / (K+1:ℝ)) := by
  intro γ
  have hg : 0 < γ := by unfold γ; linarith
  obtain ⟨K, d, t, c, h, h₁, h₂, h₃, reduce⟩ := LPPCP.amplify_linear hρ hr
  obtain ⟨L, κ₀, S, D, hL, hκ₀, hgood, -⟩ :=
    FixedHost.Rank.linked_families (δ := 1/4) (by norm_num) (by norm_num)
  have ht : Tendsto (fun n : ℕ => L*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hL) tendsto_id
  -- the constants of the hosts, at `a = 1`
  obtain ⟨c', hc', M₀, hnear⟩ := near_rank (a := 1/22) (ρ := 1*ρ) (κ := κ₀) (by norm_num)
    (by norm_num) (by linarith) (by linarith) hκ₀
  have habs := LPPCP.exponential_absorbs (by norm_num : (0:ℝ) < 41/44) hc'
    (by positivity : (0:ℝ) < 7+128/γ^4)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hgood.and ((ht.eventually habs).and
    ((ht.eventually (eventually_ge_atTop (max 1 M₀))).and
      (ht.eventually (LPPCP.near_bounds (a := 1/22) (δ := 1/4) (by norm_num) (by norm_num)
        (by norm_num))))))
  -- per `n ≥ N₀`: a set of far rows of size `e` and a reduction
  have hT : ∀ n, N₀ ≤ n → ∃ T : Finset (Fin (L*n)),
      T ⊆ D n ∧ T.card = LPPCP.nearDistance (1/22) (L*n) := by
    intro n hn
    obtain ⟨hG, -, -, hk⟩ := hN₀ n hn
    have hle : LPPCP.nearDistance (1/22) (L*n) ≤ (D n).card := by
      have h1 : (LPPCP.nearDistance (1/22) (L*n) : ℝ) < (1/4)*((L*n:ℕ):ℝ) := hk.2.2
      have h2 := hG.far
      have : (LPPCP.nearDistance (1/22) (L*n) : ℝ) < (D n).card := by linarith
      exact_mod_cast this.le
    exact Finset.exists_subset_card_eq hle
  choose T hTD hTc using hT
  have hmin (n : ℕ) (hn : N₀ ≤ n) :
      LPPCP.Minimum (S n) (FixedHost.Rank.word (T n hn)) (LPPCP.nearDistance (1/22) (L*n)) := by
    have hdist := (hN₀ n hn).1.nearest (T n hn) (hTD n hn)
    rw [hTc n hn] at hdist
    exact minimum_of_distance hdist
  have hQ (n : ℕ) (hn : N₀ ≤ n) : Nonempty (LPPCP.Reduction
      (LPPCP.rhs (S n) (FixedHost.Rank.word (T n hn))) (LPPCP.eval (S n))
      (ρ*(LPPCP.nearDistance (1/22) (L*n) / ((L*n:ℕ):ℝ))) (LPPCP.sampleSize (L*n) γ)
      K d t c h) := by
    obtain ⟨-, -, hm, hk⟩ := hN₀ n hn
    have hm1 : 1 ≤ L*n := le_of_max_le_left hm
    have hmr : (0:ℝ) < ((L*n:ℕ):ℝ) := by exact_mod_cast hm1
    set δ := (LPPCP.nearDistance (1/22) (L*n) : ℝ) / ((L*n:ℕ):ℝ)
    have he : δ*((L*n:ℕ):ℝ) = LPPCP.nearDistance (1/22) (L*n) := div_mul_cancel₀ _ hmr.ne'
    have hδ' : δ ≤ 1 := by
      have : (LPPCP.nearDistance (1/22) (L*n) : ℝ) < (1/4)*((L*n:ℕ):ℝ) := hk.2.2
      exact (div_le_one hmr).mpr (by linarith)
    have hsep (x y) : δ ≤ LPPCP.dist (LPPCP.rhs (S n) (FixedHost.Rank.word (T n hn)) x)
        (LPPCP.eval (S n) y) / ((L*n:ℕ):ℝ) :=
      (le_div_iff₀ hmr).mpr (he.trans_le (((hmin n hn).translate x).1 y))
    exact reduce _ (S n) hm1 (by rw [he]; exact hk.1) hδ' hsep
  let Q (n : ℕ) (hn : N₀ ≤ n) := Classical.choice (hQ n hn)
  -- the source facts of a host
  have hsrc (n : ℕ) (hn : N₀ ≤ n) : ∃ d₀ : ℕ, κ₀ * ((L*n : ℕ) : ℝ) ≤ d₀ ∧
      FixedHost.Rank.IndependentTo (S n) (2*d₀) := (hN₀ n hn).1.independent
  have hrad (n : ℕ) : FixedHost.Rank.radiusAt ((L*n:ℕ):ℝ) (1/22) =
      LPPCP.nearDistance (1/22) (L*n) := rfl
  -- the hosts, with the bound at `a = 1` for linear programs
  have hhard (n : ℕ) (hn : N₀ ≤ n) : ∀ {I V : Type} [Fintype I] [AddCommGroup V] [Module ℝ V],
      LPPCP.Formulation (LPPCP.output 1 d (Q n hn).C
        (LPPCP.eval (Q n hn).B ∘ LPPCP.rhs (S n) (FixedHost.Rank.word (T n hn))) c) I V →
      exp (c'/2*((L*n:ℕ):ℝ)^(41/44:ℝ)) ≤ Fintype.card I := by
    intro I V _ _ _ P
    obtain ⟨-, habs', hm, -⟩ := hN₀ n hn
    have hm1 : 1 ≤ L*n := le_of_max_le_left hm
    obtain ⟨d₀, hd₀, hu⟩ := hsrc n hn
    have hsb := source_bounds (a := 1) (ρ := ρ) (c₂ := 0) (M₂ := 0) (S n)
      (FixedHost.Rank.word (T n hn)) hd₀ hu (hrad n) hnear
      (fun I V _ _ _ _ _ _ S d _ _ b J _ _ => by
        have : (0:ℝ) ≤ Fintype.card J := Nat.cast_nonneg _
        simp only [zero_mul, Real.exp_zero]; linarith) hm1
      (le_of_max_le_right hm) (Nat.zero_le _)
    have hrank := hsb.1
    rw [one_mul] at hrank
    have : Nonempty (LPPCP.Assignment (LPPCP.sampleSize (L*n) γ) (Q n hn).p K (Q n hn).R) :=
      ⟨(Q n hn).E (LPPCP.zeroWord _)⟩
    have hlp := P.size ((Q n hn).rank hrank)
    linarith only [hlp, habs', LPPCP.cost_polynomial hm1 hg (Q n hn).B]
  refine ⟨L, K, d, t, c, h, c'/2, N₀, hL, by positivity, h₁, h₂, h₃,
    fun n hn => ⟨S n, ⟨(hN₀ n hn).1.triple, (hN₀ n hn).1.regular, (hN₀ n hn).1.simple⟩,
      FixedHost.Rank.word (T n hn), hmin n hn, Q n hn, hhard n hn⟩, ?_⟩
  intro a ha ha1
  -- the constants at the shift `a ρ`
  obtain ⟨ca, hca, Ma, hneara⟩ := near_rank (a := 1/22) (ρ := a*ρ) (κ := κ₀) (by norm_num)
    (by norm_num) (by positivity) (by nlinarith) hκ₀
  obtain ⟨ca₂, hca₂, Ma₂, hneara₂⟩ := near_rank_psd (a := 1/22) (ρ := a*ρ) (κ := κ₀)
    (by norm_num) (by norm_num) (by positivity) (by nlinarith) hκ₀
  have habsa := LPPCP.exponential_absorbs (by norm_num : (0:ℝ) < 41/44) hca
    (by positivity : (0:ℝ) < 7+128/γ^4)
  have habsa₂ := LPPCP.exponential_absorbs (by norm_num : (0:ℝ) < 41/44) hca₂
    (by positivity : (0:ℝ) < 10+128/γ^4)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((ht.eventually habsa).and ((ht.eventually habsa₂).and
    (ht.eventually (eventually_ge_atTop (max Ma Ma₂)))))
  refine ⟨ca/2, ca₂/2, by positivity, by positivity, N₁, fun n hn hn1 => ?_⟩
  obtain ⟨hA, hA₂, hMa⟩ := hN₁ n hn1
  obtain ⟨-, -, hm, -⟩ := hN₀ n hn
  have hm1 : 1 ≤ L*n := le_of_max_le_left hm
  obtain ⟨d₀, hd₀, hu⟩ := hsrc n hn
  have hsb := source_bounds (a := a) (ρ := ρ) (S n) (FixedHost.Rank.word (T n hn)) hd₀ hu
    (hrad n) hneara hneara₂ hm1 (le_of_max_le_left hMa) (le_of_max_le_right hMa)
  exact host_bounds hρ hr (S n) (FixedHost.Rank.word (T n hn)) (Q n hn) hm1 hsb.1 hsb.2 hA hA₂

end Paper

end Lemmata.BoundedIndependence

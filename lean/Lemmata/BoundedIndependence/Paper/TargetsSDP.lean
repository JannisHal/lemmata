module

public import Lemmata.BoundedIndependence.Paper.Transfer
public import Lemmata.BoundedIndependence.Paper.Targets
public import Mathlib

/-!
# Further targets, linear and semidefinite (Theorem 10.1 of the companion paper)

Every target problem of the conflict host of an amplified host has, on the encoded solutions, a
slack that is a positive multiple of the fraction of failed checks minus the threshold. So each
is a `Paper.Target` of the amplified host, and `Paper.amplified_targets` gives its linear and
semidefinite lower bounds.
-/

@[expose] public section

namespace Lemmata.BoundedIndependence
open Filter Finset Real Lemmata.ExtendedFormulations
open scoped Classical

namespace Paper
open LPPCP LPPCP.Conflict LPPCP.Quadratic

section
variable {n m L M K d t : ℕ} {ρ c s H : ℝ}

lemma output_eq (A : Amplified n m L M K d t ρ c s H) (hM : 0 < M)
    (x : Cube n) (w : Assignment M A.Q.p K A.Q.R) :
    output 1 d A.Q.C (eval A.Q.B ∘ rhs A.A A.b) c x w =
      (targetHost A hM).bad x (assignment w) - mix 1 d * c / (K+1:ℝ) := by
  rw [targetHost, compiled_eq]; rfl

/-- A target given on the assignments of the conflict host. -/
noncomputable def hostTarget (A : Amplified n m L M K d t ρ c s H) (hM : 0 < M)
    {Inst Sol : Type} (τ : ℝ) (val : Inst → Sol → ℝ) (C Sd : Inst → ℝ) (f : Cube n → Inst)
    (W : (Var M A.Q.p K A.Q.R → Bool) → Sol) (μ : ℝ) (hμ : 0 < μ) (hτ : τ ≠ 0)
    (hsound : ∀ x, IsSoundInstance τ val Sd (f x))
    (hid : ∀ x y, τ * (C (f x) - val (f x) (W y)) =
      μ * ((targetHost A hM).bad x y - mix 1 d * c / (K+1:ℝ))) :
    Target A Inst Sol where
  τ := τ
  val := val
  C := C
  Sd := Sd
  f := f
  W := W ∘ assignment
  lam := μ⁻¹
  σ := fun _ => 0
  ne := hτ
  lam_nn := inv_nonneg.mpr hμ.le
  σ_nn := fun _ => le_rfl
  sound := hsound
  exact := fun x w => by
    have h1 := hid x (assignment w)
    rw [output_eq A hM]
    show _ = μ⁻¹ * (τ * (C (f x) - val (f x) (W (assignment w)))) + 0
    rw [h1, add_zero, ← mul_assoc, inv_mul_cancel₀ hμ.ne', one_mul]
end

/-- **Theorem 10.1 of the companion paper, linear and semidefinite.** For every `0 < ρ < 1` there
are amplifier constants `0 < u < v < 1` (`u = mix 1 d * c / (K+1)`, `v = mix 1 d * s / (K+1)`)
and, for all large `n`, fixed conflict hosts `D` of amplified hosts with `m = L n` equations, on
which the following problems need linear formulations of size `exp(κ m^(41/44))` and
semidefinite formulations of size `exp(κ' m^(41/44))`, at the factor `α = 1 + (v-u)/8` (the ratio
of the two guarantees) for binary-weight independent set, clique, vertex cover, frequency-two set
cover and pair hitting set, and at the factor `α' = (8-u)/(8-v)` for Max-3-SAT on the `8Q`
clauses of the host, unweighted and with binary weights. Here `J` indexes the `Q` checks. -/
theorem further_targets_sdp {ρ : ℝ} (hρ : 0 < ρ) (hr : ρ < 1) :
    let γ := (1-ρ)/8
    ∃ (L K d t : ℕ) (c s κ κ' : ℝ), 0 < L ∧ 0 < κ ∧ 0 < κ' ∧
      0 < mix 1 d*c/(K+1:ℝ) ∧ mix 1 d*c/(K+1:ℝ) < mix 1 d*s/(K+1:ℝ) ∧
      mix 1 d*s/(K+1:ℝ) < 1 ∧ ∀ᶠ n : ℕ in atTop,
      ∃ (A : Amplified (3*n) (L*n) L (sampleSize (L*n) γ) K d t ρ c s
          (exp (κ*((L*n:ℕ):ℝ)^(41/44:ℝ))))
        (hM : 0 < sampleSize (L*n) γ),
        let D := targetHost A hM
        let u := mix 1 d*c/(K+1:ℝ)
        let v := mix 1 d*s/(K+1:ℝ)
        let α := 1 + (v-u)/8
        let α' := (8-u)/(8-v)
        let q := (Fintype.card (Checks (sampleSize (L*n) γ) K A.Q.R 1 d) : ℝ)
        let B := (⌈exp (κ*((L*n:ℕ):ℝ)^(41/44:ℝ))⌉₊ : ℕ∞)
        let B' := (⌈exp (κ'*((L*n:ℕ):ℝ)^(41/44:ℝ))⌉₊ : ℕ∞)
        -- independent set, clique and vertex cover on the conflict graph `D.graph`
        (B ≤ fcLP 1 (fun x (I : D.Stable) => D.profit x I.val) (fun _ => q*(1-u))
            (fun _ => q*(1-u)/α) ∧
          B' ≤ fcSDP 1 (fun x (I : D.Stable) => D.profit x I.val) (fun _ => q*(1-u))
            (fun _ => q*(1-u)/α)) ∧
        (B ≤ fcLP 1 (fun x (I : D.Clique) => D.profit x I.val) (fun _ => q*(1-u))
            (fun _ => q*(1-u)/α) ∧
          B' ≤ fcSDP 1 (fun x (I : D.Clique) => D.profit x I.val) (fun _ => q*(1-u))
            (fun _ => q*(1-u)/α)) ∧
        (B ≤ fcLP (-1) (fun x (I : D.Cover) => D.profit x I.val)
            (fun x => (∑ a, D.price x a) - q*(1-u)) (fun x => α*((∑ a, D.price x a) - q*(1-u))) ∧
          B' ≤ fcSDP (-1) (fun x (I : D.Cover) => D.profit x I.val)
            (fun x => (∑ a, D.price x a) - q*(1-u)) (fun x => α*((∑ a, D.price x a) - q*(1-u)))) ∧
        -- frequency-two set cover and pair hitting set
        (B ≤ fcLP (-1) (fun x (S : Subtype D.Covers) => D.profit x S.val)
            (fun x => (∑ a, D.price x a) - q*(1-u)) (fun x => α*((∑ a, D.price x a) - q*(1-u))) ∧
          B' ≤ fcSDP (-1) (fun x (S : Subtype D.Covers) => D.profit x S.val)
            (fun x => (∑ a, D.price x a) - q*(1-u)) (fun x => α*((∑ a, D.price x a) - q*(1-u)))) ∧
        (B ≤ fcLP (-1) (fun x (S : Subtype D.Hits) => D.profit x S.val)
            (fun x => (∑ a, D.price x a) - q*(1-u)) (fun x => α*((∑ a, D.price x a) - q*(1-u))) ∧
          B' ≤ fcSDP (-1) (fun x (S : Subtype D.Hits) => D.profit x S.val)
            (fun x => (∑ a, D.price x a) - q*(1-u)) (fun x => α*((∑ a, D.price x a) - q*(1-u)))) ∧
        -- Max-3-SAT, unweighted and with binary weights
        (B ≤ fcLP 1 D.sat (fun _ => q*(8-u)) (fun _ => q*(8-u)/α') ∧
          B' ≤ fcSDP 1 D.sat (fun _ => q*(8-u)) (fun _ => q*(8-u)/α')) ∧
        (B ≤ fcLP 1 D.weighted (fun x => (∑ a, D.weight x a) - q*u)
            (fun x => ((∑ a, D.weight x a) - q*u)/α') ∧
          B' ≤ fcSDP 1 D.weighted (fun x => (∑ a, D.weight x a) - q*u)
            (fun x => ((∑ a, D.weight x a) - q*u)/α')) := by
  intro γ
  have hg : 0 < γ := by unfold γ; linarith
  obtain ⟨L, K, d, t, c, s, κ, κ', hL, hκ, hκ', hc, hcs, hs, h⟩ := amplified_targets hρ hr
  refine ⟨L, K, d, t, c, s, κ, κ', hL, hκ, hκ', hc, hcs, hs, ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with n hn h₁
  obtain ⟨A, hT⟩ := hn
  have hM : 0 < sampleSize (L*n) γ := sampleSize_pos (Nat.mul_pos hL h₁) hg
  refine ⟨A, hM, ?_⟩
  intro D u v α α' q B B'
  have hR := A.Q.tapes
  have : Nonempty (Checks (sampleSize (L*n) γ) K A.Q.R 1 d) :=
    Fintype.card_pos_iff.mp (by rw [checks_card]; positivity)
  have hq : 0 < q := by simp only [q]; exact_mod_cast Fintype.card_pos
  have hα : 0 < α := by simp only [α]; linarith
  have hα' : 0 < α' := by simp only [α']; exact div_pos (by linarith) (by linarith)
  -- the soundness facts of the targets
  have ha := application A hM hc hcs hs
  have he : Requires (output 1 d A.Q.C (eval A.Q.B ∘ rhs A.A A.b) c)
      (Real.exp (κ*((L*n:ℕ):ℝ)^(41/44:ℝ))) := fun _ _ _ _ _ => A.hard
  have hcl : D.Clauses u v (Real.exp (κ*((L*n:ℕ):ℝ)^(41/44:ℝ))) := by
    refine Host.clauses _ ?_ (cost A hM) hcs hs
    refine Bases.RS.rescale he assignment (by norm_num : (0:ℝ) < 1) ?_
    intro x w; rw [one_mul, output_eq A hM]
  have hst : D.Sets u v (Real.exp (κ*((L*n:ℕ):ℝ)^(41/44:ℝ))) := Host.sets _ ha
  -- the exact identities on the encoded solutions
  have hstable (x : Cube (3*n)) (y : Var (sampleSize (L*n) γ) A.Q.p K A.Q.R → Bool) :
      (1:ℝ) * (q*(1-u) - D.profit x (D.encode y).val) = q * (D.bad x y - u) := by
    rw [D.exact]; simp only [q]; ring
  have hcover (x : Cube (3*n)) (y : Var (sampleSize (L*n) γ) A.Q.p K A.Q.R → Bool) :
      (-1:ℝ) * (((∑ a, D.price x a) - q*(1-u)) - D.profit x (D.toCover (D.encode y)).val) =
        q * (D.bad x y - u) := by
    have h1 : D.profit x (D.toCover (D.encode y)).val - ((∑ a, D.price x a) - q*(1-u)) =
        q*(1-u) - D.profit x (D.encode y).val := D.complement x u (D.encode y).val
    have h2 := D.exact x y
    simp only [q] at h1 h2 ⊢; linarith
  have hvals (x : Cube (3*n)) (y : Var (sampleSize (L*n) γ) A.Q.p K A.Q.R → Bool) :=
    D.values x y
  -- the soundness of each target
  have sStable : ∀ x, IsSoundInstance 1 (fun x (I : D.Stable) => D.profit x I.val)
      (fun _ => q*(1-u)/α) x := by
    intro x I; simp only [one_mul]; rw [le_div_iff₀ hα, mul_comm]; exact ha.max x I
  have sClique : ∀ x, IsSoundInstance 1 (fun x (I : D.Clique) => D.profit x I.val)
      (fun _ => q*(1-u)/α) x := by
    intro x I; simp only [one_mul]; rw [le_div_iff₀ hα, mul_comm]; exact ha.clique x I
  have sCover : ∀ x, IsSoundInstance (-1) (fun x (I : D.Cover) => D.profit x I.val)
      (fun x => α*((∑ a, D.price x a) - q*(1-u))) x := by
    intro x I; have := ha.min x I; simp only [α, q, u, v] at this ⊢; linarith
  have sCovers : ∀ x, IsSoundInstance (-1) (fun x (S : Subtype D.Covers) => D.profit x S.val)
      (fun x => α*((∑ a, D.price x a) - q*(1-u))) x := by
    intro x S; have := hst.1 x S.val (.inl S.property); simp only [α, q, u, v] at this ⊢; linarith
  have sHits : ∀ x, IsSoundInstance (-1) (fun x (S : Subtype D.Hits) => D.profit x S.val)
      (fun x => α*((∑ a, D.price x a) - q*(1-u))) x := by
    intro x S; have := hst.1 x S.val (.inr S.property); simp only [α, q, u, v] at this ⊢; linarith
  have sSat : ∀ x, IsSoundInstance 1 D.sat (fun _ => q*(8-u)/α') x := by
    intro x w; simp only [one_mul]; rw [le_div_iff₀ hα', mul_comm]; exact hcl.2.1 x w
  have sWeighted : ∀ x, IsSoundInstance 1 D.weighted
      (fun x => ((∑ a, D.weight x a) - q*u)/α') x := by
    intro x w; simp only [one_mul]; rw [le_div_iff₀ hα', mul_comm]; exact hcl.2.2.1 x w
  -- the covers of the encoded solutions
  refine ⟨hT (hostTarget A hM 1 _ _ _ id D.encode q hq one_ne_zero sStable hstable),
    hT (hostTarget A hM 1 _ _ _ id (D.toClique ∘ D.encode) q hq one_ne_zero sClique hstable),
    hT (hostTarget A hM (-1) _ _ _ id (D.toCover ∘ D.encode) q hq (by norm_num) sCover hcover),
    hT (hostTarget A hM (-1) _ _ _ id
      (fun y => ⟨(D.toCover (D.encode y)).val, (D.covers_iff _).mpr (D.toCover (D.encode y)).property⟩)
      q hq (by norm_num) sCovers
      hcover),
    hT (hostTarget A hM (-1) _ _ _ id
      (fun y => ⟨(D.toCover (D.encode y)).val,
        (D.hits_iff _).mpr ((D.covers_iff _).mpr (D.toCover (D.encode y)).property)⟩) q hq
      (by norm_num) sHits hcover),
    hT (hostTarget A hM 1 _ _ _ id id q hq one_ne_zero sSat
      (fun x y => by
        have h3 := (hvals x y).1
        simp only [id, D, q, u] at h3 ⊢; rw [h3]; ring)),
    hT (hostTarget A hM 1 _ _ _ id id q hq one_ne_zero sWeighted
      (fun x y => by
        have h3 := (hvals x y).2
        simp only [id, D, q, u] at h3 ⊢; rw [h3]; ring))⟩

end Paper

end Lemmata.BoundedIndependence

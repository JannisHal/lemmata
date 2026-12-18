module

public import Lemmata.BoundedIndependence.LPPCP.Amplifier
public import Lemmata.BoundedIndependence.LPPCP.Sampler

/-! A reusable gap reduction for fixed evaluation maps. It returns an exact identity,
not just a lower bound. The only verifier input concerns the *column image*, never
the varying right-hand sides or the source LP. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

namespace LPPCP
variable {X Y : Type} {n m M K d t : ℕ} {u : X → Cube m} {v : Y → Cube m}
  {ρ δ η ξ c h : ℝ}

/-- `t` bounds both the proof length and the number of equiprobable random tapes.
All parities `B` are allowed; their number of rows `M` is fixed. -/
def Verifiers (v : Y → Cube m) (M K t : ℕ) (ε ξ : ℝ) : Prop :=
  ∀ B : System m M, ∃ (p R : ℕ) (C : Tests M p K R),
    0 < R ∧ p+R ≤ (M+1)^t ∧ Proximity C (eval B ∘ v) ε ξ

/-- PCPP interface specialized to binary linear images, proved by `linear_pcpp`
in `Proximity.Parity`. Its predicates are compiled to constant-size NAND circuits. -/
def LinearPCPP : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (ξ : ℝ) (K t : ℕ), 0 < ξ ∧
    ∀ {n m M : ℕ}, 0 < M → ∀ A : System n m, Verifiers (eval A) M K t ε ξ

lemma choose_mix (hξ : 0 < ξ) : ∃ d : ℕ, mix 1 d * h ≤ (1-mix 1 d)*ξ := by
  obtain ⟨d,hd⟩ := exists_nat_gt (h/ξ)
  refine ⟨d,?_⟩
  rw [div_lt_iff₀ hξ] at hd
  unfold mix; push_cast; field_simp; linarith

/-- The target uses one fixed test family, the only varying bits being `B (u x)`.
The map `E` of solutions is chosen once for all rows. -/
structure Reduction (u : X → Cube m) (v : Y → Cube m) (η : ℝ) (M K d t : ℕ) (c h : ℝ) where
  B : System m M
  p : ℕ
  R : ℕ
  C : Tests M p K R
  tapes : 0 < R
  size : p+R ≤ (M+1)^t
  E : Y → Assignment M p K R
  α : ℝ
  pos : 0 < α
  calibrated : α * η = c
  sound : ∀ x w, mix 1 d * h / (K+1:ℝ) ≤ violation 1 d C (eval B (u x)) w
  identity : ∀ x y, α * slack u v η x y =
    ((K+1:ℝ) / mix 1 d) * output 1 d C (eval B ∘ u) c x (E y) + residual B α (xor (u x) (v y))
  loss : RankLE (fun x y => residual B α (xor (u x) (v y))) (cost B)

namespace Reduction
variable (Q : Reduction u v η M K d t c h)

theorem rank {L : ℝ} (hr : RankLB (slack u v η) L) :
    RankLB (output 1 d Q.C (eval Q.B ∘ u) c) (L-cost Q.B) :=
  transfer Q.E Q.pos (by unfold mix; positivity) Q.identity Q.loss hr

/-- Any target formulation gives a source formulation with at most `cost Q.B`
additional inequalities, for *every* shift `η' ≤ η`. The extra variables are
nonnegative scalar coordinates, and their count equals the additive cost used. -/
theorem pullback {I V : Type} [AddCommGroup V] [Module ℝ V] {η' : ℝ} (hη : η' ≤ η)
    (P : Formulation (output 1 d Q.C (eval Q.B ∘ u) c) I V) :
    ∃ (J : Type) (_ : Fintype J), Fintype.card J ≤ cost Q.B ∧
      Nonempty (Formulation (slack u v η') (I ⊕ J) (V × (J → ℝ))) := by
  obtain ⟨J,inst,hJ,⟨F⟩⟩ := Q.loss
  refine ⟨J,inst,hJ,P.pullback Q.E F Q.pos
    (show 0 ≤ (K+1:ℝ) / mix 1 d by unfold mix; positivity)
    (mul_nonneg Q.pos.le (sub_nonneg.mpr hη)) ?_⟩
  intro x y; rw [← Q.identity]; unfold slack; ring
end Reduction

/-- A fixed evaluation map need not be linear. The verifier requirement is
isolated on `eval B ∘ v`; no verifier for a predicate involving `u x` is needed. -/
theorem fixed_evaluation (hm : 0 < m) (hρ : 0 < ρ) (hr : ρ < 1)
    (hd : 1 ≤ δ*m) (hd' : δ ≤ 1) (hsep : ∀ x y, δ ≤ dist (u x) (v y) / m)
    (hω : mix 1 d * h ≤ (1-mix 1 d)*ξ) :
    let γ := (1-ρ)/8
    let s := γ-2*γ^2
    let c := (1+γ)*γ*ρ
    Verifiers v (sampleSize m γ) K t (s-h) ξ →
      Nonempty (Reduction u v (ρ*δ) (sampleSize m γ) K d t c h) := by
  intro γ s c hver
  have hg : 0 < γ := by unfold γ; linarith
  have hg' : γ ≤ 1/8 := by unfold γ; linarith
  have hδ : 0 < δ := pos_of_mul_pos_left (by linarith : 0 < δ*m) (by positivity)
  let α := (1+γ)*γ/δ
  have hα : 0 < α := by unfold α; positivity
  have hM := sampleSize_pos hm hg
  obtain ⟨B,hB⟩ := sampler_exists hm hg hg' hd hd' le_rfl
  obtain ⟨p,R,C,hR,hsize,hC⟩ := hver B
  choose π hπ using hC.complete
  let E := fun y => honest C (eval B (v y)) (π y)
  have hs := proximity_sound (U := eval B ∘ u) (by decide : 0 < 1) hM hR hC hω (hB.sound hsep)
  have he : α*(ρ*δ) = c := by unfold α c; field_simp
  refine ⟨⟨B,p,R,C,hR,hsize,E,α,hα,he,hs,?_,residual_rank hB.sparse u v⟩⟩
  intro x y
  have hw : 0 < mix 1 d := by unfold mix; positivity
  have hπ' : rejection C (eval B (v y)) (π y) = 0 := hπ y
  rw [slack,parity_identity B,he]
  simp only [output,E,Function.comp_apply,violation_honest (by decide : 0 < 1) hM hR,hπ',
    mul_zero,add_zero,← sub_div,← mul_sub]
  field_simp

/-- Uniform amplification for *any* fixed binary linear evaluation map, arbitrary
rows, and `1/m ≤ δ ≤ 1`. Use `Reduction.pullback` at any shift `η ≤ ρ*δ`.
The output thresholds and size exponent are independent of all input dimensions. -/
theorem linear_amplification (pcpp : LinearPCPP) (hρ : 0 < ρ) (hr : ρ < 1) :
    let γ := (1-ρ)/8
    ∃ (K d t : ℕ) (c h : ℝ),
      0 < mix 1 d * c / (K+1:ℝ) ∧ mix 1 d * c / (K+1:ℝ) < mix 1 d * h / (K+1:ℝ) ∧
      mix 1 d * h / (K+1:ℝ) < 1 ∧ ∀ {X : Type} {n m : ℕ} {δ : ℝ},
      ∀ (u : X → Cube m) (A : System n m), 0 < m → 1 ≤ δ*m → δ ≤ 1 →
      (∀ x y, δ ≤ dist (u x) (eval A y) / m) →
      Nonempty (Reduction u (eval A) (ρ*δ) (sampleSize m γ) K d t c h) := by
  intro γ
  have hg : 0 < γ := by unfold γ; linarith
  have hg' : γ ≤ 1/8 := by unfold γ; linarith
  let c := (1+γ)*γ*ρ
  let s := γ-2*γ^2
  let h := (c+s)/2
  have hc : 0 < c := by unfold c; positivity
  have hcs : c < s := by simpa [c,s,γ] using (parity_gap hρ hr one_pos).2.2.2.1
  have hs : s < 1 := by unfold s; nlinarith
  obtain ⟨ξ,K,t,hξ,hver⟩ := pcpp (s-h) (by unfold h; linarith)
  obtain ⟨d,hd⟩ := choose_mix (h := h) hξ
  obtain ⟨h₁,h₂,h₃⟩ := amplified_thresholds (d := d) (K := K) (by decide : 0 < 1) hc
    (by unfold h; linarith : c < h) (by unfold h; linarith)
  refine ⟨K,d,t,c,h,h₁,h₂,h₃,?_⟩
  intro X n m δ u A hm hδ hδ' hsep
  exact fixed_evaluation hm hρ hr hδ hδ' hsep hd (hver (sampleSize_pos hm hg) A)
end LPPCP

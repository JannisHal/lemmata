module

public import Lemmata.RelativeNash.Core
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Arithmetic of the sequential monitoring game.  The interface starts with
the actual loss budgets, including the sum of loss on regular second actions.
It does not assume any upper bound on the best responses, a lower bound on
the regular mass, or an individual best response in the support. -/

noncomputable section
namespace Lemmata.RelativeNash.Monitor
open Finset

/-- Loss for any subset of outcomes, with the same global comparator. -/
theorem subset_loss {I : Type} [Fintype I] (w v : I → ℝ) (S : Finset I)
    {V R U : ℝ} (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, v i ≤ V)
    (hu : ∀ i ∈ S, v i ≤ U)
    (hr : ∑ i, w i * (V - v i) ≤ R) :
    (∑ i ∈ S, w i) * (V - U) ≤ R := by
  rw [sum_mul]
  refine le_trans (sum_le_sum (fun i hi =>
    mul_le_mul_of_nonneg_left (sub_le_sub_left (hu i hi) V) (hw i))) ?_
  exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun i _ _ => mul_nonneg (hw i) (sub_nonneg.mpr (hv i)))) hr

/-- Later monitors can mark more labels. The error that survives all the
monitors is proportional to the guard mass D, apart from additive regret. -/
theorem catch_bound (m : ℕ → ℝ) (s : ℕ) {ρ a δ D p : ℝ}
    (hρ : 0 ≤ ρ) (hr : ρ ≤ 1/4096) (ha : 0 < a) (hd : 0 ≤ δ) (hD : 0 ≤ D)
    (h₀ : m 0 ≤ p * D)
    (hstep : ∀ i < s, m (i+1) ≤ ρ * m i + 3*a/64 * 4^(s-(i+1)) * D + δ) :
    m s ≤ (ρ^s * p + 25*a/512) * D + 2*δ := by
  have hi (i : ℕ) (his : i ≤ s) :
      m i ≤ (ρ^i * p + 25*a/512 * 4^(s-i)) * D + 2*δ := by
    induction i with
    | zero =>
      rw [pow_zero]
      linarith only [h₀, hd, show 0 ≤ a * 4^(s-0) * D by positivity]
    | succ i ih =>
      have lt : i < s := his
      have hw := mul_le_mul_of_nonneg_left (ih (Nat.le_of_lt lt)) hρ
      rw [show s-i = s-(i+1)+1 by omega, pow_succ (4:ℝ)] at hw
      rw [pow_succ ρ]
      have hR : ρ ≤ 1/100 := by linarith
      have hk : 0 ≤ a * 4^(s-(i+1)) * D := by positivity
      linarith only [hstep i lt, hw, mul_le_mul_of_nonneg_right hR hk,
        mul_le_mul_of_nonneg_right hR hd, hd, hk]
  simpa only [Nat.sub_self, pow_zero, mul_one] using hi s le_rfl

/-- p is the heaviest first-player label, q the regular second mass at
the same label, u the opening probability there. Q is total regular mass,
M the probability of an uncaught guard match, and r represents ρ^s. -/
structure Budget (ρ r a p q u Q M V W : ℝ) : Prop where
  ρ0 : 0 ≤ ρ
  ρ1 : ρ ≤ 1/4096
  r0 : 0 ≤ r
  r1 : r ≤ ρ
  r2 : r * ρ ≤ a / 128
  a0 : 0 < a
  p0 : 0 ≤ p
  q0 : 0 ≤ q
  Q1 : Q ≤ 1
  first : 3*a/4 ≤ V
  second : 3*a/4 ≤ W
  guardCap : 8*u*p ≤ W
  firstLoss : p * (V - u*(a+q)) ≤ 5/4*ρ*V
  regularLoss : Q * (W - a - W/8) ≤ 5/4*ρ*W
  labelLoss : q * (W - u*a - W/8) ≤ 5/4*ρ*W
  secondTotal : (1-5/4*ρ)*W ≤ Q*W + 8*M
  monitor : 8*M ≤ 8*(r*p + 25*a/512)*(1-Q) + ρ*a/8
  firstTotal : (1-5/4*ρ)*V ≤ a + W/8

variable {ρ r a p q u Q M V W : ℝ}

/-- Bound only the residual peak r p. A label with low opening probability
attracts little regular second mass, even if its first mass is very large. -/
theorem peak (h : Budget ρ r a p q u Q M V W) : 8*r*p ≤ 7/50 * W := by
  have hW : 0 < W := by linarith only [h.second,h.a0]
  have hV : 0 < V := by linarith only [h.first,h.a0]
  have hr : r ≤ 1/4096 := h.r1.trans h.ρ1
  by_cases hu : 1/4 ≤ u
  · have hp : p ≤ W/2 := by linarith only [h.guardCap, mul_le_mul_of_nonneg_right hu h.p0]
    linarith only [mul_le_mul_of_nonneg_left hp h.r0, mul_le_mul_of_nonneg_right hr hW.le, hW]
  have hq : q ≤ 3*ρ := by
    have hu' : W/2 ≤ W-u*a-W/8 := by
      linarith only [mul_le_mul_of_nonneg_right (le_of_not_ge hu) h.a0.le,h.second,h.a0]
    apply le_of_mul_le_mul_right _ hW
    linarith only [mul_le_mul_of_nonneg_left hu' h.q0, h.labelLoss, mul_nonneg h.ρ0 hW.le]
  have hp : p*V ≤ 5/4*ρ*V + W/8*(a+3*ρ) := by
    linarith only [h.firstLoss, mul_le_mul_of_nonneg_right h.guardCap (add_nonneg h.a0.le h.q0),
      mul_le_mul_of_nonneg_left hq hW.le]
  have ha : a ≤ 4/3*V := by linarith only [h.first]
  have hm : r*ρ ≤ W/96 := by linarith only [h.r2,h.second]
  have hn : r*ρ ≤ V/96 := by linarith only [h.r2,h.first]
  have ht : r*a ≤ V/3072 := by
    linarith only [mul_le_mul_of_nonneg_right hr h.a0.le,ha]
  apply le_of_mul_le_mul_right _ hV
  linarith only [mul_le_mul_of_nonneg_left hp h.r0, mul_le_mul_of_nonneg_right hm hV.le,
    mul_le_mul_of_nonneg_left hn hW.le, mul_le_mul_of_nonneg_left ht hW.le, mul_pos hV hW]

/-- Simultaneous control of the two best responses and the guard mass.
The constants are independent of the number of monitors. -/
theorem scale (h : Budget ρ r a p q u Q M V W) :
    V ≤ 6*a/5 ∧ W ≤ 6*a/5 ∧ 1-5*ρ ≤ Q := by
  have hW : 0 < W := by linarith only [h.second,h.a0]
  have hV : 0 < V := by linarith only [h.first,h.a0]
  have hm : 8*(r*p + 25*a/512) ≤ 2/3*W := by
    linarith only [peak h, h.second,h.a0]
  have hQ : 1-5*ρ ≤ Q := by
    apply le_of_mul_le_mul_right _ hW
    linarith only [h.monitor, h.secondTotal, mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr h.Q1),
      mul_le_mul_of_nonneg_left h.second h.ρ0, mul_nonneg h.ρ0 hW.le]
  have hQ' : 99/100 ≤ Q := by linarith only [hQ,h.ρ1]
  have hw : W ≤ 6*a/5 := by
    by_contra! hwa
    have hpos : 0 ≤ W-a-W/8 := by linarith only [hwa,h.a0]
    linarith only [h.regularLoss,mul_le_mul_of_nonneg_right hQ' hpos,
      mul_le_mul_of_nonneg_right h.ρ1 hW.le,hwa,h.a0]
  exact ⟨by linarith only [h.firstTotal,hw,mul_le_mul_of_nonneg_right h.ρ1 hV.le,h.a0],hw,hQ⟩

/-- Copying labels and responding inside each one controls both tilted
second moments (B and C). X and Y are the two ordinary second moments. -/
theorem moment (h : Budget ρ r a p q u Q M V W)
    {P R X Y Z₁ Z₂ B C : ℝ} (hZ₁ : 0 ≤ Z₁) (hZ₂ : 0 ≤ Z₂)
    (hZ : Z₁+Z₂ ≤ W/8) (hX : X ≤ W/8) (hXY : 2*(Z₁+Z₂) ≤ X+Y)
    (hg : 8*M ≤ (1-Q)*W)
    (hP : (1-5/4*ρ)*V ≤ a*P + Z₁) (hR : (1-5/4*ρ)*W ≤ a*R + Z₂ + 8*M)
    (hcopyV : a*R + (Y+C)/2 ≤ Q*V) (hcopyW : Q*(a*P+(X+B)/2) + 8*M ≤ W)
    (hB : 0 ≤ B) (hC : 0 ≤ C) :
    9/16 ≤ P ∧ 5/8 ≤ R ∧ B ≤ 7/4096*(4096*ρ)*a ∧ C ≤ 7/4096*(4096*ρ)*a := by
  obtain ⟨hv,hw,hq⟩ := scale h
  have hQ : 99/100 ≤ Q := by linarith only [hq,h.ρ1]
  have hQ0 : 0 ≤ Q := by linarith only [hQ]
  have hW : 0 < W := by linarith only [h.second,h.a0]
  have hV : 0 < V := by linarith only [h.first,h.a0]
  have hP' : 9/16 ≤ P := by
    apply le_of_mul_le_mul_left _ h.a0
    linarith only [hP,hZ,hZ₂,hw,h.first,mul_le_mul_of_nonneg_right h.ρ1 hV.le,h.a0]
  have hR' : 5/8 ≤ R := by
    apply le_of_mul_le_mul_left _ h.a0
    linarith only [hR,hZ,hZ₁,hg,h.second,mul_le_mul_of_nonneg_right h.ρ1 hW.le,
      mul_le_mul_of_nonneg_right hQ hW.le,h.a0]
  have hE : Q*B+C ≤ 27/4*ρ*a := by
    have hX' : (1-Q)*X ≤ 3/4*ρ*a := by
      have ht : X ≤ 3*a/20 := by linarith only [hX,hw]
      linarith only [mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr h.Q1),
        mul_le_mul_of_nonneg_right hq h.a0.le]
    have hqv : Q*V ≤ 6*a/5 := (mul_le_of_le_one_left hV.le h.Q1).trans hv
    linarith only [hcopyW,hcopyV,hXY,hX',hR,mul_le_mul_of_nonneg_left hP hQ0,
      mul_le_of_le_one_left hZ₁ h.Q1,mul_le_mul_of_nonneg_left hqv h.ρ0,
      mul_le_mul_of_nonneg_left hw h.ρ0]
  have he := mul_le_mul_of_nonneg_right hQ hB
  have hr := mul_nonneg h.ρ0 h.a0.le
  exact ⟨hP',hR',by linarith only [hE,he,hC,hr],by linarith only [hE,he,hB,hr]⟩

/-- A pointwise form of Cauchy–Schwarz bounds the sparse mass by 15/32.
The regular part of each of the two supports is counted separately. -/
theorem many_labels {L k : ℕ} (x o z : Fin L → ℝ) (N : Fin L → ℕ)
    {b cap t : ℝ} (hb : 0 < b) (ha : 0 < a) (haL : a * L = 128)
    (ho : ∀ i, 0 ≤ o i) (ho' : ∀ i, o i ≤ 1) (hz : ∀ i, 0 ≤ z i)
    (hs : ∀ i, N i ≤ k → z i = b) (hcap : 0 < cap)
    (hx : ∀ i, o i*x i ≤ cap*a) (hm : t ≤ ∑ i, o i*x i)
    (ht : 15/32 + cap/16 ≤ t)
    (hB : (∑ i, o i * z i * (x i)^2) ≤ 7/4096*b*a) :
    (L : ℝ) * ((k:ℝ)+1) ≤ 2048 * ∑ i, (N i : ℝ) := by
  let v (i : Fin L) := a/512 + 128/(b*a)*(o i*z i*(x i)^2)
  have hv : ∑ i, v i ≤ 15/32 := by
    simp only [v,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have h := mul_le_mul_of_nonneg_left hB (show 0 ≤ 128/(b*a) by positivity)
    rw [show 128/(b*a)*(7/4096*b*a) = 7/32 by field_simp; ring] at h
    linarith only [h,haL]
  have hi (i : Fin L) : ((k:ℝ)+1) * (o i*x i) ≤ ((k:ℝ)+1) * v i + cap*a*N i := by
    by_cases h : N i ≤ k
    · have hsmall : o i*x i ≤ v i := by
        dsimp only [v]
        rw [hs i h,show 128/(b*a)*(o i*b*x i^2) = 128*o i*x i^2/a by field_simp]
        apply le_of_mul_le_mul_right _ ha
        rw [add_mul,div_mul_cancel₀ _ ha.ne']
        linarith only [mul_nonneg (ho i) (sq_nonneg (256*x i-a)),
          mul_le_of_le_one_left (sq_nonneg a) (ho' i)]
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left hsmall (by positivity)) (by positivity)
    · have hN : (k:ℝ)+1 ≤ N i := by exact_mod_cast Nat.lt_of_not_ge h
      have hvi : 0 ≤ v i := by have := ho i; have := hz i; dsimp only [v]; positivity
      exact le_add_of_nonneg_of_le (by positivity) (by
        linarith only [mul_le_mul_of_nonneg_left (hx i) (show (0:ℝ) ≤ k+1 by positivity),
          mul_le_mul_of_nonneg_left hN (mul_pos hcap ha).le])
  have hs' := sum_le_sum (s := univ) fun i _ => hi i
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at hs'
  have h₁ : ((k:ℝ)+1) * (cap/16) ≤ cap*a * ∑ i, (N i : ℝ) := by
    linarith only [hs',mul_le_mul_of_nonneg_left
      (show cap/16 ≤ (∑ i, o i*x i) - ∑ i, v i by linarith only [ht,hm,hv])
      (show (0:ℝ) ≤ k+1 by positivity)]
  apply le_of_mul_le_mul_left _ (mul_pos hcap ha)
  linarith only [h₁, congrArg (fun y : ℝ => y * (cap*((k:ℝ)+1))) haL]

end Lemmata.RelativeNash.Monitor

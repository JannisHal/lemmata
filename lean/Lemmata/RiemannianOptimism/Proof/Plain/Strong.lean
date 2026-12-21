module

public import Lemmata.RiemannianOptimism.Proof.Plain.Shrink

@[expose] public section

namespace Lemmata.RiemannianOptimism.Plain

open Lemmata.Riemannian

noncomputable section Strong

variable {M N : Type*} [MetricSpace M] [MetricSpace N]
  {T : M → Type*} [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)]
  [GeodesicSpace M T] {S : N → Type*} [∀ y, NormedAddCommGroup (S y)]
  [∀ y, InnerProductSpace ℝ (S y)] [GeodesicSpace N S]
  {G : Game T S} {X : Set M} {Y : Set N} {p x : M} {q y : N} {μ R : ℝ}

/-- The two pilots already certify a full saddle gap at the secondary
pair, with no bound on comparator distances. -/
theorem pilot_gap (h : Regular G X Y μ) (hμ : 0 < μ) (hx : x ∈ X) (hy : y ∈ Y)
    {u : M} {v : N} (hu : u ∈ X) (hv : v ∈ Y) :
    G.f x v - G.f u y ≤ 16*G.L^2/μ*(G.radius x y)^2 := by
  have hL := h.pos
  have a := (h.cvx.1 y hy).sub_le_norm_sq hμ hx hu
  have b := (h.cvx.2 x hx).sub_le_norm_sq hμ hy hv
  rw [norm_neg] at b
  let m := max ‖G.gx x y‖ ‖G.gy x y‖
  have du : ‖G.gx x y‖ ≤ m := le_max_left ..
  have dv : ‖G.gy x y‖ ≤ m := le_max_right ..
  have H : G.f x v - G.f u y ≤ m^2/μ := by
    field_simp at a b ⊢
    linarith only [a,b,pow_le_pow_left₀ (norm_nonneg _) du 2,pow_le_pow_left₀ (norm_nonneg _) dv 2]
  refine H.trans_eq ?_
  unfold Game.radius m; field_simp; ring

theorem current [HasExpMap M T] [HasExpMap N S] [CompleteSpace M] [CompleteSpace N] (h : Region G X Y μ p q R) (hμ : 0 < μ)
    (h₀ : dist x p^2+dist y q^2 ≤ R^2) (i : ℕ) : (
    let c := strong G.L μ
    let z := G.run c x y i
    let r := G.observed c x y i
    z.x ∈ X ∧ z.y ∈ Y ∧ Metric.closedBall z.x (3*r) ⊆ X ∧ Metric.closedBall z.y (3*r) ⊆ Y) := by
  intro c z r
  have e := (h.valid (strong_spec hμ h.modulus) h₀ i).2
  have bx := (Metric.closedBall_subset_closedBall' e.ballX).trans h.ballX
  have by' := (Metric.closedBall_subset_closedBall' e.ballY).trans h.ballY
  have hw : 0 ≤ 3*r := mul_nonneg (by norm_num) (G.nonneg h.pos _ _)
  exact ⟨bx (Metric.mem_closedBall_self hw),by' (Metric.mem_closedBall_self hw),bx,by'⟩

/-- The played pair also has a full-gap certificate from the *same* pilots.
Both fields can change by at most twice `2Lr` between the two pairs. -/
private theorem played_full [HasExpMap M T] [HasExpMap N S] [CompleteSpace M] [CompleteSpace N]
    (h : Region G X Y μ p q R) (hμ : 0 < μ)
    (h₀ : dist x p^2+dist y q^2 ≤ R^2) (i : ℕ) : (
    let c := strong G.L μ
    let z := G.run c x y (i+1)
    ∀ u ∈ X, ∀ v ∈ Y, G.f z.a v - G.f u z.b ≤ 64*G.L^2/μ*(G.observed c x y i)^2) := by
  intro c z u hu v hv
  let w := G.run c x y i
  let r := G.observed c x y i
  have hL := h.pos
  obtain ⟨hx,hy,_,_⟩ := current h hμ h₀ i
  have e := (h.valid (strong_spec hμ h.modulus) h₀ i).2
  have dx : dist z.a w.x ≤ 2*r := (e.paths (budget G.L G.κ r (c i))).1
  have dy : dist z.b w.y ≤ 2*r := (e.paths (budget G.L G.κ r (c i))).2.1
  have ha : z.a ∈ X := e.left
  have hb : z.b ∈ Y := e.right
  have m : max ‖G.gx w.x w.y‖ ‖G.gy w.x w.y‖ = 4*G.L*r := by
    change _ = 4*G.L*(1/(4*G.L)*max ‖G.gx w.x w.y‖ ‖G.gy w.x w.y‖)
    field_simp
  have hh : G.radius z.a z.b ≤ 2*r := by
    unfold Game.radius; rw [one_div,inv_mul_le_iff₀ (by positivity)]
    have ex := mul_le_mul_of_nonneg_left dx hL.le
    have ey := mul_le_mul_of_nonneg_left dy hL.le
    apply max_le
    · have h₁ := norm_grad_le_of_lipschitz (h.lip.1 z.b hb) hx ha
      have h₂ := (norm_le_norm_sub_add _ _).trans
        (add_le_add (h.lip.2.2.1 w.x hx z.b hb w.y hy) ((le_max_left ..).trans_eq m))
      linarith only [h₁,h₂,ex,ey]
    · have h₁ := norm_grad_le_of_lipschitz (h.lip.2.1 z.a ha) hy hb
      have h₂ := (norm_le_norm_sub_add _ _).trans
        (add_le_add (h.lip.2.2.2 w.y hy z.a ha w.x hx) ((le_max_right ..).trans_eq m))
      linarith only [h₁,h₂,ex,ey]
  refine (pilot_gap h.toRegular hμ ha hb hu hv).trans ?_
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (G.nonneg hL _ _) hh 2)
    (by positivity : 0 ≤ 16*G.L^2/μ)).trans_eq ?_
  unfold r; ring

/-- **Corollary 6, strongly convex–concave.** The charged run attains the
saddle-comparison rate for the exact number of completed rounds, and also a
full-gap rate on the region of regularity. -/
theorem strong_rate [HasExpMap M T] [HasExpMap N S] [CompleteSpace M] [CompleteSpace N]
    (h : Region G X Y μ p q R) (hμ : 0 < μ)
    (h₀ : dist x p^2+dist y q^2 ≤ R^2) (i : ℕ) : (
    let c := strong G.L μ
    let z := G.run c x y (i+1)
    let A := dist x p^2+dist y q^2
    let d := (1+μ/(16*G.L))⁻¹
    ((z.cost : ℝ) ≤ strongCost G.L μ (zeta G.κ R) (i+1)) ∧ z.a ∈ X ∧ z.b ∈ Y ∧
      G.f z.a q - G.f p z.b ≤ d^(i+1)*(G.L*A) ∧
      ∀ u ∈ X, ∀ v ∈ Y, G.f z.a v - G.f u z.b ≤ d^i*(8*G.L^2/μ*A)) := by
  intro c z A d
  have hL := h.pos
  have hr := h.rad
  have s := strong_spec hμ h.modulus
  have e := (h.valid s h₀ i).2
  have D := h.strong_energy hμ h₀ i
  refine ⟨by simpa only [Nat.cast_add,Nat.cast_one] using strong_cost h hμ h₀ (i+1),e.left,e.right,
    shift_rate hμ h.modulus (by unfold A; positivity) D.2 ?_,fun u hu v hv => ?_⟩
  · obtain ⟨hx,hy,hx',hy'⟩ := current h hμ h₀ i
    obtain ⟨_,_,_,_,_,_,st,_,_⟩ := play_spec h.toRegular (s.one i) hx hy hx' hy'
    exact (played_gap h.left.1 h.left.2.1 h.right.1 h.right.2.1 le_rfl h.x h.y hL h.nonneg
      h.cvx h.lip h.saddle (by positivity) h.ballX h.ballY hx hy st
      (two_mul_riodaPrecisionUnconstrained_le hL h.neg (s.one i))).2
  · refine (played_full h hμ h₀ i u hu v hv).trans ?_
    have H : 8*(G.observed c x y i)^2 ≤ d^i*A := D.1.trans D.2
    change 64*G.L^2/μ*(G.observed c x y i)^2 ≤ _
    convert mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ 8*G.L^2/μ) using 1 <;> ring

end Strong
end Lemmata.RiemannianOptimism.Plain

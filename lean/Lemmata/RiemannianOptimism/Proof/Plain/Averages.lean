module

public import Lemmata.RiemannianOptimism.Proof.Plain.Run

@[expose] public section

namespace Lemmata.RiemannianOptimism.Plain

open Lemmata.Riemannian Finset

noncomputable section Averages

variable {M N : Type*} [MetricSpace M] [MetricSpace N]
  {T : M → Type*} [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)]
  [GeodesicSpace M T] {S : N → Type*} [∀ y, NormedAddCommGroup (S y)]
  [∀ y, InnerProductSpace ℝ (S y)] [GeodesicSpace N S]
  {G : Game T S} {X : Set M} {Y : Set N} {p x : M} {q y : N} {μ R : ℝ}
  {c Δ w : ℕ → ℝ}

/-- The weighted cumulative gap has a terminal credit. No sign hypothesis
on the individual gaps against `(u,v)` is needed. -/
theorem comparison_credit [HasExpMap M T] [HasExpMap N S] [CompleteSpace M] [CompleteSpace N]
    (h : Region G X Y μ p q R) (s : Schedule G.L μ c Δ w)
    (h₀ : dist x p^2+dist y q^2 ≤ R^2) (n : ℕ) {u : M} {v : N} (hu : u ∈ X) (hv : v ∈ Y) : (
    let z := G.run c x y
    ∑ i ∈ range n, w i*(G.f (z (i+1)).a v - G.f u (z (i+1)).b + G.L/16*(G.observed c x y i)^2) ≤
      2*G.L*(w 0*(dist x u^2+dist y v^2)-w n*energy (z n) u v)) := by
  intro z
  calc
    _ ≤ ∑ i ∈ range n, 2*G.L*(w i*energy (z i) u v - w (i+1)*energy (z (i+1)) u v) :=
      sum_le_sum fun i _ => (h.valid s h₀ i).2.step u hu v hv
    _ = _ := by rw [← mul_sum,sum_range_sub' (fun i => w i*energy (z i) u v)]; rfl

theorem comparison [HasExpMap M T] [HasExpMap N S] [CompleteSpace M] [CompleteSpace N]
    (h : Region G X Y μ p q R) (s : Schedule G.L μ c Δ w)
    (h₀ : dist x p^2+dist y q^2 ≤ R^2) (n : ℕ) {u : M} {v : N} (hu : u ∈ X) (hv : v ∈ Y) : (
    let z := G.run c x y
    ∑ i ∈ range n, w i*(G.f (z (i+1)).a v - G.f u (z (i+1)).b) ≤
      2*G.L*(w 0*(dist x u^2+dist y v^2)-w n*energy (z n) u v)) := by
  have hL := h.pos
  exact le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (by positivity)) (zero_le_one.trans (s.lower i))) (comparison_credit h s h₀ n hu hv)

/-- An anytime weighted output, compared with every feasible pair. The
right side depends on the initial distance to that pair, not to the saddle. -/
theorem weighted [HasExpMap M T] [HasExpMap N S] [CompleteSpace M] [CompleteSpace N]
    (h : Region G X Y μ p q R) (s : Schedule G.L μ c Δ w)
    (h₀ : dist x p^2+dist y q^2 ≤ R^2) (t : ℕ) : (
    let z := G.run c x y
    let a := geodesicAverage w (fun i => (z (i+1)).a) t
    let b := geodesicAverage w (fun i => (z (i+1)).b) t
    a ∈ X ∧ b ∈ Y ∧ ∀ u ∈ X, ∀ v ∈ Y,
      (∑ i ∈ range (t+1), w i)*(G.f a v - G.f u b) ≤
        2*G.L*(w 0*(dist x u^2+dist y v^2)-w (t+1)*energy (z (t+1)) u v)) := by
  intro z a b
  have hw (i : ℕ) := zero_lt_one.trans_le (s.lower i)
  have ha (i : ℕ) (_ : i ≤ t) : (z (i+1)).a ∈ X := (h.valid s h₀ i).2.left
  have hb (i : ℕ) (_ : i ≤ t) : (z (i+1)).b ∈ Y := (h.valid s h₀ i).2.right
  refine ⟨geodesicAverage_mem h.x hw t ha,geodesicAverage_mem h.y hw t hb,fun u hu v hv => ?_⟩
  have hl := (((h.cvx.1 v hv).gConvexOn h.nonneg).geodesicallyConvexOn h.x).sum_mul_geodesicAverage_le
    h.x hw (x := fun i => (z (i+1)).a) t ha
  have hr := (((h.cvx.2 u hu).gConvexOn h.nonneg).geodesicallyConvexOn h.y).sum_mul_geodesicAverage_le
    h.y hw (x := fun i => (z (i+1)).b) t hb
  refine le_trans ?_ (comparison h s h₀ (t+1) hu hv)
  rw [mul_sub]
  simp only [mul_neg,sum_neg_distrib] at hr
  simp only [mul_sub,sum_sub_distrib]
  exact sub_le_sub hl (neg_le_neg_iff.mp hr)

/-- **Corollary 6, convex–concave.** The paper's uniform average and an
additional weighted output from the same sequence of `t+1` rounds. -/
theorem convex_rate [HasExpMap M T] [HasExpMap N S] [CompleteSpace M] [CompleteSpace N]
    (h : Region G X Y 0 p q R) (h₀ : dist x p^2+dist y q^2 ≤ R^2) (t : ℕ) : (
    let z := G.run convex x y
    let a := fun i => (z (i+1)).a
    let b := fun i => (z (i+1)).b
    let A := fun w => geodesicAverage w a t
    let B := fun w => geodesicAverage w b t
    let Z := zeta G.κ R
    ((z (t+1)).cost : ℝ) ≤ ((t:ℝ)+1)*(6+8*Z*logFactor Z (2*((t:ℝ)+2)^2)) ∧
      A (fun _ => 1) ∈ X ∧ B (fun _ => 1) ∈ Y ∧
      ((t:ℝ)+1)*(G.f (A (fun _ => 1)) q - G.f p (B (fun _ => 1))) ≤
        4*G.L*(dist x p^2+dist y q^2) ∧
      A weight ∈ X ∧ B weight ∈ Y ∧ ∀ u ∈ X, ∀ v ∈ Y,
        ((t:ℝ)+1)*(G.f (A weight) v - G.f u (B weight)) ≤ 4*G.L*(dist x u^2+dist y v^2)) := by
  intro z a b A B Z
  have s := convex_spec G.L
  have hL := h.pos
  have hn := (run_spec h s h₀ (t+1) (C := 2*((t:ℝ)+2)^2) (fun i hi => by
    have := Nat.lt_succ_iff.mp hi; unfold convex; gcongr)).2
  have ha (i : ℕ) : a i ∈ X := (h.valid s h₀ i).2.left
  have hb (i : ℕ) : b i ∈ Y := (h.valid s h₀ i).2.right
  have H := weighted h s h₀ t
  have hw : weight 0 = 2 := by norm_num [weight]
  have he (u : M) (v : N) : 2*G.L*(weight 0*(dist x u^2+dist y v^2) -
      weight (t+1)*energy (z (t+1)) u v) ≤ 4*G.L*(dist x u^2+dist y v^2) := by
    rw [hw]
    have ht := zero_lt_one.trans_le (s.lower (t+1))
    linarith only [show 0 ≤ G.L*weight (t+1)*energy (z (t+1)) u v by unfold energy; positivity]
  refine ⟨by push_cast at hn; exact hn,geodesicAverage_mem h.x (fun _ => zero_lt_one) t (fun i _ => ha i),
    geodesicAverage_mem h.y (fun _ => zero_lt_one) t (fun i _ => hb i),?_,H.1,H.2.1,fun u hu v hv => ?_⟩
  · refine (average_gap_le h.x h.y h.cvx ha hb h.saddle.1 h.saddle.2.1 t).trans ?_
    refine le_trans ?_ ((comparison h s h₀ (t+1) h.saddle.1 h.saddle.2.1).trans (he p q))
    exact sum_le_sum fun i _ => le_mul_of_one_le_left (saddle_gap_nonneg h.saddle (ha i) (hb i)) (s.lower i)
  · by_cases hg : 0 ≤ G.f (A weight) v - G.f u (B weight)
    · have hsum : (t:ℝ)+1 ≤ ∑ i ∈ range (t+1), weight i := by
        simpa using sum_le_sum (s := range (t+1)) (fun i _ => s.lower i)
      exact (mul_le_mul_of_nonneg_right hsum hg).trans ((H.2.2 u hu v hv).trans (he u v))
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hg)).trans (by positivity)

end Averages
end Lemmata.RiemannianOptimism.Plain

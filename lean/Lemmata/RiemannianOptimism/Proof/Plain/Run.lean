module

public import Lemmata.RiemannianOptimism.Proof.Plain.Region
public import Lemmata.RiemannianOptimism.Proof.Plain.Price

@[expose] public section

namespace Lemmata.RiemannianOptimism.Plain

open Lemmata.Riemannian Finset

noncomputable section Run

variable {M N : Type*} [MetricSpace M] [MetricSpace N]
  {T : M → Type*} [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)]
  [GeodesicSpace M T] {S : N → Type*} [∀ y, NormedAddCommGroup (S y)]
  [∀ y, InnerProductSpace ℝ (S y)] [GeodesicSpace N S]

/-- The state after `i` complete rounds: latest played pair (`x,y` as
placeholders at zero), current secondary pair and cumulative gradient count. -/
def Game.run [HasExpMap M T] [HasExpMap N S] (G : Game T S) (c : ℕ → ℝ) (x : M) (y : N) : ℕ → Output M N
  | 0 => ⟨x,y,x,y,0⟩
  | i+1 =>
    let z := G.run c x y i
    let z' := G.play (c i) z.x z.y
    {z' with cost := z.cost + z'.cost}

def Game.observed [HasExpMap M T] [HasExpMap N S] (G : Game T S) (c : ℕ → ℝ) (x : M) (y : N) (i : ℕ) :=
  G.radius (G.run c x y i).x (G.run c x y i).y

def energy (z : Output M N) (p : M) (q : N) := dist z.x p^2 + dist z.y q^2

/-- Prefix price with all pilot queries charged. -/
theorem exact_cost [HasExpMap M T] [HasExpMap N S] (G : Game T S) (c : ℕ → ℝ) (x : M) (y : N) (n : ℕ) :
    (G.run c x y n).cost = ∑ i ∈ range n, (2+4*budget G.L G.κ (G.observed c x y i) (c i)) := by
  induction n with
  | zero => simp [Game.run]
  | succ i ih => rw [sum_range_succ,← ih]; rfl

variable {G : Game T S} {X : Set M} {Y : Set N} {p x : M} {q y : N} {μ R : ℝ}
  {c Δ w : ℕ → ℝ}

/-- Specification at round `i`; the next state holds the played pair of
that round. The last inequality is the weighted comparison, without dividing
by the weights or discarding the terminal distance. -/
structure Certified [HasExpMap M T] [HasExpMap N S] (G : Game T S) (X : Set M) (Y : Set N) (p : M) (q : N) (R : ℝ)
    (c w : ℕ → ℝ) (x : M) (y : N) (i : ℕ) : Prop where
  pilot : 8*(G.observed c x y i)^2 ≤ energy (G.run c x y i) p q
  small : G.observed c x y i ≤ R/2
  ballX : 3*G.observed c x y i + dist (G.run c x y i).x p ≤ 3*R
  ballY : 3*G.observed c x y i + dist (G.run c x y i).y q ≤ 3*R
  paths : LocalPaths G (G.run c x y i).x (G.run c x y i).y
    (G.run c x y (i+1)).a (G.run c x y (i+1)).b
  left : (G.run c x y (i+1)).a ∈ X
  right : (G.run c x y (i+1)).b ∈ Y
  moveX : dist (G.run c x y (i+1)).x (G.run c x y i).x ≤ 3*G.observed c x y i
  moveY : dist (G.run c x y (i+1)).y (G.run c x y i).y ≤ 3*G.observed c x y i
  step : ∀ u ∈ X, ∀ v ∈ Y,
    w i * (G.f (G.run c x y (i+1)).a v - G.f u (G.run c x y (i+1)).b +
      G.L/16 * (G.observed c x y i)^2) ≤
      2*G.L*(w i*energy (G.run c x y i) u v - w (i+1)*energy (G.run c x y (i+1)) u v)

private theorem certify [HasExpMap M T] [HasExpMap N S] [CompleteSpace M] [CompleteSpace N] (h : Region G X Y μ p q R) (s : Schedule G.L μ c Δ w)
    {i : ℕ} (hA : w i*energy (G.run c x y i) p q ≤ w 0*(dist x p^2+dist y q^2))
    (h₀ : dist x p^2+dist y q^2 ≤ R^2) : Certified G X Y p q R c w x y i := by
  have hw := zero_le_one.trans (s.lower i)
  have he : energy (G.run c x y i) p q ≤ 2*R^2 :=
    (le_mul_of_one_le_left (by unfold energy; positivity) (s.lower i)).trans
      (hA.trans (mul_le_mul s.first h₀ (by positivity) (by norm_num)))
  obtain ⟨ha,hb,hx,hy,hpaths,hl,hr,dx,dy,step⟩ :=
    h.round (s.one i) (s.pos i) (s.small i) (s.prec i) he
  refine ⟨ha,hb,hx,hy,hpaths,hl,hr,dx,dy,fun u hu v hv => ?_⟩
  refine (mul_le_mul_of_nonneg_left (step u hu v hv) hw).trans_eq ?_
  rw [s.next]
  simp only [energy,Game.run]
  ring

/-- Inner and outer invariants are proved together; the input contains no
subproblem solutions, assumed feasible run or accuracy certificates. -/
theorem Region.valid [HasExpMap M T] [HasExpMap N S] [CompleteSpace M] [CompleteSpace N] (h : Region G X Y μ p q R) (s : Schedule G.L μ c Δ w)
    (h₀ : dist x p^2+dist y q^2 ≤ R^2) (i : ℕ) :
    w i*energy (G.run c x y i) p q ≤ w 0*(dist x p^2+dist y q^2) ∧
      Certified G X Y p q R c w x y i := by
  suffices H : w i*energy (G.run c x y i) p q ≤ w 0*(dist x p^2+dist y q^2) from
    ⟨H,certify h s H h₀⟩
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    have e := certify h s ih h₀
    have hL := h.pos
    have H := (e.step p h.saddle.1 q h.saddle.2.1).trans' (mul_nonneg (zero_le_one.trans (s.lower i))
      (add_nonneg (saddle_gap_nonneg h.saddle e.left e.right) (by positivity)))
    exact (sub_nonneg.mp (nonneg_of_mul_nonneg_right H (mul_pos (by norm_num) h.pos))).trans ih

/-- All four paths stay inside the `3R` balls, with the per-round and
cumulative charge bounded linearly in the curvature factor up to one logarithm. -/
theorem run_spec [HasExpMap M T] [HasExpMap N S] [CompleteSpace M] [CompleteSpace N] (h : Region G X Y μ p q R) (s : Schedule G.L μ c Δ w)
    (h₀ : dist x p^2+dist y q^2 ≤ R^2) (n : ℕ) {C : ℝ} (hC : ∀ i < n, c i ≤ C) : (
    let z := G.run c x y
    let Z := zeta G.κ R
    (∀ i, w i*energy (z i) p q ≤ w 0*(dist x p^2+dist y q^2) ∧
      3*G.observed c x y i + dist (z i).x p ≤ 3*R ∧
      3*G.observed c x y i + dist (z i).y q ≤ 3*R ∧
      LocalPaths G (z i).x (z i).y (z (i+1)).a (z (i+1)).b) ∧
    ((z n).cost : ℝ) ≤ n*(6+8*Z*logFactor Z C)) := by
  intro z Z
  constructor
  · intro i
    have H := h.valid s h₀ i
    exact ⟨H.1,H.2.ballX,H.2.ballY,H.2.paths⟩
  · unfold z; rw [exact_cost,Nat.cast_sum]
    calc
      _ ≤ ∑ _i ∈ range n, (6+8*Z*logFactor Z C) := by
        refine sum_le_sum fun i hi => ?_
        have e := (h.valid s h₀ i).2
        push_cast
        exact (budget_bound h.pos h.neg (G.nonneg h.pos _ _) e.small (s.one i) (hC i (mem_range.mp hi))).1
      _ = _ := by simp [mul_add]

end Run
end Lemmata.RiemannianOptimism.Plain

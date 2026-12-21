module

public import Lemmata.RiemannianOptimism.Proof.Plain.Strong

@[expose] public section

namespace Lemmata.RiemannianOptimism.Plain

open Lemmata.Riemannian
open scoped RealInnerProductSpace

noncomputable section Escape

def bump (x : ℝ) := 1000*(max 0 (1-(x-10)^2))^4

/-- The oracles agree with the partial gradients on the entire local
region. Neither their extension nor the local solver uses the distant bump. -/
def trap : Game (fun _ : ℝ => ℝ) (fun _ : ℝ => ℝ) :=
  ⟨fun x y => (x^2-y^2)/2 - bump x*y^2,fun x _ => x,fun _ y => -y,1,0⟩

private theorem off {x : ℝ} (hx : x ≤ 9 ∨ 11 ≤ x) : bump x = 0 := by
  have h : 1-(x-10)^2 ≤ 0 := by rcases hx with h|h <;> nlinarith only [h]
  simp [bump,max_eq_left h]

private theorem inner_eq {x : ℝ} (hx : x ∈ Metric.closedBall (0:ℝ) 8) (y : ℝ) :
    trap.f x y = (x^2-y^2)/2 := by
  simp only [Metric.mem_closedBall,Real.dist_eq,sub_zero] at hx
  simp [trap,off (Or.inl (show x ≤ 9 by linarith only [hx,le_abs_self x]))]

private theorem global_saddle : IsSaddlePointOn Set.univ Set.univ trap.f 0 0 := by
  refine ⟨Set.mem_univ _,Set.mem_univ _,fun x _ => ?_,fun y _ => ?_⟩ <;>
    norm_num [trap,bump] <;> nlinarith

private theorem region_trap : Region trap (Metric.closedBall 0 8) (Metric.closedBall 0 8) 1 0 0 1 := by
  have h := euclidean_cosineLower.gConvexSet_closedBall le_rfl (0:ℝ) 8
  have hc : StronglyConvexConcaveOn (Metric.closedBall 0 8) (Metric.closedBall 0 8)
      trap.f trap.gx trap.gy 1 := by
    constructor
    · intro y _ x hx z hz
      dsimp only
      rw [inner_eq hx,inner_eq hz,euclidean_logMap,Real.inner_apply,Real.dist_eq,sq_abs]
      simp only [trap]; exact le_of_eq (by ring)
    · intro x hx y _ z _
      dsimp only
      rw [inner_eq hx,inner_eq hx,euclidean_logMap,Real.inner_apply,Real.dist_eq,sq_abs]
      simp only [trap]; exact le_of_eq (by ring)
  have hl : SaddleLipschitzOn (Metric.closedBall 0 8) (Metric.closedBall 0 8) trap.gx trap.gy 1 := by
    refine ⟨fun y _ x _ z _ => ?_,fun x _ y _ z _ => ?_,fun x _ y _ z _ => ?_,fun y _ x _ z _ => ?_⟩ <;>
      simp [trap,euclidean_transport,dist_eq_norm]
    rw [show -y + z = -(y-z) by ring,abs_neg]
  have hm : Metric.closedBall (0:ℝ) (3*1) ⊆ Metric.closedBall 0 8 :=
    Metric.closedBall_subset_closedBall (by norm_num)
  have hz : (0:ℝ) ∈ Metric.closedBall 0 8 := Metric.mem_closedBall_self (by norm_num)
  exact ⟨⟨h,h,euclidean_curvatureBounds_aux,euclidean_curvatureBounds_aux,le_rfl,zero_lt_one,
    zero_le_one,hc,hl⟩,le_rfl,zero_lt_one,⟨hz,hz,fun x _ => global_saddle.2.2.1 x (Set.mem_univ _),
    fun y _ => global_saddle.2.2.2 y (Set.mem_univ _)⟩,hm,hm⟩

private theorem primal (x y : ℝ) : ∃ a, IsProximalPoint Set.univ (fun z => trap.f z y) (1/4) x a := by
  let F := fun z : ℝ => trap.f z y + dist z x^2/(2*(1/4))
  let u := 4*x/5
  let I := Set.Icc (min u 9) (max u 11)
  have hu : u ∈ I := ⟨min_le_left ..,le_max_left ..⟩
  have hc : Continuous F := by unfold F trap bump; fun_prop
  obtain ⟨a,_,ha⟩ := isCompact_Icc.exists_isMinOn ⟨u,hu⟩ hc.continuousOn
  refine ⟨a,Set.mem_univ _,fun z _ => ?_⟩
  by_cases hz : z ∈ I
  · exact ha hz
  have h : bump z = 0 := by
    apply off
    by_contra! h
    exact hz ⟨(min_le_right ..).trans h.1.le,h.2.le.trans (le_max_right ..)⟩
  refine (ha hu).trans ?_
  change F u ≤ F z
  have hb : 0 ≤ bump u*y^2 := by unfold bump; positivity
  simp only [F,trap,Real.dist_eq,sq_abs,h,show (2:ℝ)*(1/4) = 2⁻¹ by norm_num,div_inv_eq_mul]
  unfold u at *
  linarith only [hb,sq_nonneg (z-4*x/5)]

private theorem dual (x y : ℝ) : ∃ b, IsProximalPoint Set.univ (fun w => -trap.f x w) (1/4) y b := by
  let b := 4*y/(5+2*bump x)
  have hb : 0 ≤ bump x := by unfold bump; positivity
  have he : b*(5+2*bump x) = 4*y := div_mul_cancel₀ _ (by positivity)
  refine ⟨b,Set.mem_univ _,fun z _ => ?_⟩
  simp only [trap,Real.dist_eq,sq_abs,show (2:ℝ)*(1/4) = 2⁻¹ by norm_num,div_inv_eq_mul]
  linarith only [congrArg (fun c => c*(z-b)) he,mul_nonneg (by positivity : 0 ≤ 5+2*bump x) (sq_nonneg (z-b))]

/-- **Theorem 5, attainment is not enough.** The game is the unit
quadratic on the prescribed square, has a global saddle, and admits a
whole-space exact run from `(0,1)` for every nonnegative tolerance schedule. -/
theorem trap_run : (
    let X := Metric.closedBall (0:ℝ) 8
    Region trap X X 1 0 0 1 ∧ (∀ x ∈ X, ∀ y : ℝ, trap.f x y = (x^2-y^2)/2) ∧
      IsSaddlePointOn Set.univ Set.univ trap.f 0 0 ∧ dist (0:ℝ) 0 + dist (1:ℝ) 0 = 1 ∧
      (∀ c ≥ 1, 0 ≤ riodaPrecisionUnconstrained 1 0 1 c ∧ riodaPrecisionUnconstrained 1 0 1 c ≤ 1/8) ∧
      ∃ x y a b : ℕ → ℝ, x 0 = 0 ∧ y 0 = 1 ∧ IsExactRIODARun Set.univ Set.univ trap.f (1/4) x y a b ∧
      ∀ ε : ℕ → ℝ, (∀ i, 0 ≤ ε i) → IsRIODARun Set.univ Set.univ trap.f (1/4) ε x y
        a (fun i => x (i+1)) b (fun i => y (i+1)) a b) := by
  choose P hP using primal
  choose Q hQ using dual
  let z : ℕ → ℝ × ℝ := Nat.rec (0,1) (fun _ s => (P s.1 (Q s.1 s.2),Q (P s.1 s.2) s.2))
  let x := fun i => (z i).1
  let y := fun i => (z i).2
  let a := fun i => P (x i) (y i)
  let b := fun i => Q (x i) (y i)
  have H : IsExactRIODARun Set.univ Set.univ trap.f (1/4) x y a b :=
    ⟨Set.mem_univ _,Set.mem_univ _,fun i => ⟨hP _ _,hQ _ _,hP (x i) (b i),hQ (a i) (y i)⟩⟩
  have ht (c : ℝ) (hc : 1 ≤ c) : 0 ≤ riodaPrecisionUnconstrained 1 0 1 c ∧
      riodaPrecisionUnconstrained 1 0 1 c ≤ 1/8 := by
    refine ⟨riodaPrecisionUnconstrained_nonneg zero_lt_one le_rfl hc,?_⟩
    unfold riodaPrecisionUnconstrained
    exact mul_le_of_le_one_right (by norm_num) (min_le_left ..)
  refine ⟨region_trap,fun _ hx => inner_eq hx,global_saddle,by norm_num [Real.dist_eq],ht,
    x,y,a,b,rfl,rfl,H,fun ε he => ⟨Set.mem_univ _,Set.mem_univ _,fun i => ?_⟩⟩
  obtain ⟨ha,hb,hx,hy⟩ := H.2.2 i
  have := he i
  exact ⟨⟨ha,hx,ha.1,hx.1,le_add_of_nonneg_right (by positivity),le_add_of_nonneg_right (by positivity)⟩,
    ⟨hb,hy,hb.1,hy.1,le_add_of_nonneg_right (by positivity),le_add_of_nonneg_right (by positivity)⟩⟩

private theorem escaped {a q e : ℝ} (he : e ≤ 1/8)
    (hq : IsProximalPoint Set.univ (fun z => trap.f z 1) (1/4) 0 q)
    (ha : trap.f a 1 + dist a 0^2/(2*(1/4)) ≤ trap.f q 1 + dist q 0^2/(2*(1/4)) + e*dist 0 q^2) :
    9 < a := by
  have H := hq.2 10 (Set.mem_univ _)
  have ht : trap.f 10 1 = -1901/2 := by norm_num [trap,bump]
  simp only [ht,Real.dist_eq,sq_abs,show (2:ℝ)*(1/4) = 2⁻¹ by norm_num,div_inv_eq_mul] at H ha
  have h : 9 < q ∧ q < 11 := by
    by_contra! h
    have hb := off (show q ≤ 9 ∨ 11 ≤ q from or_iff_not_imp_left.mpr fun hn => h (not_le.mp hn))
    simp only [trap,hb] at H
    linarith only [H,sq_nonneg q]
  have hs : q^2 ≤ 121 := by nlinarith only [h.1,h.2]
  by_contra! hn
  have hb := off (Or.inl hn)
  have hh : trap.f a 1 = (a^2-1)/2 := by simp [trap,hb]
  linarith only [H,ha,hh,hs,mul_le_mul_of_nonneg_right he (sq_nonneg q),sq_nonneg a]

/-- Every admissible first play escapes, not just some selection of
minimizers. Both printed horizons are one round at the indicated targets. -/
theorem trap_failure {ε : ℕ → ℝ} {x y qx px qy py a b : ℕ → ℝ}
    (hx : x 0 = 0) (hy : y 0 = 1) (he : ε 0 ≤ 1/8)
    (h : IsRIODARun Set.univ Set.univ trap.f (1/4) ε x y qx px qy py a b) :
    9 < a 0 ∧ 32 < trap.f (a 0) 0 - trap.f 0 (b 0) ∧
      ⌈(6:ℝ)/6⌉₊ = 1 ∧ 6 < trap.f (geodesicAverage (fun _ => 1) a 0) 0 -
        trap.f 0 (geodesicAverage (fun _ => 1) b 0) ∧
      ⌈17*Real.log (2/(39/20))⌉₊ = 1 ∧ 39/20 < trap.f (a 0) 0 - trap.f 0 (b 0) := by
  have hh := (h.2.2 0).1
  rw [hx,hy] at hh
  have ha := escaped he hh.1 hh.2.2.2.2.1
  have hg : 32 < trap.f (a 0) 0 - trap.f 0 (b 0) := by
    norm_num [trap,off (Or.inl (by norm_num : (0:ℝ) ≤ 9))]
    nlinarith only [ha,sq_nonneg (b 0)]
  refine ⟨ha,hg,by norm_num,lt_trans (by norm_num) hg,?_,lt_trans (by norm_num) hg⟩
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2/(39/20))
  have hu := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2/(39/20))
  exact le_antisymm (Nat.ceil_le.mpr (by push_cast; linarith)) (Nat.ceil_pos.mpr (by positivity))

/-- The same initial point, local regularity and one-round horizon, now
with the four plain solves and the locally certified proximal witnesses. -/
theorem trap_repair : (
    let z := trap.run (strong 1 1) 0 1 1
    z.a ∈ Metric.closedBall (0:ℝ) 8 ∧ z.b ∈ Metric.closedBall (0:ℝ) 8 ∧
      trap.f z.a 0 - trap.f 0 z.b ≤ 16/17) := by
  have H := strong_rate region_trap (x := 0) (y := 1) (by norm_num) (by norm_num [Real.dist_eq]) 0
  exact ⟨H.2.1,H.2.2.1,H.2.2.2.1.trans (by norm_num [Real.dist_eq,trap])⟩

end Escape
end Lemmata.RiemannianOptimism.Plain

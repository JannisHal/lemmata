module

public import Lemmata.RiemannianOptimism.Proof.Plain.Scalar

@[expose] public section

namespace Lemmata.RiemannianOptimism.Plain

open Lemmata.Riemannian

noncomputable section Rounds

/-- The oracles return partial gradients of `f`, not of `-f`. No objective
values are used by the round. -/
structure Game {M N : Type*} (T : M → Type*) (S : N → Type*) where
  f : M → N → ℝ
  gx : ∀ x, N → T x
  gy : M → ∀ y, S y
  L : ℝ
  κ : ℝ

structure Output (M N : Type*) where
  a : M
  b : N
  x : M
  y : N
  cost : ℕ

variable {M N : Type*} [MetricSpace M] [MetricSpace N]
  {T : M → Type*} [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)]
  [GeodesicSpace M T] {S : N → Type*} [∀ y, NormedAddCommGroup (S y)]
  [∀ y, InnerProductSpace ℝ (S y)] [GeodesicSpace N S]

/-- The radius observed at the secondary pair, before either hint solve. -/
def Game.radius (G : Game T S) (x : M) (y : N) := 1/(4*G.L) * max ‖G.gx x y‖ ‖G.gy x y‖

def condition (κ r : ℝ) := 1/4 + zeta κ (3*r)

def budget (L κ r c : ℝ) :=
  steps (condition κ r) (1/(4*L) * riodaPrecisionUnconstrained L κ r c)

/-- Given the radius from the two pilots, take `n` plain steps for each
hint and each loss. The charge includes the pilots and does not assume
reuse of their values as the first gradients of the hints. -/
def Game.advance [HasExpMap M T] [HasExpMap N S] (G : Game T S) (c r : ℝ) (x : M) (y : N) : Output M N :=
  let K := condition G.κ r
  let γ := 1/(4*G.L)
  let n := budget G.L G.κ r c
  let left := fun w => gd (field (fun u => G.gx u w) γ x) K x n
  let right := fun z => gd (field (fun v => -G.gy z v) γ y) K y n
  let a := left y
  let b := right x
  ⟨a,b,left b,right a,2+4*n⟩

/-- Two pilot queries fix the common radius, step and budget. -/
def Game.play [HasExpMap M T] [HasExpMap N S] (G : Game T S) (c : ℝ) (x : M) (y : N) : Output M N :=
  G.advance c (G.radius x y) x y

/-- Local assumptions for an unconstrained RIODA round. -/
structure Regular (G : Game T S) (X : Set M) (Y : Set N) (μ : ℝ) : Prop where
  x : GConvexSet X
  y : GConvexSet Y
  left : CurvatureBounds M G.κ 0
  right : CurvatureBounds N G.κ 0
  neg : G.κ ≤ 0
  pos : 0 < G.L
  nonneg : 0 ≤ μ
  cvx : StronglyConvexConcaveOn X Y G.f G.gx G.gy μ
  lip : SaddleLipschitzOn X Y G.gx G.gy G.L

/-- All four infinite paths stay in the local balls. In the actual round only
`budget` steps of each are taken. -/
def LocalPaths [HasExpMap M T] [HasExpMap N S] (G : Game T S) (x : M) (y : N) (a : M) (b : N) : Prop :=
  let r := G.radius x y
  let K := condition G.κ r
  let γ := 1/(4*G.L)
  let left := fun w => gd (field (fun u => G.gx u w) γ x) K x
  let right := fun z => gd (field (fun v => -G.gy z v) γ y) K y
  ∀ i, dist (left y i) x ≤ 2*r ∧ dist (right x i) y ≤ 2*r ∧
    dist (left b i) x ≤ 3*r ∧ dist (right a i) y ≤ 3*r

private theorem loss_bound {r d γ L a b : ℝ} (hγ : 0 < γ) (he : γ*L = 1/4)
    (ha : γ*a ≤ r) (hb : b ≤ L*d + a) (hd : d ≤ 2*r) : 2*(γ*b) ≤ 3*r := by
  have h := mul_le_mul_of_nonneg_left hb hγ.le
  rw [mul_add,← mul_assoc,he] at h
  linarith only [h,ha,hd]

/-- **Corollary 6, one computed round.** The same observable budget works
for all four solves. No exact proximal point or initial saddle distance is an input. -/
theorem play_spec [HasExpMap M T] [HasExpMap N S] [CompleteSpace M] [CompleteSpace N]
    {G : Game T S} {X : Set M} {Y : Set N} {μ c : ℝ} (h : Regular G X Y μ)
    (hc : 1 ≤ c) {x : M} {y : N} (hx : x ∈ X) (hy : y ∈ Y)
    (hX : Metric.closedBall x (3*G.radius x y) ⊆ X) (hY : Metric.closedBall y (3*G.radius x y) ⊆ Y) : (
    let r := G.radius x y
    let z := G.play c x y
    z.cost = 2+4*budget G.L G.κ r c ∧ LocalPaths G x y z.a z.b ∧
      ∃ qx px qy py, IsRIODAStep X Y G.f (1/(4*G.L)) (riodaPrecisionUnconstrained G.L G.κ r c)
        x y qx px qy py z.a z.b z.x z.y ∧ dist qx x ≤ r ∧ dist qy y ≤ r) := by
  intro r z
  let γ := 1/(4*G.L)
  let ε := riodaPrecisionUnconstrained G.L G.κ r c
  let K := condition G.κ r
  let n := budget G.L G.κ r c
  have hL := h.pos
  have hγ : 0 < γ := by unfold γ; positivity
  have he : γ*G.L = 1/4 := by unfold γ; field_simp
  have hε : 0 < ε := by
    have := one_le_unconstrained (R := r) h.neg hc
    unfold ε riodaPrecisionUnconstrained
    exact mul_pos (by positivity) (lt_min (by norm_num) (inv_pos.mpr (by linarith)))
  have ht : γ*ε ≤ 1/2 := by
    have H := two_mul_riodaPrecisionUnconstrained_le (R := r) h.pos h.neg hc
    unfold γ ε; linarith only [H]
  have ax : γ*‖G.gx x y‖ ≤ r := mul_le_mul_of_nonneg_left (le_max_left ..) hγ.le
  have ay : γ*‖G.gy x y‖ ≤ r := mul_le_mul_of_nonneg_left (le_max_right ..) hγ.le
  have hr : 0 ≤ r := (by positivity : 0 ≤ γ*‖G.gx x y‖).trans ax
  have hk : 1 ≤ K := by unfold K condition; linarith only [one_le_zeta G.κ (by positivity : 0 ≤ 3*r)]
  have hs : γ*G.L + zeta G.κ (3*r) ≤ K := by rw [he]; exact le_rfl
  have hn : steps K (γ*ε) ≤ n := le_rfl
  have left (w : N) (hw : w ∈ Y) (hb : 2*(γ*‖G.gx x w‖) ≤ 3*r) :=
    solve_spec h.left.1 h.left.2.1 le_rfl h.x hγ he.le ((h.cvx.1 w hw).gConvexOn h.nonneg)
      (h.lip.1 w hw) hb hX hk hs hε ht hn
  have right (v : M) (hv : v ∈ X) (hb : 2*(γ*‖G.gy v y‖) ≤ 3*r) :=
    solve_spec h.right.1 h.right.2.1 le_rfl h.y hγ he.le ((h.cvx.2 v hv).gConvexOn h.nonneg)
      (lipschitzGrad_neg (h.lip.2.1 v hv)) (by simpa only [norm_neg] using hb) hY hk hs hε ht hn
  obtain ⟨ha,_,qx,hqx,dx,hax⟩ := left y hy (by linarith)
  obtain ⟨hb,_,qy,hqy,dy,hby⟩ := right x hx (by linarith)
  simp only [norm_neg] at hb dy
  have ha' : z.a ∈ X := (ha n).1
  have hb' : z.b ∈ Y := (hb n).1
  have da : dist z.a x ≤ 2*r := (ha n).2.trans (by gcongr)
  have db : dist z.b y ≤ 2*r := (hb n).2.trans (by gcongr)
  have hbx : ‖G.gx x z.b‖ ≤ G.L * dist z.b y + ‖G.gx x y‖ :=
    (norm_le_norm_sub_add _ _).trans (add_le_add_left (h.lip.2.2.1 x hx z.b hb' y hy) _)
  have hay : ‖G.gy z.a y‖ ≤ G.L * dist z.a x + ‖G.gy x y‖ :=
    (norm_le_norm_sub_add _ _).trans (add_le_add_left (h.lip.2.2.2 y hy z.a ha' x hx) _)
  have bx := loss_bound hγ he ax hbx db
  have by' := loss_bound hγ he ay hay da
  obtain ⟨hl,_,px,hpx,_,hlx⟩ := left z.b hb' bx
  obtain ⟨hr',_,py,hpy,_,hry⟩ := right z.a ha' by'
  simp only [norm_neg] at hr'
  refine ⟨rfl,fun i => ⟨(ha i).2.trans ?_,(hb i).2.trans ?_,(hl i).2.trans bx,(hr' i).2.trans by'⟩,
    qx,px,qy,py,⟨⟨hqx,hpx,ha',(hl n).1,hax,hlx⟩,⟨hqy,hpy,hb',(hr' n).1,hby,hry⟩⟩,
    dx.trans ax,dy.trans ay⟩ <;> gcongr

end Rounds
end Lemmata.RiemannianOptimism.Plain

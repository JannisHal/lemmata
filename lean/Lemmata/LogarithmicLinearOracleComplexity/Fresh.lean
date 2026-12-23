module
public import Lemmata.LogarithmicLinearOracleComplexity.Invariants

/-! Appendix C. A fresh search, the surviving ball for outer cuts and the
product bound. The depth parameter also covers centers other than centroids. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Module Real
open scoped RealInnerProductSpace
namespace Lemmata.LogarithmicLinearOracleComplexity.PDL.Fresh
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {p : Parameters}
  {b : Data μ p} {z : E} {ξ R : ℝ} {n : ℕ} {A : Set E}

def P (z : E) (ξ : ℝ) (A : Set E) := directions (body ∅ 1) A z ξ
def ball (E : Type*) [NormedAddCommGroup E] := Metric.closedBall (0:E) 1

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem mem {q : E} : q ∈ P z ξ A ↔ ‖q‖ ≤ 1 ∧ ∀ a ∈ A, ξ ≤ ⟪q,a-z⟫ := by
  simp [P,directions,width (show (0:ℝ) ≤ 1 by norm_num)]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem init : P z ξ ∅ = ball E := by ext; simp [mem,ball,Metric.mem_closedBall]

inductive Failures (b : Data μ p) (z : E) (ξ : ℝ) : Set E → ℕ → Prop
  | start : Failures b z ξ ∅ 0
  | add {A n q a} (prev : Failures b z ξ A n) (c : Center μ p (P z ξ A) q)
      (atom : Atom b.C q a) (lt : ⟪q,a-z⟫ < ξ) : Failures b z ξ (insert a A) (n+1)

theorem Failures.bound (h : Failures b z ξ A n) :
    A.Finite ∧ A ⊆ b.C ∧ μ.real (P z ξ A) ≤ (1-p.β)^n * μ.real (ball E) := by
  induction h with
  | start => simp [init]
  | @add A n q a _ c atom lt ih =>
    refine ⟨ih.1.insert _,insert_subset atom.1 ih.2.1,?_⟩
    rw [pow_succ',mul_assoc]
    have depth : p.β*μ.real (P z ξ A) ≤ μ.real (P z ξ A ∩ {v | ⟪v,a-z⟫ ≤ ⟪q,a-z⟫}) := by
      simpa only [real_inner_comm (a-z)] using c.left (a-z)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih.2.2 (by linarith [p.half]))
    exact failedCut (dirCompact one_pos) (dirCompact one_pos)
      (fun _ hv => ⟨hv.1,fun x hx => hv.2 x (mem_insert_of_mem _ hx)⟩)
      (F := fun v => ⟪v,a-z⟫) (by fun_prop) (z := q) depth
      (fun _ hv => lt.trans_le (hv.2 a (mem_insert _ _)))

def target (μ : Measure E) (p : Parameters) (R ξ : ℝ) :=
  (ξ/(2*R))^p.d * μ.real (ball E)

theorem Failures.cost (h : Failures b z ξ A n) (hr : 0 < R) (hx : 0 < ξ)
    (go : target μ p R ξ ≤ μ.real (P z ξ A)) :
    (n:ℝ)+1 ≤ 1 + p.d*log (2*R/ξ)/p.b := by
  have hp : 0 < μ.real (ball E) :=
    positive (isCompact_closedBall _ _) one_pos Subset.rfl
  have hβ : 0 < 1-p.β := by linarith [p.half]
  have hle : (ξ/(2*R))^p.d ≤ (1-p.β)^n :=
    le_of_mul_le_mul_right (go.trans h.bound.2.2) hp
  have hl := log_le_log (by positivity) hle
  rw [log_pow,log_pow,log_div hx.ne' (by positivity)] at hl
  rw [add_comm,log_div (by positivity) hx.ne']
  apply add_le_add le_rfl
  rw [le_div_iff₀ p.constants.2.2.1,Parameters.b]
  linarith

theorem Failures.mixture (h : Failures b z ξ A n) (hr : 0 < R) (hx : 0 < ξ)
    (small : ξ/(2*R) ≤ 1/3) (radius : ∀ a ∈ b.C, ‖a-z‖ ≤ 2*R)
    (stop : μ.real (P z ξ A) < target μ p R ξ) :
    ∃ x ∈ convexHull ℝ A, ‖x-z‖ ≤ 3*ξ := by
  let t := ξ/(2*R)
  have ht : 0 < t := by unfold t; positivity
  have aux (u : E) (hu : ‖u‖ ≤ 1) (sep : ∀ a ∈ A, 3*ξ ≤ ⟪u,a-z⟫) : False := by
    apply stop.not_ge
    unfold target
    rw [← b.dim,← scaleVolume μ _ ((2/3:ℝ) • u) ht.le]
    apply measureReal_mono _ (dirCompact one_pos).measure_lt_top.ne
    rintro _ ⟨v,hv,rfl⟩
    have hv' : ‖v‖ ≤ 1 := by simpa [ball,Metric.mem_closedBall] using hv
    have hn : ‖t • v‖ ≤ t := by
      rw [norm_smul,Real.norm_of_nonneg ht.le]
      exact mul_le_of_le_one_right ht.le hv'
    apply mem.mpr
    constructor
    · refine (norm_add_le _ _).trans ?_
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2/3)]
      change t ≤ 1/3 at small
      linarith
    · intro a ha
      have hh := (abs_real_inner_le_norm (t • v) (a-z)).trans
        (mul_le_mul hn (radius a (h.bound.2.1 ha)) (norm_nonneg _) ht.le)
      rw [show t*(2*R) = ξ from div_mul_cancel₀ _ (by positivity)] at hh
      rw [inner_add_left,real_inner_smul_left]
      linarith [(abs_le.mp hh).1,sep a ha]
  have ne : A.Nonempty := by
    by_contra! hA
    exact aux 0 (by simp) (by simp [hA])
  obtain ⟨x,hx',_,hs⟩ := projectionPair (h.bound.1.isCompact_convexHull ℝ)
    (ne.mono (subset_convexHull ℝ _)) (convex_convexHull ℝ _) zero_le_one z
  refine ⟨x,hx',?_⟩
  by_contra! hn
  exact aux _ (radial_norm zero_le_one (x-z))
    (fun a ha => by simpa using hn.le.trans (by simpa using hs a (subset_convexHull ℝ _ ha)))

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem separate {C : Set E} {q a : E} (hq : q ∈ P z ξ A) (ha : Atom C q a)
    (hx : 0 < ξ) (test : ξ ≤ ⟪q,a-z⟫) :
    ‖radial 1 q‖ = 1 ∧ ∀ y ∈ C, ξ ≤ ⟪radial 1 q,y-z⟫ := by
  have hn : q ≠ 0 := by intro e; rw [e,inner_zero_left] at test; linarith
  refine ⟨(unit hn).1,fun y hy => ?_⟩
  rw [radial,real_inner_smul_left,one_div,le_inv_mul_iff₀ (norm_pos_iff.mpr hn)]
  have h := mul_le_of_le_one_left hx.le (mem.mp hq).1
  rw [inner_sub_right] at test
  rw [inner_sub_right]
  linarith [ha.2 _ hy]

variable {l : Log b} {r : Region b} {J F N : ℕ} {ε : ℝ}

/-- The last call of a search follows n failures while the volume
threshold still permits a query. -/
def Last (r : Region b) (R ξ : ℝ) (n : ℕ) :=
  ∃ A, Failures b r.z ξ A n ∧ target μ p R ξ ≤ μ.real (P r.z ξ A)

def perTest (p : Parameters) (R ξ : ℝ) := 1 + p.d*log (2*R/ξ)/p.b

theorem Last.cost (h : Last r R ξ n) (hr : 0 < R) (hx : 0 < ξ) :
    (n:ℝ)+1 ≤ perTest p R ξ := by
  obtain ⟨_,h,hg⟩ := h
  exact h.cost hr hx hg

/-- An objective cut or a central cut with the stronger separator in
the final LP. The latter follows from the recorded LMO support. -/
inductive Branch (l : Log b) (z : E) (ξ : ℝ) : E → ℝ → ℕ → Prop
  | obj {x g u} (rec : (x,g) ∈ l.h.eval) (hu : ‖u‖ = 1) (hg : g = ‖g‖ • u) :
      Branch l z ξ u (max 0 ⟪u,x-z⟫) 1
  | sep {q a} (rec : (q,a) ∈ l.h.lmo) (hq : ‖q‖ ≤ 1) (test : ξ ≤ ⟪q,a-z⟫) :
      Branch l z ξ (-q) 0 0

omit [BorelSpace E] in
theorem Branch.retainBall {u : E} {t : ℝ} {i : ℕ} (h : Branch l z ξ u t i)
    (hx : 0 < ξ) (gap : 4*ξ*b.G ≤ l.gap) {y : E} (hy : ‖y-l.y‖ ≤ ξ) :
    ⟪u,y-z⟫ ≤ t := by
  cases h with
  | @obj x g u rec hu hg =>
    have w := History.normalizedSlack l.valid l.sol hx b.hg gap rec hg
    have d := real_inner_le_norm u (y-l.y)
    rw [hu,one_mul,inner_sub_right] at d
    rw [inner_sub_right] at w
    refine le_trans ?_ (le_max_right _ _)
    rw [inner_sub_right,inner_sub_right]
    linarith
  | @sep q a rec hq test =>
    have w : 0 ≤ ⟪q,l.y-a⟫ := l.sol.feasible.1.2 _ rec
    have d := (real_inner_le_norm q (l.y-y)).trans
      (mul_le_mul hq (by rwa [norm_sub_rev] : ‖l.y-y‖ ≤ ξ) (norm_nonneg _) zero_le_one)
    rw [inner_sub_right] at w d test
    rw [inner_neg_left,inner_sub_right]
    linarith

/-- Outer cuts of a prefix, indexed by its final log. -/
inductive Prefix (l : Log b) (R ξ : ℝ) : Region b → ℕ → ℕ → ℕ → Prop
  | seed {y} (c : Center μ p (cube b.x (2*b.D)) y) :
      Prefix l R ξ (Region.seed b c) 0 1 0
  | step {r J F N u t i n} (pre : Prefix l R ξ r J F N) (last : Last r R ξ n)
      (branch : Branch l r.z ξ u t i) (hu : u ≠ 0) (ht : 0 ≤ t)
      (hs : t ≤ p.α*spanWidth r.X u) {y} (cy : Center μ p (retain r.X r.z u t) y) :
      Prefix l R ξ (r.recenter u t hu ht hs cy) (J+1) (F+i) (N+(n+1))

theorem Prefix.estimate (h : Prefix l R ξ r J F N) (hr : 0 < R) (hx : 0 < ξ)
    (gap : 4*ξ*b.G ≤ l.gap) :
    Metric.closedBall l.y ξ ⊆ r.X ∧
    J*p.c ≤ log (μ.real (Region.start b).X) - log (μ.real r.X) ∧
    F ≤ 1+J ∧ (N:ℝ) ≤ J*perTest p R ξ := by
  induction h with
  | seed cy =>
    have ht := (History.certificate l.valid l.sol b.start).2.2.2
    have hd := le_of_mul_le_mul_right (gap.trans ht) b.hg
    have hy : l.y ∈ cube b.x b.D := l.box ▸ l.sol.feasible.1.1
    refine ⟨fun y h => cubeMargin hy ?_,?_,by decide,by simp⟩
    · rw [Metric.mem_closedBall,dist_eq_norm] at h
      linarith
    · simp [Region.start,Region.seed]
  | @step r J F N u t i n pre last branch hu ht hs y cy ih =>
    let r' := r.recenter u t hu ht hs cy
    have c := ((cut r.solid r.center hu ht hs).2 _ cy.mem).some
    have v := (c.change b.dim r.pos.le (dirCompact (A := l.archive) r.pos)).1
    have hl := log_le_log r'.solid.pos v
    rw [log_mul (by linarith [p.half]) r.solid.pos.ne'] at hl
    have hi : i ≤ 1 := by cases branch <;> decide
    refine ⟨fun w hw => ⟨ih.1 hw,branch.retainBall hx gap ?_⟩,?_,by omega,?_⟩
    · rwa [Metric.mem_closedBall,dist_eq_norm] at hw
    · push_cast
      change _ ≤ _ - log (μ.real r'.X)
      have := ih.2.1
      unfold Parameters.c at *
      linarith
    · push_cast
      linarith [ih.2.2.2,last.cost hr hx]

theorem Prefix.cost (h : Prefix l R ξ r J F N) (hr : R = 2*b.D*√p.d)
    (hx : 0 < ξ) (gap : 4*ξ*b.G ≤ l.gap) (last : Last r R ξ n) :
    (J:ℝ) ≤ p.d*log (R/ξ)/p.c ∧ F+1 ≤ J+2 ∧
      (N:ℝ)+(n+1) ≤ (J+1:ℝ)*perTest p R ξ := by
  have hd := b.hd
  have hp := p.dim
  have hR : 0 < R := by rw [hr]; positivity
  obtain ⟨lower,hj,hf,hn⟩ := h.estimate hR hx gap
  have hi := (Region.start b).solid.pos
  have hf' := r.solid.pos
  have outer := (Region.start b).outerBall
  rw [← hr] at outer
  have hl := log_le_log (div_pos hi hf')
    (volumeRatio μ hR.le hx hf' outer lower r.solid.compact)
  rw [log_div hi.ne' hf'.ne',log_pow,b.dim] at hl
  exact ⟨(le_div_iff₀ p.constants.2.2.2.1).mpr (hj.trans hl),by omega,
    by linarith [last.cost hR hx]⟩

theorem narrow {x g u : E} (he : 0 < ε) (eq : ξ = p.α*ε/(12*b.G))
    (rec : (x,g) ∈ l.h.eval) (hu : ‖u‖ = 1) (hg : g = ‖g‖ • u)
    (near : ‖x-r.z‖ ≤ 3*ξ) (hy : l.y ∈ r.X)
    (thin : p.α*spanWidth r.X u < ⟪u,x-r.z⟫) : l.gap < ε := by
  have hn : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  obtain ⟨_,_,_,_,_,_,hw⟩ := extrema r.solid hn
  have ht := real_inner_le_norm u (x-r.z)
  rw [hu,one_mul] at ht
  have hG := b.hg
  obtain ⟨ha,ha',_⟩ := p.constants
  have hx : 3*ξ = p.α*(ε/(4*b.G)) := by rw [eq]; ring
  have w := lt_of_mul_lt_mul_left (thin.trans_le (ht.trans (near.trans_eq hx))) ha.le
  have w' := hw _ r.center.mem _ hy
  have hl : ⟪u,x-l.y⟫ ≤ ε/(4*b.G) + ε/(4*b.G) := by
    rw [← sub_add_sub_cancel x r.z l.y,inner_add_right]
    exact add_le_add (ht.trans (near.trans (hx.le.trans (mul_le_of_le_one_left
      (by positivity) ha')))) (w'.trans w.le)
  have hs : l.gap ≤ ⟪g,x-l.y⟫ := History.slack l.sol rec
  rw [hg,real_inner_smul_left] at hs
  refine lt_of_le_of_lt (hs.trans (mul_le_mul_of_nonneg_left hl (norm_nonneg _))) ?_
  have hnorm : ‖g‖ ≤ b.G := (l.valid.fo _ rec).2.2
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hnorm (by positivity)) ?_
  field_simp
  linarith

def constant (p : Parameters) := (p.factor+5)/p.c + 2/log 2

/-- External calls of all completed cuts plus one last test. -/
theorem Prefix.rate (h : Prefix l R ξ r J F N) (hr : R = 2*b.D*√p.d)
    (eq : ξ = p.α*ε/(12*b.G)) (he : 0 < ε) (hlt : ε < b.D*b.G)
    (gap : ε < l.gap) (last : Last r R ξ n) :
    (let S := log (2*p.d*b.D*b.G/ε)
    (F:ℝ)+1 ≤ constant p*p.d*S ∧
    (N:ℝ)+(n+1) ≤ (constant p)^2*p.d^2*S^2) := by
  intro S
  obtain ⟨ha,ha',hb,hc,_⟩ := p.constants
  obtain ⟨hA,hα,_,hroot⟩ := p.depthFactors
  have hd : (1:ℝ) ≤ p.d := by exact_mod_cast p.dim
  have hD := b.hd
  have hG := b.hg
  have hx : 0 < ξ := by rw [eq]; positivity
  have hR : 0 < R := by rw [hr]; positivity
  have hgap : 4*ξ*b.G ≤ l.gap := by
    rw [eq,show 4*(p.α*ε/(12*b.G))*b.G = p.α*ε/3 by field_simp; ring]
    nlinarith
  obtain ⟨hj,hf,hn⟩ := h.cost hr hx hgap last
  have ht := log_pos (show (1:ℝ) < 2 by norm_num)
  have heq : S = log (2*p.d)+log (b.D*b.G/ε) := by
    unfold S
    rw [show 2*p.d*b.D*b.G/ε = 2*p.d*(b.D*b.G/ε) by ring,log_mul (by positivity) (by positivity)]
  have hs := log_nonneg ((le_div_iff₀ he).mpr (by linarith) : 1 ≤ b.D*b.G/ε)
  have hl := log_le_log (by norm_num) (show (2:ℝ) ≤ 2*p.d by linarith)
  have hS : log 2 ≤ S := by linarith
  have hs' := ht.trans_le hS
  have hscale : log (2*R/ξ) ≤ (p.factor+5)*S := by
    have hh := (log_le_log (by positivity) (div_le_div_of_nonneg_right
      p.divisorBounds.1 ha.le)).trans hα
    have hh' := log_le_log (by norm_num) (show (3:ℝ) ≤ 2^2 by norm_num)
    rw [log_pow] at hh'
    push_cast at hh'
    rw [show 2*R/ξ = (4/p.α)*(4*√p.d)*3*(b.D*b.G/ε) by rw [hr,eq]; field_simp; ring,
      log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_left (show log (2*p.d) ≤ S by linarith)
      (show 0 ≤ p.factor by linarith)]
  have one : 2 ≤ 2/log 2*p.d*S := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ ht]
    nlinarith
  have aux {a c : ℝ} (h₁ : a ≤ (p.factor+5)*S) (h₂ : p.c ≤ c) :
      p.d*a/c + 2 ≤ constant p*p.d*S := by
    unfold constant
    rw [add_mul,add_mul]
    refine add_le_add ?_ one
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,mul_comm (p.factor+5),mul_assoc]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (by positivity))
      (hc.trans_le h₂).le).trans (div_le_div_of_nonneg_left (by positivity) hc h₂)
  have hj' := aux ((log_le_log (div_pos hR hx)
    (div_le_div_of_nonneg_right (show R ≤ 2*R by linarith) hx.le)).trans hscale) le_rfl
  have hc' : p.c ≤ p.b := by
    unfold Parameters.c Parameters.b
    exact neg_le_neg (log_le_log (by linarith [p.half]) (by linarith [p.depth]))
  have hp : perTest p R ξ ≤ constant p*p.d*S := by
    unfold perTest
    linarith [aux hscale hc']
  have hf' : (F:ℝ)+1 ≤ J+2 := by exact_mod_cast hf
  refine ⟨hf'.trans (by linarith),hn.trans ?_⟩
  rw [← mul_pow,← mul_pow,pow_two]
  exact (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (J:ℝ)+1)).trans
    (mul_le_mul_of_nonneg_right (by linarith) (by linarith))

end Lemmata.LogarithmicLinearOracleComplexity.PDL.Fresh

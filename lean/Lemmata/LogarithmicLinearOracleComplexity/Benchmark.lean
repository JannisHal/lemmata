module
public import Lemmata.LogarithmicLinearOracleComplexity.Flight
@[expose] public section
noncomputable section
open Real Module Set
open scoped RealInnerProductSpace
namespace Lemmata.LogarithmicLinearOracleComplexity.Ell
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {D G : ℝ} {x : E} {d T : ℕ}

/-- Fixed selections implement caching. Values outside the declared query
domains are immaterial. The objective on C is the restriction of f. -/
structure Input (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] where
  x : E
  D : ℝ
  G : ℝ
  hd : 0 < D
  hg : 0 < G
  dim : 0 < finrank ℝ E
  C : Set E
  convex : Convex ℝ C
  seed : x ∈ C
  incl : C ⊆ Metric.closedBall x D
  f : E → ℝ
  hf : ConvexOn ℝ (Metric.closedBall x D) f
  lip : Lip f (Metric.closedBall x D) G
  grad : E → E
  atom : E → E
  fo : ∀ z ∈ interior (Metric.closedBall x D), Supports f (Metric.closedBall x D) z (grad z)
  lm : ∀ p, Atom C p (atom p)

namespace Input
variable (b : Input E)

def Y := Metric.closedBall b.x b.D
def z (Q : Box (Joint E)) := Q.center.ofLp.1
def p (Q : Box (Joint E)) := Q.center.ofLp.2

def normal (Q : Box (Joint E)) : Joint E :=
  if b.D ≤ ‖z Q-b.x‖ then pack (z Q-b.x,0)
  else if b.G ≤ ‖p Q‖ then pack (0,p Q)
  else pack (b.grad (z Q)-p Q,z Q-b.atom (p Q))

def productive (Q : Box (Joint E)) := ‖z Q-b.x‖ < b.D ∧ ‖p Q‖ < b.G

theorem interior {Q : Box (Joint E)} (h : b.productive Q) : z Q ∈ interior b.Y :=
  Metric.ball_subset_interior_closedBall (by rw [Metric.mem_ball,dist_eq_norm]; exact h.1)

include b in
theorem dimJoint : 1 < (finrank ℝ (Joint E) : ℝ) := by
  have hd : (1:ℝ) ≤ finrank ℝ E := by exact_mod_cast b.dim
  rw [dimension]
  push_cast
  linarith

open scoped Classical
def boxes : ℕ → Box (Joint E)
  | 0 => initial b.x b.hd b.hg
  | i+1 => let Q := boxes i
           if h : b.normal Q = 0 then Q else Q.next b.dimJoint h

def calls (T : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range T).filter fun i => b.productive (b.boxes i)

theorem call_iff {i : ℕ} : i ∈ b.calls T ↔ i < T ∧ b.productive (b.boxes i) := by
  simp [calls]

theorem sub (T : ℕ) : b.calls T ⊆ Finset.range T :=
  fun _ h => Finset.mem_range.mpr (b.call_iff.mp h).1

def live (T : ℕ) := ∀ i < T, b.normal (b.boxes i) ≠ 0

def flight (h : b.live T) : Flight E T where
  Q := b.boxes
  e i := b.normal (b.boxes i)
  g i := b.grad (z (b.boxes i))
  s i := b.atom (p (b.boxes i))
  I := b.calls T
  sub := b.sub T
  dim := b.dimJoint
  nz := h
  next i hi := by rw [boxes]; simp only [dite_eq_right (h i hi)]

theorem valid (h : b.live T) : (b.flight h).cuts.Valid b.C b.Y b.f b.G := by
  have prod (i) (hi : i ∈ (b.flight h).cuts.I) := (b.call_iff.mp (show i ∈ b.calls T from hi)).2
  refine ⟨fun i hi => interior_subset (b.interior (prod i hi)),
    fun i hi => b.fo _ (b.interior (prod i hi)),fun i _ => b.lm _,?_,?_⟩
  · intro i hi y q
    obtain ⟨hz,hp⟩ := prod i hi
    change ⟪b.normal (b.boxes i),(b.boxes i).center-pack (y,q)⟫ = _
    rw [normal,ite_eq_right hz.not_ge,ite_eq_right hp.not_ge,WithLp.prod_inner_apply]
    rfl
  · intro i hi hn y hy q hq
    have hh : ¬b.productive (b.boxes i) :=
      fun hp => hn (b.call_iff.mpr ⟨Finset.mem_range.mp hi,hp⟩)
    change 0 ≤ ⟪b.normal (b.boxes i),(b.boxes i).center-pack (y,q)⟫
    unfold normal
    split
    next ht =>
      rw [WithLp.prod_inner_apply]
      change 0 ≤ ⟪z (b.boxes i)-b.x,z (b.boxes i)-y⟫ + ⟪(0:E),p (b.boxes i)-q⟫
      rw [inner_zero_left,add_zero]
      rw [Y,Metric.mem_closedBall,dist_eq_norm] at hy
      exact radialSeparation (hy.trans ht)
    next ht =>
      split
      next hp =>
        rw [WithLp.prod_inner_apply]
        change 0 ≤ ⟪(0:E),z (b.boxes i)-y⟫ + ⟪p (b.boxes i),p (b.boxes i)-q⟫
        rw [inner_zero_left,zero_add]
        simpa using radialSeparation (x := p (b.boxes i)) (y := q) (o := 0)
          (by simpa using hq.trans hp)
      next hp => exact False.elim (hh ⟨lt_of_not_ge ht,lt_of_not_ge hp⟩)

theorem zero {Q : Box (Joint E)} (h : b.normal Q = 0) :
    b.productive Q ∧ ∀ x ∈ b.C, b.f (b.atom (p Q)) ≤ b.f x := by
  unfold normal at h
  split at h
  next ht =>
    have he : z Q - b.x = 0 := congrArg (fun w : Joint E => w.ofLp.1) h
    rw [he,norm_zero] at ht
    exact False.elim (b.hd.not_ge ht)
  next ht =>
    split at h
    next hp =>
      have he : p Q = 0 := congrArg (fun w : Joint E => w.ofLp.2) h
      rw [he,norm_zero] at hp
      exact False.elim (b.hg.not_ge hp)
    next hp =>
      have prod : b.productive Q := ⟨lt_of_not_ge ht,lt_of_not_ge hp⟩
      exact ⟨prod,earlyStop b.incl (b.fo _ (b.interior prod)) (b.lm _)
        (congrArg (fun w : Joint E => w.ofLp.1) h) (congrArg (fun w : Joint E => w.ofLp.2) h)⟩

/-- Either the first zero cut, including its productive call, or a full run. -/
theorem forward (T : ℕ) :
    (∃ i < T, b.live i ∧ b.normal (b.boxes i) = 0 ∧ (b.calls (i+1)).card ≤ T ∧
      b.atom (p (b.boxes i)) ∈ b.C ∧
      ∀ x ∈ b.C, b.f (b.atom (p (b.boxes i))) - b.f x ≤ 0) ∨ b.live T := by
  classical
  by_cases h : ∃ i, i < T ∧ b.normal (b.boxes i) = 0
  · let i := Nat.find h
    obtain ⟨hi,hz⟩ := Nat.find_spec h
    exact .inl ⟨i,hi,fun j hj he => Nat.find_min h hj ⟨hj.trans hi,he⟩,hz,
      (Finset.card_le_card (b.sub _)).trans (by rw [Finset.card_range]; exact hi),
      (b.lm _).1,fun x hx => sub_nonpos.mpr ((b.zero hz).2 x hx)⟩
  · exact .inr fun i hi he => h ⟨i,hi,he⟩

def weights (a : Flight E T) (h : Joint E) (i : ℕ) :=
  (a.weight h i + a.weight (-h) i) /
    a.cuts.mass (fun j => a.weight h j + a.weight (-h) j)

theorem full {ε : ℝ} (he : 0 < ε) (hlt : ε < b.D*b.G)
    (ht : T = budget (finrank ℝ E) b.D b.G ε) (live : b.live T)
    {h : Joint E} (s : (b.boxes 0).Shortest (b.boxes T) h) :
    let a := b.flight live
    let w := weights a h
    (b.calls T).card ≤ T ∧ (∀ i < T, 0 ≤ w i) ∧ a.cuts.mass w = 1 ∧
      a.cuts.mix w ∈ b.C ∧ (∀ x ∈ b.C, b.f (a.cuts.mix w) - b.f x ≤ a.residual w) ∧
      a.residual w ≤ ε := by
  let a := b.flight live
  let w := weights a h
  obtain ⟨geo⟩ := a.geometry b.hd b.hg (x := b.x) (by change b.boxes 0 = _; rw [boxes]) s
  have diam (x : E) (hx : x ∈ b.Y) (y : E) (hy : y ∈ b.Y) : ‖x-y‖ ≤ 2*b.D := by
    rw [Y,Metric.mem_closedBall,dist_eq_norm] at hx hy
    rw [← sub_sub_sub_cancel_right x y b.x]
    exact (norm_sub_le _ _).trans (by linarith)
  have aux (x) (hx : x ∈ b.C) :
      a.cuts.I.card ≤ budget (finrank ℝ E) b.D b.G ε ∧
      (∀ i ∈ a.cuts.T, 0 ≤ w i) ∧ a.cuts.mass w = 1 ∧ a.cuts.mix w ∈ b.C ∧
      b.f (a.cuts.mix w)-b.f x ≤ a.residual w ∧ a.residual w ≤ ε := by
    obtain ⟨R,hR,ans⟩ := Cuts.extensionRun b.dim he hlt ht a.charts geo
      (a.pass h s.normalized) (a.negativePass h s.normalized)
      (b.valid live) b.hg.le b.convex b.incl b.hf b.lip diam
      (fun i hi => b.interior (b.call_iff.mp hi).2) (fun i hi => (b.call_iff.mp hi).2.2.le)
      (by
        intro i _
        exact continuous_const.inner (continuous_const.sub (WithLp.prod_continuous_toLp 2 E E))) hx
    have e : R = a.residual w := hR.unique (a.residualMax w)
    rw [e] at ans
    exact ans
  obtain ⟨hc,hn,hm,hf,_,he'⟩ := aux _ b.seed
  exact ⟨hc.trans ht.ge,fun i hi => hn i (Finset.mem_range.mpr hi),hm,hf,
    fun x hx => (aux x hx).2.2.2.2.1,he'⟩
end Input
end Lemmata.LogarithmicLinearOracleComplexity.Ell

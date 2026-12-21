module

public import Lemmata.RiemannianMinMax.Proof.Ramma.Budget
public import Lemmata.RiemannianMinMax.Proof.RelativeProx

@[expose] public section

namespace Lemmata.RiemannianMinMax.Ramma

open Lemmata.Riemannian Lemmata.RiemannianAcceleration

noncomputable section Acceleration

/-- The second component counts gradient and metric projection queries together.
A call of either kind costs one; the geometric operations are not charged. -/
abbrev Paid (A : Type*) := A × ℕ

/-- Accumulate charges, feeding the last answer to the next call. -/
def repeatCall {A : Type*} (step : A → Paid A) (a : A) : ℕ → Paid A
  | 0 => (a, 0)
  | n+1 =>
    let prev := repeatCall step a n
    let r := step prev.1
    (r.1, prev.2 + r.2)

theorem repeat_spec {A : Type*} {step : A → Paid A} {a : A} {P : A → Prop} {C : ℕ}
    (ha : P a) (hs : ∀ x, P x → P (step x).1 ∧ (step x).2 = C) (n : ℕ) :
    P (repeatCall step a n).1 ∧ (repeatCall step a n).2 = n*C := by
  induction n with
  | zero => exact ⟨ha, (Nat.zero_mul _).symm⟩
  | succ k ih =>
    have h := hs _ ih.1
    exact ⟨h.1, by simp only [repeatCall, ih.2, h.2, Nat.succ_mul]⟩

variable {M : Type*} [MetricSpace M] {T : M → Type*} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {D ξ : ℝ}

/-- A compact geodesically convex domain with a supplied metric projection and
the three comparison inequalities. `D` and `ξ` can be shared by two factors. -/
structure Domain (M : Type*) [MetricSpace M] {T : M → Type*} [∀ x, NormedAddCommGroup (T x)]
    [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] (D ξ : ℝ) where
  X : Set M
  κ : ℝ
  proj : M → M
  comp : IsCompact X
  cvx : GConvexSet X
  diam : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ D
  nonneg : 0 ≤ D
  penalty : riemaconPenalty κ D ≤ ξ
  geom : CurvatureBounds M κ 0
  project : ∀ x, IsProjection X x (proj x)

variable (A : Domain M D ξ)

include A in
theorem Domain.one : 1 ≤ ξ := (riemacon_penalty_bounds A.κ A.nonneg).1.trans A.penalty

/-- The uniformly controlled centers need not lie in the domain. -/
def Domain.Near (c : M) : Prop := ∀ u ∈ A.X, dist u c ≤ 2*D

theorem Domain.near {c : M} (h : c ∈ A.X) : A.Near c :=
  fun u hu => (A.diam u hu c h).trans (by linarith only [A.nonneg])

/-- The state keeps both the last center and the last answer so that the
certificate can refer to each one without another query. -/
structure Stage (T : M → Type*) where
  center : M
  answer : M
  dual : T answer
  cost : ℕ

/-- Both accelerations use this loop. Round zero makes a real subroutine call.
The mirror function is applied at the new center before transport to the answer. -/
structure Engine (T : M → Type*) where
  coeff : ℕ → ℝ
  mirror : ℕ → ∀ u : M, T u → T u → T u
  call : ℕ → M → Paid M

def Engine.run [HasExpMap M T] (E : Engine T) (D : ℝ) (s : M) : ℕ → Stage T
  | 0 =>
    let r := E.call 0 s
    ⟨s,r.1,0,r.2⟩
  | k+1 =>
    let h := E.run D s k
    let z := radialClip D h.dual
    let c := expMap h.answer (E.coeff k • z)
    let r := E.call (k+1) c
    let w := E.mirror k c (moveDual h.answer c z) (logMap c r.1)
    ⟨c,r.1,moveDual c r.1 w,h.cost + r.2⟩

namespace Engine

variable [HasExpMap M T] (E : Engine T) (s : M)

theorem answer (D : ℝ) (k : ℕ) :
    (E.run D s k).answer = (E.call k (E.run D s k).center).1 := by cases k <;> rfl

theorem coupling (D : ℝ) (k : ℕ) :
    logMap (E.run D s k).answer (E.run D s (k+1)).center =
      E.coeff k • radialClip D (E.run D s k).dual := by
  change logMap _ (expMap _ _) = _
  rw [logMap_expMap]

theorem centers (hs : s ∈ A.X) (hc : ∀ k, E.coeff k ∈ Set.Icc (0:ℝ) 1)
    (hcall : ∀ k c, A.Near c → (E.call k c).1 ∈ A.X) (k : ℕ) : A.Near (E.run D s k).center := by
  induction k with
  | zero => exact A.near hs
  | succ k ih =>
    have hy : (E.run D s k).answer ∈ A.X := by rw [E.answer]; exact hcall _ _ ih
    intro u hu
    rw [dist_comm]
    exact riemacon_center_dist_le A.nonneg (hc k) (E.coupling s D k) (A.diam _ hy _ hu)

theorem cost {n C : ℕ} (h : ∀ k ≤ n, (E.call k (E.run D s k).center).2 = C) :
    (E.run D s n).cost = (n+1)*C := by
  induction n with
  | zero => exact (h 0 le_rfl).trans (Nat.one_mul _).symm
  | succ k ih =>
    change (E.run D s k).cost + (E.call (k+1) (E.run D s (k+1)).center).2 = _
    rw [ih (fun j hj => h j (Nat.le_succ_of_le hj)), h _ le_rfl, Nat.succ_mul (k+1)]

end Engine

/-- The capped absolute-accuracy acceleration used on the two envelopes and
on the two final response problems. -/
def absolute (γ μ ξ : ℝ) (call : M → Paid M) : Engine T :=
  let c := factor γ μ ξ
  ⟨fun _ => ξ*c/(1+ξ*c), fun _ _ => riemaconSCMirror (condition γ μ ξ) c, fun _ => call⟩

def accelerate [HasExpMap M T] (D ξ γ μ ε : ℝ) (call : M → Paid M) (s : M) : Paid M :=
  let r := (absolute γ μ ξ call).run D s (rounds γ μ ξ D ε)
  (r.answer,r.cost)

/-- A uniform proximal specification need only hold within `2D`. The outer
algorithm calls the subroutine once more than its number of mirror steps. -/
theorem accelerate_spec [HasExpMap M T] (A : Domain M D ξ) {γ μ ε : ℝ}
    (hγ : 0 < γ) (hμ : 0 < μ) (hε : 0 < ε)
    {f : M → ℝ} (hf : StronglyGeodesicallyConvexOn A.X f μ) {s : M} (hs : s ∈ A.X)
    {call : M → Paid M} {C : ℕ} (hc : ∀ c, A.Near c → (call c).2 = C ∧
      ∃ q, IsAbsoluteProx A.X f γ (tolerance γ μ ξ ε) c q (call c).1) : (
    let r := accelerate D ξ γ μ ε call s
    r.1 ∈ A.X ∧ (∀ p ∈ A.X, f r.1 - f p ≤ ε) ∧ r.2 = (rounds γ μ ξ D ε + 1)*C) := by
  let E : Engine T := absolute γ μ ξ call
  let v := E.run D s
  let n := rounds γ μ ξ D ε
  have hξ := A.one
  have hb : ∀ k, E.coeff k ∈ Set.Icc (0:ℝ) 1 := by
    have hξ₀ := zero_lt_one.trans_le hξ
    have hm := (riemaconSCCondition_cap hγ hξ hμ).1
    have hf' : 0 < factor γ μ ξ := by unfold factor condition riemaconSCGrowth riemaconSCCondition; positivity
    intro k
    change ξ*factor γ μ ξ/(1+ξ*factor γ μ ξ) ∈ Set.Icc (0:ℝ) 1
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  have hnear := E.centers A s hs hb (fun _ c h => (hc c h).2.choose_spec.2.1)
  have hsub (k : ℕ) := hc _ (hnear k)
  let q (k : ℕ) := (hsub k).2.choose
  have hprox (k : ℕ) : IsAbsoluteProx A.X f γ (tolerance γ μ ξ ε) (v k).center (q k) (v k).answer := by
    rw [show (v k).answer = (call (v k).center).1 from E.answer s D k]
    exact (hsub k).2.choose_spec
  have hfr : IsRiemaconSCFrame A.X γ (riemaconSCModulus γ ξ μ) D ξ n
      (fun k => (v k).center) (fun k => (v k).answer) (fun k => (v k).dual) :=
    ⟨hs,rfl,fun k _ => ⟨E.coupling s D k,rfl⟩⟩
  have hrun := hfr.toRun (fun k _ => hprox k)
  refine ⟨(hprox n).2.1,fun p hp => ?_,E.cost s (fun k _ => (hsub k).1)⟩
  exact riemaconSC_accuracy_capped_aux A.geom.1 A.geom.2.1 A.geom.2.2 le_rfl hγ hμ A.nonneg
    A.penalty hε A.cvx A.diam hf hp hrun (rounds_spec hγ hμ hξ hε dist_nonneg (A.diam _ hs _ hp) le_rfl)

end Acceleration
end Lemmata.RiemannianMinMax.Ramma

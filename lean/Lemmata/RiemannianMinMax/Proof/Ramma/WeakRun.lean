module

public import Lemmata.RiemannianMinMax.Proof.Ramma.Nested
public import Lemmata.RiemannianMinMax.Proof.WeakStationarity

@[expose] public section

namespace Lemmata.RiemannianMinMax.Ramma

open Lemmata.Riemannian Lemmata.RiemannianAcceleration
open scoped RealInnerProductSpace

noncomputable section Weak

variable {M N : Type*} [MetricSpace M] [MetricSpace N]
  {T : M → Type*} [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)]
  [GeodesicSpace M T] {S : N → Type*} [∀ y, NormedAddCommGroup (S y)]
  [∀ y, InnerProductSpace ℝ (S y)] [GeodesicSpace N S] {D ξ : ℝ}
  {A : Domain M D ξ} {B : Domain N D ξ} {F : Game T S}

/-- A computable-from-bounds substitute for the unknown initial objective gap.
No minimizing point of the upper envelope is needed. -/
theorem initial_gap {A : Domain M D ξ} {B : Domain N D ξ} {F : Game T S}
    (h : Regular A B F) {ρ : ℝ} (hρ : 0 ≤ ρ) (ha : F.a.μ = -ρ)
    {s : M} (hs : s ∈ A.X) (hy : B.X.Nonempty) (x : M) (hx : x ∈ A.X) :
    upperValue B.X F.f s - upperValue B.X F.f x ≤ F.a.G*D + ρ/2*D^2 := by
  obtain ⟨y,hb⟩ := h.maxResp hs hy
  rw [hb.upperValue_eq]
  have hg := (h.x _ hb.1).strong s hs x hx
  rw [ha] at hg
  have hd := A.diam _ hs _ hx
  have hi := real_inner_le_norm (-(F.gx s y)) (logMap s x)
  rw [inner_neg_left,norm_neg,norm_logMap] at hi
  have h1 := mul_le_mul ((h.x _ hb.1).bound s hs) hd dist_nonneg F.a.bound.le
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hd 2) hρ
  linarith only [hg,hi,h1,h2,le_upperValue (h.upper _ hx) hb.1]

/-- A concrete decoupling with `γ⁻¹=3 max(Lx,Lxy)`. The unmodified second
shift of the paper does not always ensure decoupling. -/
theorem weak_shift {L Lxy ρ μ ξ : ℝ} (hL : 0 < L) (hx : 0 ≤ Lxy) (hρ : ρ ≤ L)
    (hμ : 0 < μ) (hξ : 1 ≤ ξ) : (
    let σ := 3 * max L Lxy
    let τ := 9 * ξ * μ + max (2*Lxy) μ
    0 < σ ∧ 0 < τ ∧ 0 < σ - ρ ∧ 4*Lxy^2 ≤ (-ρ+σ)*(μ+τ)) := by
  intro σ τ
  have h₁ : 2*max L Lxy ≤ -ρ+σ := by unfold σ; linarith only [hρ, le_max_left L Lxy]
  have h₂ : 2*Lxy ≤ μ+τ := by
    have := zero_lt_one.trans_le hξ
    unfold τ; linarith only [mul_pos this hμ, hμ, le_max_left (2*Lxy) μ]
  have hp := hL.trans_le (le_max_left L Lxy)
  have ht := zero_lt_one.trans_le hξ
  refine ⟨by unfold σ; positivity, by unfold τ; positivity, by linarith only [h₁,hp],?_⟩
  have h₃ : 2*Lxy ≤ -ρ+σ := (mul_le_mul_of_nonneg_left (le_max_right ..) (by norm_num : (0:ℝ) ≤ 2)).trans h₁
  exact (show 4*Lxy^2 = (2*Lxy)*(2*Lxy) by ring).le.trans
    (mul_le_mul h₃ h₂ (by positivity) ((by positivity : 0 ≤ 2*Lxy).trans h₃))

/-- At small positive `μy`, `Lx=Lxy=ρ=1` already exposes the issue in the
weak case with the printed second shift. -/
theorem weak_printed : (
    let μ : ℝ := 1/100
    let σ : ℝ := 3 * max (1:ℝ) 1
    let τ := 9 * 1 * μ + max 1 μ
    (-1+σ)*(μ+τ) < 4 * (1:ℝ)^2) := by norm_num

def weakCost (A : Domain M D ξ) (B : Domain N D ξ) (F : Game T S)
    {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η) (ρ Δ ε : ℝ) :=
  weakRounds γ Δ ε * primalCost A B F hγ hη (weakTolerance γ ρ ε)

/-- The weak variant repeats the same primal routine without the outer
acceleration or a final maximizing response. Index zero is the initial state. -/
def weakPath [HasExpMap M T] [HasExpMap N S] (A : Domain M D ξ) (B : Domain N D ξ) (F : Game T S)
    {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η) (ρ ε : ℝ) (s : M) (t : N) : ℕ → Paid M :=
  repeatCall (first (primal A B F hγ hη (weakTolerance γ ρ ε) s t)) s

/-- The charged run and the finite two-thirds stationarity guarantee. The
proximal minimizers in the conclusion are witnesses only. -/
theorem weakPath_spec [HasExpMap M T] [HasExpMap N S] {A : Domain M D ξ} {B : Domain N D ξ}
    {F : Game T S} (h : Regular A B F) {ρ : ℝ} (ha : F.a.μ = -ρ) (hb : 0 < F.b.μ)
    {γ η Δ ε : ℝ} (hγ : 0 < γ) (hη : 0 < η) (hν : 0 < γ⁻¹ - ρ)
    (hw : 4*F.cross^2 ≤ (-ρ+γ⁻¹)*(F.b.μ+η⁻¹)) (hε : 0 < ε)
    {s : M} {t : N} (hs : s ∈ A.X) (ht : t ∈ B.X)
    (hΔ : ∀ x ∈ A.X, upperValue B.X F.f s - upperValue B.X F.f x ≤ Δ) : (
    let n := weakRounds γ Δ ε
    let r := weakPath A B F hγ hη ρ ε s t
    let x := fun k => (r k).1
    0 < n ∧ (r n).2 = weakCost A B F hγ hη ρ Δ ε ∧ (∀ k ≤ n, x k ∈ A.X) ∧
      ∃ p : ℕ → M, (∀ k < n, IsProximalPoint A.X (upperValue B.X F.f) γ (x k) (p k)) ∧
        3 * ((Finset.range n).filter (fun k => ε < ‖-(γ⁻¹ • logMap (x k) (p k))‖)).card ≤ n) := by
  intro n r x
  let σ := weakTolerance γ ρ ε
  obtain ⟨hn,hσ,hN,hτ⟩ := weak_spec Δ hγ hν hε
  have hμ : 0 < F.a.μ + γ⁻¹ := by rw [ha]; linarith only [hν]
  rw [← ha] at hw
  let call := primal A B F hγ hη σ s t
  let C := primalCost A B F hγ hη σ
  have hc (c : M) (hh : c ∈ A.X) :
      (call c).2 = C ∧ ∃ q, IsAbsoluteProx A.X (upperValue B.X F.f) γ σ c q (call c).1.1 := by
    have H := primal_spec h hγ hη hμ hb hw hσ hs ht (A.near hh)
    exact ⟨H.2,h.certificate hγ hμ hb (A.near hh) H.1⟩
  have hrun (k : ℕ) : x k ∈ A.X ∧ (r k).2 = k*C :=
    repeat_spec (step := first call) (P := fun a => a ∈ A.X) hs
      (fun a h' => ⟨(hc a h').2.choose_spec.2.1,(hc a h').1⟩) k
  let q (k : ℕ) := (hc (x k) (hrun k).1).2.choose
  have htest (k : ℕ) : IsAbsoluteProx A.X (upperValue B.X F.f) γ σ (x k) (q k) (x (k+1)) :=
    (hc (x k) (hrun k).1).2.choose_spec
  have hsc := Proof.upper_value_strongly_convex A.X B.X F.f F.a.μ ⟨_,ht⟩ h.upper
    (fun _ hv => (h.x _ hv).strong.stronglyGeodesicallyConvexOn A.cvx)
  rw [ha] at hsc
  refine ⟨hn,(hrun n).2,fun k _ => (hrun k).1,q,fun k _ => (htest k).1,?_⟩
  rw [weak_prox_count_log_norm hγ]
  apply weak_prox_stationarity_budget A.geom.2.1 le_rfl A.cvx hγ hν hε hsc
    (lower := upperValue B.X F.f s - Δ) _ (hrun 0).1 (fun k _ => htest k) _ hτ.le
  · intro a hh; linarith only [hΔ a hh]
  · change 24*(upperValue B.X F.f s - (upperValue B.X F.f s - Δ)) ≤ _
    rw [sub_sub_cancel]; exact hN

end Weak
end Lemmata.RiemannianMinMax.Ramma

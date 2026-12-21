module

public import Lemmata.RiemannianMinMax.Proof.Ramma.Leaf

@[expose] public section

namespace Lemmata.RiemannianMinMax.Ramma

open Lemmata.Riemannian Lemmata.RiemannianAcceleration

noncomputable section Restart

/-- Length of one restart block, with proximal parameter `1/L`. -/
def blockSize (ξ : ℝ) (b : Scale) := ⌈Real.sqrt (8320 * ξ^2 / (b.L⁻¹*b.μ))⌉₊

theorem blockSize_spec {ξ : ℝ} (hξ : 1 ≤ ξ) {b : Scale} (hμ : 0 < b.μ) : (
    let m := blockSize ξ b
    0 < m ∧ 8320*ξ^2 ≤ b.L⁻¹*b.μ*(m:ℝ)^2) := by
  intro m
  have hL := b.smooth
  have hξ₀ := zero_lt_one.trans_le hξ
  have hr : 0 < 8320*ξ^2/(b.L⁻¹*b.μ) := by positivity
  have hm : Real.sqrt (8320*ξ^2/(b.L⁻¹*b.μ)) ≤ (m : ℝ) := Nat.le_ceil _
  refine ⟨Nat.cast_pos.mp ((Real.sqrt_pos.mpr hr).trans_le hm),?_⟩
  rw [mul_comm (b.L⁻¹*b.μ),← div_le_iff₀ (by positivity)]
  exact (Real.sqrt_le_iff.mp hm).2

variable {M : Type*} [MetricSpace M] {T : M → Type*} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {D ξ : ℝ}

/-- A relative Riemacon block. Only rounds `k ≤ m` are evaluated. Defining the
later calls with the smaller tolerance `Δₖ` gives an infinite mathematical run. -/
def relative [HasExpMap M T] (A : Domain M D ξ) (b : Scale) (g : ∀ x, T x) (m : ℕ) : Engine T :=
  let γ := b.L⁻¹
  let a := fun k => riemaconWeight γ ξ (k+1)
  ⟨fun k => a k / (riemaconMass γ ξ k + a k),
    fun k _ v Y => v - (a k / ξ) • (-(γ⁻¹ • Y)), relativeCall A b g m⟩

def blockCost (A : Domain M D ξ) (b : Scale) (m : ℕ) :=
  (m+1)*(1 + (plan A b).relSteps m * 2)

def block [HasExpMap M T] (A : Domain M D ξ) (b : Scale) (g : ∀ x, T x) (m : ℕ) (u : M) : Paid M :=
  let r := (relative A b g m).run D u m
  (r.answer,r.cost)

variable {A : Domain M D ξ} {b : Scale} {f : M → ℝ} {g : ∀ x, T x}

theorem block_spec [HasExpMap M T] (h : Slice A b f g) (hμ : 0 < b.μ) {u : M} (hu : u ∈ A.X) (m : ℕ) : (
    let v := (relative A b g m).run D u
    let r := block A b g m u
    r.1 ∈ A.X ∧ r.2 = blockCost A b m ∧ ∃ q, IsRiemaconRun A.X f b.L⁻¹ D ξ
      (fun k => (v k).center) q (fun k => (v k).answer) (fun k => (v k).dual)) := by
  let E := relative A b g m
  let v := E.run D u
  have hb (k : ℕ) : E.coeff k ∈ Set.Icc (0:ℝ) 1 := by
    have hγ := inv_pos.mpr b.smooth
    have hξ := zero_lt_one.trans_le A.one
    have h₁ := riemaconMass_pos hγ hξ k
    have h₂ := riemaconWeight_pos hγ hξ (k+1)
    exact ⟨div_nonneg h₂.le (add_pos h₁ h₂).le,
      (div_le_one (add_pos h₁ h₂)).mpr (le_add_of_nonneg_left h₁.le)⟩
  have hnear := E.centers A u hu hb (fun k _ hc => (h.relative hμ hc m k).2.choose_spec.2.1)
  have hsub (k : ℕ) := h.relative hμ (hnear k) m k
  let q (k : ℕ) := (hsub k).2.choose
  have hprox (k : ℕ) : IsRiemaconProx A.X f b.L⁻¹ (riemaconDelta k) (v k).center (q k) (v k).answer := by
    rw [show (v k).answer = (E.call k (v k).center).1 from E.answer u D k]
    exact (hsub k).2.choose_spec
  refine ⟨(hprox m).2.1, E.cost u ?_,q,hu,hprox 0,rfl,fun k => ⟨E.coupling u D k,hprox (k+1),rfl⟩⟩
  intro j hj
  exact (hsub j).1.trans (by rw [max_eq_left hj])

/-- The alternating solver performs four fresh blocks from the successive outputs. -/
def four [HasExpMap M T] (A : Domain M D ξ) (b : Scale) (g : ∀ x, T x) (u : M) : Paid M :=
  repeatCall (block A b g (blockSize ξ b)) u 4

def fourCost (A : Domain M D ξ) (b : Scale) := 4 * blockCost A b (blockSize ξ b)

/-- After the initial block, each further block quarters the gap bound.
The charge includes a fresh projected start for each inner solve. -/
theorem restart_spec [HasExpMap M T] {A : Domain M D ξ} {b : Scale} {f : M → ℝ} {g : ∀ x, T x}
    (h : Slice A b f g) (hμ : 0 < b.μ) {u p : M} (hu : u ∈ A.X) (hp : p ∈ A.X)
    (hmin : ∀ a ∈ A.X, f p ≤ f a) (j : ℕ) : (
    let m := blockSize ξ b
    let r := repeatCall (block A b g m) u (j+1)
    r.1 ∈ A.X ∧ f r.1 - f p ≤ b.μ/8 * (1/4)^j * dist u p^2 ∧ r.2 = (j+1)*blockCost A b m) := by
  let m := blockSize ξ b
  let v := repeatCall (block A b g m) u
  have hv (j : ℕ) : (v j).1 ∈ A.X ∧ (v j).2 = j*blockCost A b m :=
    repeat_spec (P := fun a => a ∈ A.X) hu (fun _ hx =>
      ⟨(block_spec h hμ hx m).1,(block_spec h hμ hx m).2.1⟩) j
  let z (j : ℕ) := (relative A b g m).run D (v j).1
  have hj (j : ℕ) := (block_spec h hμ (hv j).1 m).2.2
  choose q hq using hj
  have hr : IsRiemaconRestartRun A.X f b.L⁻¹ D ξ m (fun j k => (z j k).center) q
      (fun j k => (z j k).answer) (fun j k => (z j k).dual) := ⟨hq, fun _ => rfl⟩
  obtain ⟨hm,hbudget⟩ := blockSize_spec A.one hμ
  have hr' := riemacon_restart A.κ 0 A.geom.1 A.geom.2.1 A.geom.2.2 le_rfl A.X f b.L⁻¹ D ξ b.μ p m
    _ q _ _ A.cvx A.diam (inv_pos.mpr b.smooth) A.nonneg A.penalty hμ
    (h.strong.stronglyGeodesicallyConvexOn A.cvx) hp hmin hm hbudget hr j
  exact ⟨(hv (j+1)).1,hr'.2,(hv (j+1)).2⟩

/-- The relative target costs a number of queries independent of the distance
to the unknown best response, including when that distance is zero. -/
theorem four_spec [HasExpMap M T] {A : Domain M D ξ} {b : Scale} {f : M → ℝ} {g : ∀ x, T x}
    (h : Slice A b f g) (hμ : 0 < b.μ) {u p : M} (hu : u ∈ A.X) (hp : p ∈ A.X)
    (hmin : ∀ a ∈ A.X, f p ≤ f a) : (
    let r := four A b g u
    r.1 ∈ A.X ∧ f r.1 - f p ≤ b.μ/512*dist u p^2 ∧ r.2 = fourCost A b) := by
  obtain ⟨hx,hgap,hcost⟩ := restart_spec h hμ hu hp hmin 3
  refine ⟨hx,hgap.trans_eq ?_,hcost⟩
  ring

end Restart
end Lemmata.RiemannianMinMax.Ramma

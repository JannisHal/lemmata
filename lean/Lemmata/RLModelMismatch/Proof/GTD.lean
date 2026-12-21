module

public import Lemmata.RL.Main
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.Module

@[expose] public section

namespace Lemmata.RLModelMismatch.LinearGTD
open Lemmata.RL MeasureTheory Filter
open scoped RealInnerProductSpace Topology
noncomputable section

variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The sample consists of cost, current feature and the current feature minus the
*discounted* derivative of the target. For a nominal successor `r = φ - γ • φ'`. -/
structure Observation (H : Type*) where
  cost : ℝ
  φ : H
  r : H

namespace Observation
variable (s : Observation H)

def td (θ : H) := s.cost - ⟪s.r,θ⟫

def fast (θ w : H) := (s.td θ - ⟪s.φ,w⟫) • s.φ

def slow (tdc : Bool) (θ w : H) := ⟪s.φ,w⟫ • s.r + if tdc then s.fast θ w else 0

/-- TDC adds exactly the fast sample to GTD2, not just at a fitted weight. -/
theorem tdc_step (θ w : H) : s.slow true θ w = s.td θ • s.φ - ⟪s.φ,w⟫ • (s.φ - s.r) := by
  simp only [slow,ite_true,fast]; module

end Observation

variable [Fintype J] (p : J → ℝ) (s : J → Observation H)

def rhs : H := ∑ j, p j • (s j).cost • (s j).φ

def moment (θ : H) : H := ∑ j, p j • (s j).td θ • (s j).φ

/-- The actual two recursions, with both increments computed before either update. -/
def run {Ω : Type*} (tdc : Bool) (a b : ℕ → ℝ) (θ₀ w₀ : H) (X : ℕ → Ω → J) : ℕ → Ω → H × H
  | 0, _ => (θ₀,w₀)
  | n+1, ω =>
    let (θ,w) := run tdc a b θ₀ w₀ X n ω
    (θ + a n • (s (X n ω)).slow tdc θ w, w + b n • (s (X n ω)).fast θ w)

/-- Coordinates are θ−θ* and w−w*(θ). -/
def unpack (v : H) (L : H ≃L[ℝ] H) (x : H × H) : H × H := (v + x.1,x.2 - L x.1)

def Y (v : H) (L : H ≃L[ℝ] H) (x : H × H) (j : J) :=
  (s j).fast (unpack v L x).1 (unpack v L x).2

def G (tdc : Bool) (v : H) (L : H ≃L[ℝ] H) (x : H × H) (j : J) :=
  (s j).slow tdc (unpack v L x).1 (unpack v L x).2

variable (A W : H ≃L[ℝ] H)

def system (A : H ≃L[ℝ] H) : Prop := ∀ u, A u = ∑ j, p j • ⟪(s j).r,u⟫ • (s j).φ

def gram (W : H ≃L[ℝ] H) : Prop := ∀ u, W u = ∑ j, p j • ⟪(s j).φ,u⟫ • (s j).φ

theorem moment_eq (hA : system p s A) (θ : H) : moment p s θ = rhs p s - A θ := by
  simp only [moment,rhs,Observation.td,sub_smul,smul_sub,Finset.sum_sub_distrib,hA θ]

/-- The moment loss has one zero, and this zero is its unique global minimizer. -/
theorem unique_zero (hA : system p s A) {μ : ℝ} (hμ : 0 < μ)
    (hw : ∀ u, μ * ‖u‖^2 ≤ ⟪u,W u⟫) (θ : H) : (
    let Jθ := ⟪moment p s θ,W.symm (moment p s θ)⟫
    0 ≤ Jθ ∧ (Jθ = 0 ↔ θ = A.symm (rhs p s))) := by
  intro Jθ
  have h := hw (W.symm (moment p s θ))
  rw [W.apply_symm_apply,real_inner_comm] at h
  have hn := mul_nonneg hμ.le (sq_nonneg ‖W.symm (moment p s θ)‖)
  refine ⟨hn.trans h,fun he => ?_,fun he => ?_⟩
  · have hh : W.symm (moment p s θ) = 0 := by
      by_contra ht
      exact (mul_pos hμ (sq_pos_of_pos (norm_pos_iff.mpr ht))).not_ge (h.trans he.le)
    have ht := W.symm.injective (hh.trans (map_zero W.symm).symm)
    rw [moment_eq p s A hA] at ht
    rw [sub_eq_zero.mp ht, A.symm_apply_apply]
  · unfold Jθ; rw [moment_eq p s A hA, he, A.apply_symm_apply,sub_self,inner_zero_left]

lemma fast_mean (hA : system p s A) (hW : gram p s W) (x : H × H) :
    ∑ j, p j • Y s (A.symm (rhs p s)) (A.trans W.symm) x j = -W x.2 := by
  have hf (θ w : H) : ∑ j, p j • (s j).fast θ w = moment p s θ - W w := by
    simp only [Observation.fast,sub_smul,smul_sub,Finset.sum_sub_distrib,moment,hW w]
  unfold Y; rw [hf,moment_eq p s A hA]
  simp only [unpack, map_add,A.apply_symm_apply,ContinuousLinearEquiv.trans_apply,map_sub,W.apply_symm_apply]
  abel

variable [FiniteDimensional ℝ H]

/-- GTD2 has drift Aᵀw; TDC adds precisely the mean tracking error times −W. -/
theorem slow_mean (hA : system p s A) (hW : gram p s W) (tdc : Bool) (x : H × H) :
    ∑ j, p j • G s tdc (A.symm (rhs p s)) (A.trans W.symm) x j =
      A.toContinuousLinearMap.adjoint (x.2 - (A.trans W.symm) x.1) + if tdc then -W x.2 else 0 := by
  have ht (w : H) : ∑ j, p j • ⟪(s j).φ,w⟫ • (s j).r = A.toContinuousLinearMap.adjoint w := by
    apply ext_inner_left ℝ
    intro u
    rw [ContinuousLinearMap.adjoint_inner_right]
    change _ = ⟪A u,w⟫
    rw [hA u,inner_sum,sum_inner]
    apply Finset.sum_congr rfl
    intro j _
    rw [real_inner_smul_right,real_inner_smul_right,real_inner_smul_left,real_inner_smul_left,real_inner_comm u]
    ring
  cases tdc
  · simp only [G,Observation.slow,Bool.false_eq_true,ite_false,add_zero,ht,unpack]
  · simp only [G,Observation.slow,ite_true,smul_add,Finset.sum_add_distrib,ht]
    rw [← fast_mean p s A W hA hW x]; rfl

end
end Lemmata.RLModelMismatch.LinearGTD

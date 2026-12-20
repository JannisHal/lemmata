module

public import Lemmata.RLModelMismatch.Proof.GeometricEpisode
public import Lemmata.RLModelMismatch.Proof.Example
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace Lemmata.RLModelMismatch.StoppedExample
open Lemmata.RL Filter MeasureTheory Function
open SignedExample (two)
open scoped Topology
noncomputable section

def model : Simulator (Fin 2) Unit where
  discount := 9/10
  discount_nonneg := by norm_num
  discount_lt_one := by norm_num
  cost := fun i => two 1 0 i.1
  nominal := fun _ _ => 1/2
  nominal_prob := fun _ => ⟨fun _ => by norm_num,by norm_num [Fin.sum_univ_two]⟩

def π : Fin 2 → Unit := fun _ => ()
def U : RowSet (Fin 2) := ⟨{0,two (1/8) (-1/8)},⟨0,by simp⟩,isCompact_singleton.insert _⟩

def exactModel : Uncertainty model where
  trueOffsets := fun _ => U
  proxyOffsets := fun _ => U
  true_subset_proxy := fun _ => Set.Subset.rfl
  true_prob := by
    intro i u hu
    rcases (show u = 0 ∨ u = two (1/8) (-1/8) by simpa [U] using hu) with rfl|rfl <;> constructor
    all_goals first | intro j; fin_cases j <;> norm_num [model,two] | norm_num [model,two,Fin.sum_univ_two]

lemma exact : exactModel.MismatchBound 0 := by
  intro i u hu; exact ⟨u,hu,by simp [rowL1]⟩

lemma overlap : exactModel.Overlap π (3/4) (1/4) := by
  have hd : ∀ s, ∀ u ∈ (exactModel.trueOffsets (s,π s)).carrier, ∀ j,
      (3/4:ℝ) * model.nominal (s,π s) j ≤ (model.nominal (s,π s)+u) j := by
    intro s u hu j
    rcases (show u = 0 ∨ u = two (1/8) (-1/8) by simpa [exactModel,U] using hu) with rfl|rfl <;>
      fin_cases j <;> norm_num [model,two]
  convert exactModel.overlap_of_domination π exact hd using 1
  norm_num

lemma value : exactModel.policyValue π = two (53/8) (45/8) := by
  let v := two (53/8) (45/8)
  have he : U.support v = 1/8 := by
    apply le_antisymm
    · apply U.support_le; intro u hu
      rcases (show u = 0 ∨ u = two (1/8) (-1/8) by simpa [U] using hu) with rfl|rfl <;>
        norm_num [rowDot,v,two,Fin.sum_univ_two]
    · have h := U.dot_le_support v (p := two (1/8) (-1/8)) (by simp [U])
      norm_num [rowDot,Fin.sum_univ_two,two,v] at h; exact h
  have hv : IsFixedPt (model.bellmanPolicy exactModel.trueOffsets π) v := by
    funext i; rw [Simulator.bellmanPolicy,Simulator.bellmanRows_apply,show exactModel.trueOffsets (i,π i) = U by rfl,he]
    fin_cases i <;> norm_num [model,v,two,rowDot,Fin.sum_univ_two]
  exact (exactModel.true_policy_contracting π).fixedPoint_unique hv |>.symm

abbrev Seed := Fin 2 × Fin 2 × Fin 2

def path : ℕ → Seed → Fin 2
  | 0, j => j.1
  | 1, j => j.2.1
  | _+2, j => j.2.2

def stop (j : Seed) : ℕ := if j.2.1 = 0 then 1 else 2

/-- Three independent fair bits. Only use the second transition if the first lands at one. -/
def R : Rollout model π Seed where
  p := fun _ => 1/8
  prob := ⟨fun _ => by norm_num,by norm_num [Seed]⟩
  cap := 2
  state := path
  stop := stop
  bounded := fun _ => by unfold stop; split <;> decide
  stopping := by
    intro t j k hh
    by_cases h : 1 ≤ t
    · have he : j.2.1 = k.2.1 := hh 1 h
      rw [stop,stop,he]
    · have : t = 0 := by omega
      subst t; unfold stop; split <;> split <;> decide
  transition := by
    intro t ht w hw f
    have he : t = 0 ∨ t = 1 := by omega
    rcases he with rfl|rfl
    · have hh (j : Seed) : w j = w (j.1,0,0) := hw _ _ (by
        intro l hl
        have : l = 0 := by omega
        subst l; rfl)
      simp only [Fintype.sum_prod_type,Fin.sum_univ_two,rowDot,model,path,hh]
      ring
    · have hh (j : Seed) : w j = w (j.1,j.2.1,0) := hw _ _ (by
        intro l hl
        have : l = 0 ∨ l = 1 := by omega
        rcases this with rfl|rfl <;> rfl)
      simp only [Fintype.sum_prod_type,Fin.sum_univ_two,rowDot,model,path,hh]
      ring

lemma covers : R.covers := by
  intro i; exact ⟨(i,0,0),by norm_num [R],0,by decide +revert,rfl⟩

def trace (restart : Bool) := R.geometric restart (by norm_num : (0:ℝ) ≤ 3/4)

theorem weights : (∀ restart, (trace restart).z 1 0 (0,0,1) = 0) ∧
    (trace false).z 1 1 (1,1,0) = 67/40 ∧ (trace true).z 1 1 (1,1,0) = 1 ∧
    (trace true).z 1 0 (0,1,0) = 27/40 := by
  norm_num [trace,Rollout.geometric,Episode.z,Rollout.historyWeight,Rollout.addVisit,R,path,stop,model]

/-- At discount 9/10, exact non-singleton row uncertainty, and trace parameter
3/4, both rules converge with genuine successor-dependent stopping. -/
theorem independent_limit (restart : Bool) (x₀ : StateValues (Fin 2)) :
    ∀ᵐ ω ∂productLaw (fun _ : Unit => R.p) (fun _ => R.prob),
      Tendsto (fun n => (trace restart).run exactModel (fun t => 1/(t+1:ℝ)) x₀
        (fun k ω => ω (k,())) n ω) atTop (𝓝 (two (53/8) (45/8))) := by
  have hs := (product_sampling (fun _ : Unit => R.p) (fun _ => R.prob)).2
  obtain ⟨v,_,he,ht⟩ := R.geometric_limit exactModel (X := fun k (ω : ℕ × Unit → Seed) => ω (k,())) hs RobbinsMonro.harmonic
    x₀ covers restart overlap (by norm_num) (by norm_num) (by norm_num [model]) le_rfl exact
  have hv : v = exactModel.policyValue π := sub_eq_zero.mp
    (norm_eq_zero.mp (le_antisymm (by simpa using he) (norm_nonneg _)))
  rwa [hv,value] at ht

end
end Lemmata.RLModelMismatch.StoppedExample

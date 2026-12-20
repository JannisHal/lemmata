module

public import Lemmata.RLModelMismatch.Proof.TraceInstability
public import Lemmata.RLModelMismatch.Proof.EpisodeBatch

@[expose] public section

namespace Lemmata.RLModelMismatch.ExactTrace
open Lemmata.RL Filter MeasureTheory
open scoped Topology
noncomputable section

/-- The worst-case overlap estimate repairs both actual algorithms on the same
model, with no change in sampling, initialization or the base clock. -/
theorem recovery (l : ℝ) (hl : 0 ≤ l) (hsmall : l < 1/180) (restart : Bool) :
    Tendsto (trajectory l hl restart) atTop (𝓝 v) := by
  let μ : Measure Unit := Measure.dirac ()
  have hp : IsProbabilityMeasure μ := by unfold μ; infer_instance
  have hs : RowSampling μ ⊥ (fun _ : Unit => R.p) (fun _ _ _ => ()) := by
    refine ⟨fun _ _ => measurable_const,?_⟩
    intro n i j; simp [R,condExp_const (Filtration.le (⊥ : Filtration ℕ (inferInstance : MeasurableSpace Unit)) n)]
  have he : C.MismatchBound 0 := by intro i u hu; exact ⟨u,hu,by simp [rowL1]⟩
  obtain ⟨w,_,hb,ht⟩ := R.geometric_limit C (X := fun _ (_ : Unit) => ()) hs steps.1 0 data.2.2.1
    restart (C.overlap_of_mismatch π hl he) hl (by positivity) (by norm_num [model]; linarith) le_rfl he
  have hw : w = C.policyValue π := sub_eq_zero.mp
    (norm_eq_zero.mp (le_antisymm (by simpa using hb) (norm_nonneg _)))
  rw [hw,data.2.1] at ht
  obtain ⟨⟨⟩,ht⟩ := ht.exists
  exact ht

/-- The suffix beginning at `i`, ending at the next arrival at zero. -/
def suffix (i : Fin 3) : Rollout model π Unit where
  p := fun _ => 1
  prob := ⟨fun _ => zero_le_one,by simp⟩
  state := fun t _ => path (i.val+t)
  cap := 3-i.val
  stop := fun _ => 3-i.val
  bounded := fun _ => le_rfl
  stopping := fun _ _ _ _ => Iff.rfl
  transition := by
    intro t _ w _ f
    simp only [path,model,Simulator.nominal,dot]; rfl

/-- The same recursion results if coordinate `i` uses its own rollout starting at
`i`, instead of sharing the full rollout from zero. This also holds for short traces. -/
theorem suffix_eq (i : Fin 3) (restart : Bool) {l : ℝ} (hl : 0 ≤ l) (x : Table) :
    (suffix i).state 0 () = i ∧ (suffix i).stop () = 3-i.val ∧
    ((suffix i).geometric restart hl).increment C x i () = (R.geometric restart hl).increment C x i () := by
  refine ⟨by fin_cases i <;> rfl,rfl,?_⟩
  cases restart <;> fin_cases i <;>
    norm_num [Episode.increment,Episode.error,Episode.z,Rollout.geometric,Rollout.historyWeight,
      Rollout.addVisit,suffix,R,path,Finset.sum_range_succ]

/-- The equivalence is pathwise for all nonnegative trace parameters, covering
both the failing and the recovered iterations. -/
theorem same_run (restart : Bool) {l : ℝ} (hl : 0 ≤ l) :
    (∀ i, (suffix i).state 0 () = i ∧ (suffix i).stop () = 3-i.val) ∧
    (fun n => Rollout.batch suffix C restart hl a 0 (fun _ _ => ()) n ()) = trajectory l hl restart := by
  refine ⟨fun i => ⟨(suffix_eq i restart hl 0).1,(suffix_eq i restart hl 0).2.1⟩,?_⟩
  unfold trajectory
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i
    simp only [Rollout.batch,Episode.run,ih,(suffix_eq i restart hl _).2.2]

end
end Lemmata.RLModelMismatch.ExactTrace

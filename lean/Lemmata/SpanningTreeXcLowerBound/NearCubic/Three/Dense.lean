module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Walk

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Prune high out-degree vertices in the directed graph of
exceptions for a single owner. -/
namespace ThreeLog
open Finset Real BranchingDraw BranchingLayer LinearLayer FiveLog
open BranchingSpread hiding trial
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

variable {A : V → V → Prop} {k t : ℕ}

def outMass (F : Finset V) (A : V → V → Prop) (x : V) :=
  avg (fun y : ↥F => test (A x y.val))
def mass2 (F : Finset V) (A : V → V → Prop) :=
  avg (fun x : ↥F => outMass F A x.val)
def eligible (F R : Finset V) (A : V → V → Prop) (v : V) :=
  v ∉ R ∧ outMass F A v ≤ 1/500
def fresh (F R : Finset V) := avg (fun x : ↥F => test (x.val ∉ R))

omit [DecidableEq V] in
lemma mass2_nn (F : Finset V) (A : V → V → Prop) : 0 ≤ mass2 F A :=
  avg_nn fun _ => avg_nn fun _ => test_nn _

lemma many_eligible (R : Finset V) (hl : 1/128 ≤ fresh F R)
    (ha : mass2 F A ≤ 1/1000000) : Dense F (eligible F R A) A := by
  let P := eligible F R A
  have hn x : 0 ≤ outMass F A x := avg_nn fun _ => test_nn _
  have h (x : ↥F) : test (x.val ∉ R) ≤ test (P x.val) + 500*outMass F A x.val := by
    by_cases hx : x.val ∉ R
    · by_cases ho : outMass F A x.val ≤ 1/500
      · rw [yes hx,yes (show P x.val from ⟨hx,ho⟩)]
        linarith [hn x.val]
      linarith [test_le (x.val ∉ R),test_nn (P x.val)]
    rw [no hx]
    linarith [test_nn (P x.val),hn x.val]
  have hh := avg_mono h
  rw [avg_add,avg_scale] at hh
  have hs : 1/200 ≤ avg (fun v : ↥F => test (P v.val)) := by
    unfold mass2 at ha
    unfold fresh at hl
    linarith
  refine ⟨le_trans (by norm_num) hs,fun v hv => ?_⟩
  have he (y : ↥F) : test (P y.val) ≤ test (P y.val ∧ ¬ A v y.val) + test (A v y.val) := by
    by_cases hm : A v y.val
    · rw [yes hm]
      exact (test_le _).trans (le_add_of_nonneg_left (test_nn _))
    · simp [test,hm]
  have hh' := avg_mono he
  rw [avg_add] at hh'
  have hv' := hv.2
  unfold outMass at hv'
  change 1/1000 ≤ avg (fun y : ↥F => test (P y.val ∧ ¬ A v y.val))
  linarith

def Allowed (A : V → V → Prop) (w : Draw (Role k t) F) (i : Fin k) :=
  ∀ j : Fin t, ¬A (label w (x i j.castSucc)) (label w (x i j.succ))

lemma walk_in (R : Finset V) (w : Draw (Role k t) F) (i : Fin k)
    (h : visit (eligible F R A) A w i (Fin.last t) ∧ eligible F R A (endpoint w i)) :
    Disjoint R (block (arm t i) w) ∧ Allowed A w i := by
  refine ⟨disjoint_right.mpr ?_,fun j => h.1.2 j (Fin.le_last _)⟩
  intro x hx
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  rcases mem_insert.mp hp with rfl | hp
  · exact h.2.1
  obtain ⟨j,_,rfl⟩ := mem_image.mp hp
  exact (h.1.1 j (Fin.le_last _)).1

lemma walk_count [Nonempty ↥F] (R : Finset V) (hl : 1/128 ≤ fresh F R)
    (ha : mass2 F A ≤ 1/1000000) (i : Fin k) (t : ℕ) :
    (1/1000:ℝ)^(t+2) ≤ avg (fun w : Draw (Role k t) F =>
      test (Disjoint R (block (arm t i) w) ∧ Allowed A w i)) :=
  ((many_eligible R hl ha).path i t).trans (avg_mono fun w => test_mono (walk_in _ w i))

end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound

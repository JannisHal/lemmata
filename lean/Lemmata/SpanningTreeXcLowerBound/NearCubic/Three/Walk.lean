module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Coordinates

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! A lower bound for paths under independent label draws. Repetitions
are allowed here. All collisions will be billed separately. -/
namespace ThreeLog
open Finset Real BranchingDraw BranchingLayer LinearLayer FiveLog
open BranchingSpread hiding trial
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

variable {k t : ℕ} {P : V → Prop} {A : V → V → Prop}
    {w : Draw (Role k t) F} {i : Fin k}

def visit (P : V → Prop) (A : V → V → Prop) (w : Draw (Role k t) F)
    (i : Fin k) (l : Fin (t+1)) :=
  (∀ j ≤ l, P (label w (x i j))) ∧
  (∀ j : Fin t, j.succ ≤ l → ¬ A (label w (x i j.castSucc)) (label w (x i j.succ)))

omit [DecidableEq V] in
lemma visit_keep (h : Fin t) (v : Draw (Role k t) F)
    (hp : visit P A w i h.castSucc) :
    visit P A (splice {mid (x i h.succ)} w v) i h.castSucc := by
  have he (j) (hj : j ≤ h.castSucc) :
      label (splice {mid (x i h.succ)} w v) (x i j) = label w (x i j) := by
    have hn : j ≠ h.succ := by simp [Fin.le_def] at hj; exact fun h' => by simp [h'] at hj
    simp [label,value,splice,mid,x,hn]
  refine ⟨fun j hj => by rw [he j hj]; exact hp.1 j hj,fun j hj => ?_⟩
  rw [he _ hj,he _ (le_trans Fin.castSucc_lt_succ.le hj)]
  exact hp.2 j hj

omit [DecidableEq V] in
lemma visit_add (h : Fin t) (hp : visit P A w i h.castSucc)
    (he : P (label w (x i h.succ)) ∧
      ¬ A (label w (x i h.castSucc)) (label w (x i h.succ))) :
    visit P A w i h.succ := by
  constructor
  · intro j hj
    rcases hj.eq_or_lt with rfl|hj
    · exact he.1
    · exact hp.1 j (by simp [Fin.lt_def] at hj; simpa [Fin.le_def] using hj)
  · intro j hj
    rcases hj.eq_or_lt with hh|hj
    · obtain rfl := Fin.succ_injective _ hh
      exact he.2
    · exact hp.2 j (by rw [Fin.lt_def,Fin.val_succ,Fin.val_succ] at hj
                       rw [Fin.le_def,Fin.val_castSucc,Fin.val_succ]
                       omega)

structure Dense (F : Finset V) (P : V → Prop) (A : V → V → Prop) : Prop where
  start : 1/1000 ≤ avg (fun v : ↥F => test (P v.val))
  step : ∀ v, P v → 1/1000 ≤ avg (fun y : ↥F => test (P y.val ∧ ¬A v y.val))

variable [Nonempty ↥F]

omit [DecidableEq V] in
lemma Dense.prefix (h : Dense F P A) (i : Fin k) (l : Fin (t+1)) :
    (1/1000:ℝ)^(l.val+1) ≤
      avg (fun w : Draw (Role k t) F => test (visit P A w i l)) := by
  induction l using Fin.induction with
  | zero =>
    have he (w : Draw (Role k t) F) : visit P A w i 0 ↔ P (label w (x i 0)) := by
      simp [visit]
    simp only [he,Fin.val_zero,zero_add,pow_one]
    exact h.start.trans (coordinate (mid (tip t i)) (fun v : ↥F => test (P v.val))).ge
  | succ j ih =>
    rw [Fin.val_succ,pow_succ]
    refine (mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℝ) ≤ 1/1000)).trans ?_
    refine (grow (mid (x i j.succ)) (fun w : Draw (Role k t) F => visit P A w i j.castSucc)
      (fun w => visit P A w i j.succ) _ (fun _ v hp => visit_keep j v hp) ?_).trans ?_
    · intro w hp
      let a := label w (x i j.castSucc)
      have hs := h.step a (hp.1 _ le_rfl)
      refine hs.trans ((coordinate (mid (x i j.succ))
        (fun y : ↥F => test (P y.val ∧ ¬A a y.val))).ge.trans (avg_mono ?_))
      intro v
      refine test_mono fun he => visit_add j (visit_keep j v hp) ?_
      simpa [label,value,splice,mid,x,js_ne,a] using he
    · exact avg_mono fun _ => test_mono And.right

omit [DecidableEq V] in
theorem Dense.path (h : Dense F P A) (i : Fin k) (t : ℕ) :
    (1/1000:ℝ)^(t+2) ≤ avg (fun w : Draw (Role k t) F =>
      test (visit P A w i (Fin.last t) ∧ P (endpoint w i))) := by
  rw [pow_succ]
  refine (mul_le_mul_of_nonneg_right (h.prefix i (Fin.last t))
    (by norm_num : (0:ℝ) ≤ 1/1000)).trans ?_
  apply grow (ep t i)
  · intro w v hp
    simpa [visit,label,value,splice,mid,ep] using hp
  · intro w _
    simp only [endpoint,value,splice,mem_singleton,ite_true]
    exact h.start.trans (coordinate (ep t i) (fun v : ↥F => test (P v.val))).ge

end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound

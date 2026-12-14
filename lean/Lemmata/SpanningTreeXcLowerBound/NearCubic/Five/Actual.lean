module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Five.Switch

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! From a core draw on the signal set to an actual layout on
the union of the signal and reserve sets. -/
namespace FiveLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

open BranchingMean (supports)
open Lemmata.SpanningTreeMinSplit (subtourSlack)
variable {n s k r q Q K : ℕ} [NeZero k] {F W H S N : Finset (Fin n)}
  {w : Draw (Role k) F} {o : Fin n → Fin k} {p : Panel F W s} {J : Finset (Pos k)}
  {f : Left n r} {v : Right n k r} {j : Fin r} {D : Fin r → Bank (Fin n)}
  {L : Family (Fin n)} {δ ρ ν τ σ u η : ℝ}

def embed (W : Finset (Fin n)) (w : Draw (Role k) F) : Draw (Role k) (F ∪ W) :=
  fun i => ⟨(w i).val,mem_union_left _ (w i).property⟩

def actual (W : Finset (Fin n)) (hw : Function.Injective (value w))
    (o : Fin n → Fin k) : Layout n k :=
  ⟨F ∪ W,embed W w,hw,o⟩

omit [NeZero k] in
lemma Panel.on_core (p : Panel F W s) {X : Finset (Fin n)} (hx : X ⊆ F)
    (w : Draw (Role k) F) :
    p.row X ∩ LinearLayer.core w = X ∩ LinearLayer.core w := by
  rw [← p.keeps hx,inter_assoc,inter_eq_right.mpr (core_sub w)]
  rw [p.keeps hx]

lemma Panel.slack_on (p : Panel F W s) (hw : Function.Injective (value w))
    (o : Fin n → Fin k) {X : Finset (Fin n)} (hx : X ⊆ F)
    (he : X ∩ core w = pattern w J) :
    subtourSlack (actual W hw o).tree (p.row X) = omitted J :=
  comparison_slack (w := embed W w) (J := J) hw o (p.sub hx) ((p.on_core hx w).trans he)

lemma ExistsRow.zero (h : ExistsRow W L w o i) (hw : Function.Injective (value w)) :
    ∃ X ∈ L, subtourSlack (actual W hw o).tree X = 0 := by
  obtain ⟨X,hx,hm,ha,hb,ho⟩ := h
  exact ⟨X,hx,sealed (w := embed W w) (i := i) (o := o) hw hm ha hb ho⟩

lemma actual_eq (z : Products H s f v) (p : Panel F W s) (hf : F ∪ W ⊆ H)
    (hw : Function.Injective (value w)) (o : Fin n → Fin k)
    {X : Finset (Fin n)} (hx : X ⊆ F) (he : X ∩ core w = pattern w J) :
    (∑ j, v j (actual W hw o) * p.lift (f j) X) = omitted J := by
  unfold Panel.lift
  rw [z.eqn _ _ ((p.sub hx).trans hf),ite_eq_left (p.size hx),p.slack_on hw o hx he]

lemma actual_control (z : Products H s f v) (p : Panel F W s) (hf : F ∪ W ⊆ H)
    (hw : Function.Injective (value w)) (o : Fin n → Fin k)
    (hb : 0 < v j (actual W hw o)) :
    Control n w (v j (actual W hw o)) (p.lift (f j)) := by
  refine ⟨fun _ => z.left _ _,fun _ => z.left_le _ _,hb.le,z.right_le _ _,?_,?_⟩
  · intro X hx he
    exact z.one _ hb ((p.sub hx).trans hf)
      (all_zero (w := embed W w) hw o (p.sub hx) ((p.on_core hx w).trans he))
  · intro a X hx he
    have hh := single_le_sum (s := univ)
      (fun i _ => mul_nonneg (z.right i (actual W hw o)) (z.left i (p.row X))) (mem_univ j)
    exact hh.trans ((actual_eq z p hf hw o hx he).le.trans ((omitted_one _).le.trans (coeff_le _)))

lemma gain_sum (z : Products H s f v) (p : Panel F W s) (hf : F ∪ W ⊆ H)
    (hw : Function.Injective (value w)) (o : Fin n → Fin k) (J : Finset (Pos k)) :
    (∑ j, v j (actual W hw o) * gain w (p.lift (f j)) J) = omitted J := by
  have hi := core_sub w
  have hj := pattern_sub w J
  simp only [gain,BranchingMean.condition hi hj,← ber_scale]
  rw [← ber_sum _ (fun j Z => v j (actual W hw o) * p.lift (f j) (pattern w J ∪ Z))]
  refine (BranchingMean.ber_congr (g := fun _ => omitted J) ?_ _).trans (ber_const _ _ _)
  intro Z hz
  exact actual_eq z p hf hw o (union_subset (hj.trans hi) (hz.trans sdiff_subset))
    (BranchingMean.union_inter hj hz)

end
end FiveLog

end Lemmata.SpanningTreeXcLowerBound

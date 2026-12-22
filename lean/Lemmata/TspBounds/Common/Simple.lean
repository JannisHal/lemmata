module

public import Lemmata.TspBounds.Common.Road
public import Mathlib.Data.Fintype.Card

@[expose] public section

namespace Lemmata.TspBounds

/-! Indexed edges model a simple graph exactly when there are no loops
or repetitions. Degree here counts distinct neighbours, also on unions. -/
noncomputable section
namespace TspCount
open Finset
variable {V E F W : Type}

open scoped Classical in
def valency [Fintype V] (G : SimpleGraph V) (x : V) :=
  (univ.filter (G.Adj x)).card

lemma valency_eq [Fintype V] (G : SimpleGraph V) (x : V) [Fintype (G.neighborSet x)] :
    valency G x = G.degree x := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  unfold valency
  congr 1
  ext
  simp

namespace Road
variable {G : Road V E} {H : Road V F}

structure Simple (G : Road V E) : Prop where
  ne : ∀ e, G.src e ≠ G.dst e
  unique : ∀ e a, G.Touches e (G.src a) (G.dst a) → e = a

lemma Simple.eq (h : G.Simple) {e a : E} {x y : V}
    (he : G.Touches e x y) (ha : G.Touches a x y) : e = a := by
  rcases ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h.unique e a he
  · exact h.unique e a he.symm

lemma Simple.join (g : G.Simple) (h : H.Simple)
    (dis : ∀ e a, ¬ G.Touches e (H.src a) (H.dst a)) : (G.join H).Simple := by
  constructor
  · rintro (e|a); exact g.ne e; exact h.ne a
  · rintro (e|a) (d|b) he
    · exact congrArg Sum.inl (g.unique _ _ he)
    · exact (dis e b he).elim
    · exact (dis d a (he.elim (fun h => .inl ⟨h.1.symm,h.2.symm⟩)
        (fun h => .inr ⟨h.2.symm,h.1.symm⟩))).elim
    · exact congrArg Sum.inr (h.unique _ _ he)

lemma Simple.change (g : G.Simple) {f : V → W} (h : Function.Injective f) :
    (G.change f).Simple := by
  refine ⟨fun e he => g.ne e (h he),fun e a he => g.unique e a ?_⟩
  simpa only [Touches,Road.change,Function.comp_apply,h.eq_iff] using he

variable [DecidableEq V] [Fintype V] [Fintype E]

lemma Simple.degree (h : G.Simple) (x : V) :
    valency G.graph x = G.deg (fun _ => 1) x := by
  classical
  have he (y : V) : (if G.graph.Adj x y then 1 else 0) = ∑ e,
      (mark x (G.src e) * mark y (G.dst e) + mark x (G.dst e) * mark y (G.src e)) := by
    by_cases ha : G.graph.Adj x y
    · rw [ite_eq_left ha]
      obtain ⟨hn,e,ht⟩ := ha
      rw [sum_eq_single e]
      · rcases ht with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> simp [mark,h₁,h₂,hn]
      · intro a _ hn'
        have ht' : ¬ G.Touches a x y := fun hu => hn' (h.eq hu ht)
        simp only [Touches] at ht'
        simp [mark]
        grind
      · simp
    · rw [ite_eq_right ha]
      symm
      refine sum_eq_zero fun e _ => ?_
      have hn := h.ne e
      change ¬ (x ≠ y ∧ ∃ e, G.Touches e x y) at ha
      have hh : ¬ G.Touches e x y := fun ht => ha ⟨by
        rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩; exact hn; exact hn.symm,e,ht⟩
      simp only [Touches] at hh
      simp [mark]
      grind
  rw [valency,card_filter]
  simp only [he]
  rw [sum_comm]
  simp [sum_add_distrib,mark,deg,inc]

end Road
end TspCount

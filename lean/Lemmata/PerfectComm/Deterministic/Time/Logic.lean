module

public import Lemmata.PerfectComm.Deterministic.Time.Composition

@[expose] public section

/-! Conditional execution. Only the branch reached has to run on a given input. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Time
open Finset Classical

variable {I J K : Type} {s : World I} {t : World J} {w : World K} {f : J → I} {g : K → J}
  {x y : I → Word} {a b : I → ℕ} {α β : I → Type} [∀ i, Codec (α i)] [∀ i, Codec (β i)]
  {u : ∀ i, α i} {v : ∀ i, β i} {p q : I → Prop}

theorem Truth.known (h : Truth s p) : Known s (fun i => decide (p i)) := h

theorem Seen.cond (h : Truth s p)
    (yes : ∀ {J : Type} {t : World J} {f : J → I}, Refines t s f →
      (∀ j, p (f j)) → Seen t (fun j => x (f j)))
    (no : ∀ {J : Type} {t : World J} {f : J → I}, Refines t s f →
      (∀ j, ¬p (f j)) → Seen t (fun j => x (f j))) : Seen s x := by
  obtain ⟨P,c,hc⟩ := h.known.seen
  obtain ⟨Q,d,hd⟩ := yes (s.restrict (Subtype.val (p:=p))) (fun j => j.property)
  obtain ⟨R,e,he⟩ := no (s.restrict (Subtype.val (p:=fun i => ¬p i))) (fun j => j.property)
  apply Seen.of_small (.cond P Q R) (((Small.budget s c).add
    (Small.budget s (d+e))).add (Small.const _ 1))
  intro i
  apply Run.cond (hc i) _ le_rfl
  by_cases hi : p i
  · rw [decide_eq_true hi,ite_eq_left rfl]
    exact (hd ⟨i,hi⟩).mono (budget_mono s (Nat.le_add_right _ _) _)
  · rw [decide_eq_false hi,ite_eq_right Bool.false_ne_true]
    exact (he ⟨i,hi⟩).mono (budget_mono s (Nat.le_add_left _ _) _)

theorem Known.cond (h : Truth s p)
    (yes : ∀ {J : Type} {t : World J} {f : J → I}, Refines t s f →
      (∀ j, p (f j)) → Known t (fun j => u (f j)))
    (no : ∀ {J : Type} {t : World J} {f : J → I}, Refines t s f →
      (∀ j, ¬p (f j)) → Known t (fun j => u (f j))) : Known s u :=
  Seen.cond (x:=fun i => enc (u i)) h (fun r g => yes r g) (fun r g => no r g)

theorem Truth.cond (h : Truth s p)
    (yes : ∀ {J : Type} {t : World J} {f : J → I}, Refines t s f →
      (∀ j, p (f j)) → Truth t (fun j => q (f j)))
    (no : ∀ {J : Type} {t : World J} {f : J → I}, Refines t s f →
      (∀ j, ¬p (f j)) → Truth t (fun j => q (f j))) : Truth s q :=
  Known.cond (u:=fun i => decide (q i)) h (fun r g => yes r g) (fun r g => no r g)

theorem Known.ite [∀ i, Decidable (p i)] {u' : ∀ i, α i}
    (h : Truth s p) (hu : Known s u) (hv : Known s u') :
    Known s (fun i => if p i then u i else u' i) :=
  Known.cond h (fun r g => (hu.pull r).congr (fun j => (ite_eq_left (g j)).symm))
    (fun r g => (hv.pull r).congr (fun j => (ite_eq_right (g j)).symm))

theorem Truth.congr (h : Truth s p) (eq : ∀ i, p i ↔ q i) : Truth s q := by
  rwa [← funext (show ∀ i, p i = q i from fun i => propext (eq i))]

theorem Known.bool (s : World I) (b : Bool) : Known s (fun _ => b) := by
  cases b
  · exact (Seen.nat s 0).congr (fun _ => by simp)
  · exact (Seen.nat s 1).congr (fun _ => by simp)

theorem Truth.const (s : World I) (P : Prop) : Truth s (fun _ => P) :=
  Known.bool s (decide P)

theorem Known.eq {u' : ∀ i, α i} (h : Known s u) (g : Known s u') :
    Truth s (fun i => u i = u' i) := by
  apply (h.pair g).atom .eq (Short.bool s (fun i => decide (u i = u' i)))
  intro i
  simp [Op.eval,Codec.inj.eq_iff]

theorem Truth.of_bool [∀ i, Decidable (p i)] (h : Known s (fun i => decide (p i))) : Truth s p :=
  h.congr (fun i => by simp)

theorem Known.leCode {u' : ∀ i, α i} (h : Known s u) (g : Known s u') :
    Truth s (fun i => enc (u i) ≤ enc (u' i)) := by
  apply Truth.of_bool
  apply (h.pair g).atom .le (Short.bool s (fun i => decide (enc (u i) ≤ enc (u' i))))
  intro i
  simp [Op.eval]

theorem Known.isTrue {b : I → Bool} (h : Known s b) : Truth s (fun i => b i) :=
  h.eq (Known.bool _ true)

theorem Truth.toBool [∀ i, Decidable (p i)] (h : Truth s p) :
    Known s (fun i => decide (p i)) :=
  h.known.congr (fun i => by simp)

theorem Truth.not (h : Truth s p) : Truth s (fun i => ¬ p i) := by
  apply Truth.cond h
  · intro J t f r g
    exact (Truth.const _ False).congr (fun j => by simp [g j])
  · intro J t f r g
    exact (Truth.const _ True).congr (fun j => by simp [g j])

theorem Truth.and (h : Truth s p) (g : Truth s q) : Truth s (fun i => p i ∧ q i) := by
  apply Truth.cond h
  · intro J t f r k
    exact (g.pull r).congr (fun j => by simp [k j])
  · intro J t f r k
    exact (Truth.const _ False).congr (fun j => by simp [k j])

theorem Truth.or (h : Truth s p) (g : Truth s q) : Truth s (fun i => p i ∨ q i) :=
  (h.not.and g.not).not.congr (fun i => by tauto)

theorem Truth.imp (h : Truth s p) (g : Truth s q) : Truth s (fun i => p i → q i) :=
  (h.not.or g).congr (fun i => by tauto)

theorem Truth.iff (h : Truth s p) (g : Truth s q) : Truth s (fun i => p i ↔ q i) :=
  ((h.imp g).and (g.imp h)).congr (fun i => by tauto)

theorem Known.ne {u' : ∀ i, α i} (h : Known s u) (g : Known s u') :
    Truth s (fun i => u i ≠ u' i) := (h.eq g).not

end Lemmata.PerfectComm.StabGen.Time

module

public import Lemmata.PerfectComm.Deterministic.Binary.Scope

@[expose] public section

/-! Branches on the first bit and elementary list and product operations. -/

namespace Lemmata.PerfectComm.StabGen.Binary
open StabGen.Time (Small World budget)

variable {I J K : Type} {s : Scope I} {t : Scope J} {w : Scope K} {f : J → I} {g : K → J}
  {α β γ : Type} [Wire α] [Wire β] [Wire γ]
  {x y : I → α} {u : I → β} {v : I → γ}
  {L M : I → List α} {a b d : I → ℕ} {p q : I → Bool}

open Classical

def Test (s : Scope I) (P : I → Prop) := Can s (fun i => decide (P i))

variable {P Q : I → Prop}

theorem Can.split (h : Can s u) (eq : ∀ i, (pack (u i)).flag = true ↔ P i)
    (yes : ∀ {J : Type} {t : Scope J} {f : J → I}, Sub t s f → (∀ j, P (f j)) →
      Can t (fun j => x (f j)))
    (no : ∀ {J : Type} {t : Scope J} {f : J → I}, Sub t s f → (∀ j, ¬ P (f j)) →
      Can t (fun j => x (f j))) : Can s x := by
  obtain ⟨p,hp,c,hc⟩ := h
  obtain ⟨q,hq,d,hd⟩ := yes (narrowed s P) (fun j => j.property)
  obtain ⟨r,hr,l,hl⟩ := no (narrowed s (fun i => ¬ P i)) (fun j => j.property)
  have m := (Small.budget s.base d).add (Small.budget s.base l)
  have cost := (((Small.budget s.base c).add m).add s.bounded).add m
  refine ⟨.cond p q r,fun i => ?_,?_⟩
  · simp only [BitProg.execute,pay,hp,eq]
    by_cases b : P i
    · rw [ite_eq_left b]
      exact hq ⟨i,b⟩
    · rw [ite_eq_right b]
      exact hr ⟨i,b⟩
  · apply (cost.add (Small.const _ 1)).mono
    intro i
    have a : (p.execute (s.input i)).2 ≤ budget s.base c i := hc i
    simp only [BitProg.execute,pay,hp,eq]
    by_cases b : P i
    · rw [ite_eq_left b]
      have k : (q.execute (s.input i)).2 ≤ budget s.base d i := hd ⟨i,b⟩
      have := q.charged (s.input i)
      omega
    · rw [ite_eq_right b]
      have k : (r.execute (s.input i)).2 ≤ budget s.base l i := hl ⟨i,b⟩
      have := r.charged (s.input i)
      omega

theorem Can.flag (h : Can s x) : Can s (fun i => (pack (x i)).flag) := by
  apply Can.split (P:=fun i => (pack (x i)).flag = true) h (fun _ => Iff.rfl)
  · intro J t f r e
    exact (Can.fixed t true).congr (fun _ => (e _).symm)
  · intro J t f r e
    exact (Can.fixed t false).congr (fun j => (Bool.eq_false_iff.mpr (e j)).symm)

theorem Test.branch (h : Test s P)
    (yes : ∀ {J : Type} {t : Scope J} {f : J → I}, Sub t s f → (∀ j, P (f j)) →
      Can t (fun j => x (f j)))
    (no : ∀ {J : Type} {t : Scope J} {f : J → I}, Sub t s f → (∀ j, ¬ P (f j)) →
      Can t (fun j => x (f j))) : Can s x :=
  Can.split (P:=P) h (fun i => by simp) yes no

theorem Test.ite [∀ i, Decidable (P i)] (h : Test s P) (k : Can s x) (m : Can s y) :
    Can s (fun i => if P i then x i else y i) := by
  apply h.branch
  · intro J t f r e
    exact (k.pull r).congr (fun _ => (ite_eq_left (e _)).symm)
  · intro J t f r e
    exact (m.pull r).congr (fun _ => (ite_eq_right (e _)).symm)

theorem Test.congr (h : Test s P) (eq : ∀ i, P i ↔ Q i) : Test s Q := funext (fun i => propext (eq i)) ▸ h

theorem Test.pull (h : Test s P) (r : Sub t s f) : Test t (fun j => P (f j)) := Can.pull h r

theorem Can.test (h : Can s p) : Test s (fun i => p i = true) := by
  apply h.congr
  intro i
  simp

theorem Can.ite (h : Can s p) (k : Can s x) (m : Can s y) :
    Can s (fun i => if p i then x i else y i) := h.test.ite k m

theorem Can.bnot (h : Can s p) : Can s (fun i => !(p i)) :=
  (h.ite (fixed _ false) (fixed _ true)).congr (fun i => by cases p i <;> rfl)

theorem Can.band (h : Can s p) (k : Can s q) : Can s (fun i => p i && q i) :=
  (h.ite k (fixed _ false)).congr (fun i => by cases p i <;> rfl)

theorem Can.bor (h : Can s p) (k : Can s q) : Can s (fun i => p i || q i) :=
  (h.ite (fixed _ true) k).congr (fun i => by cases p i <;> rfl)

theorem Test.not (h : Test s P) : Test s (fun i => ¬ P i) :=
  Can.congr (Can.bnot h) (fun _ => by simp)

theorem Test.and (h : Test s P) (k : Test s Q) : Test s (fun i => P i ∧ Q i) :=
  Can.congr (Can.band h k) (fun _ => by simp)

theorem Test.or (h : Test s P) (k : Test s Q) : Test s (fun i => P i ∨ Q i) :=
  Can.congr (Can.bor h k) (fun _ => by simp)

theorem Can.nil (s : Scope I) (α : Type) [Wire α] : Can s (fun _ => ([] : List α)) := fixed _ _

theorem Can.cons (h : Can s x) (l : Can s L) : Can s (fun i => x i :: L i) :=
  (h.pair l).cast (fun _ => rfl)

theorem Can.nonempty (h : Can s L) : Test s (fun i => L i ≠ []) :=
  h.flag.test.congr (fun i => by cases L i <;> simp [Cell.flag])

theorem Can.isNil (h : Can s L) : Test s (fun i => L i = []) :=
  h.nonempty.not.congr (fun _ => by simp)

theorem Can.uncons (h : Can s L) (k : ∀ i, L i = x i :: M i) :
    Can s x ∧ Can s M := by
  have b : Can s (fun i => (x i,M i)) := h.cast (fun i => by rw [k]; rfl)
  exact ⟨b.fst,b.snd⟩

theorem Can.tail (h : Can s L) : Can s (fun i => (L i).tail) := by
  apply h.isNil.branch
  · intro J t f r e
    exact (Can.nil t α).congr (fun _ => by rw [e]; rfl)
  · intro J t f r e
    exact ((h.pull r).uncons (x:=fun j => (L (f j)).head (e j))
      (M:=fun j => (L (f j)).tail) (fun _ => (List.cons_head_tail _).symm)).2

theorem Can.headD (h : Can s L) (k : Can s x) :
    Can s (fun i => (L i).headD (x i)) := by
  apply h.isNil.branch
  · intro J t f r e
    exact (k.pull r).congr (fun _ => by rw [e]; rfl)
  · intro J t f r e
    apply And.left ((h.pull r).uncons (M:=fun j => (L (f j)).tail) _)
    intro j
    generalize ha : L (f j) = l
    cases l with
    | nil => exact False.elim (e j ha)
    | cons => rfl

end Lemmata.PerfectComm.StabGen.Binary

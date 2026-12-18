module

public import Lemmata.PerfectComm.Deterministic.Time.Graph

@[expose] public section

/-! A least feasible element, optimization by a bounded scan, and the
greedy deletion routine used to trim a set to a given weight. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Time
open Finset Classical

variable {I J K : Type} {s : World I} {t : World J} {w : World K} {f : J → I} {g : K → J}
  {x y : I → Word} {a b : I → ℕ} {α β : I → Type} [∀ i, Codec (α i)] [∀ i, Codec (β i)]
  {u : ∀ i, α i} {v : ∀ i, β i} {p q : I → Prop}

variable {S T : ∀ i, Finset (α i)} {F : ∀ i, α i → β i}

theorem Known.dite {A : ∀ i, p i → α i} {B : ∀ i, ¬p i → α i}
    [∀ i, Decidable (p i)] (h : Truth s p)
    (yes : ∀ {J : Type} {t : World J} {f : J → I}, Refines t s f →
      ∀ e : ∀ j, p (f j), Known t (fun j => A (f j) (e j)))
    (no : ∀ {J : Type} {t : World J} {f : J → I}, Refines t s f →
      ∀ e : ∀ j, ¬p (f j), Known t (fun j => B (f j) (e j))) :
    Known s (fun i => _root_.dite (p i) (A i) (B i)) :=
  Known.cond h (fun r e => (yes r e).congr (fun j => (dite_eq_left (e j)).symm))
    (fun r e => (no r e).congr (fun j => (dite_eq_right (e j)).symm))

theorem Known.branch (h : Truth s p) {u' : ∀ i, α i} [∀ i, Decidable (p i)]
    (yes : ∀ {J : Type} {t : World J} {f : J → I}, Refines t s f →
      (∀ j, p (f j)) → Known t (fun j => u (f j)))
    (no : ∀ {J : Type} {t : World J} {f : J → I}, Refines t s f →
      (∀ j, ¬p (f j)) → Known t (fun j => u' (f j))) :
    Known s (fun i => if p i then u i else u' i) :=
  Known.cond h (fun r e => (yes r e).congr (fun j => (ite_eq_left (e j)).symm))
    (fun r e => (no r e).congr (fun j => (ite_eq_right (e j)).symm))

theorem Known.orDefault (h : Known s S) (z : Known s u) :
    Known s (fun i => if e : (S i).Nonempty then StabGen.least (S i) e else u i) :=
  Known.dite h.nonempty (fun r e => (h.pull r).least e) (fun r _ => z.pull r)

theorem Known.minReal (h : Known s S) (F : ∀ i, α i → ℝ) (z : Known s u)
    (test : ∀ {J : Type} {t : World J} {f : J → I}, Refines t s f →
      ∀ {x : ∀ j, α (f j)}, Known t x → Known t (fun j => F (f j) (x j))) :
    Known s (fun i => minimize (S i) (F i) (u i)) := by
  let L := fun i => (S i).filter fun v => ∀ x ∈ S i, F i v ≤ F i x
  have ok : Known s L := by
    unfold L
    apply h.filter
    intro J t f r y k _
    apply (h.pull r).all
    intro K w g d x l _
    exact ((test r k).pull d).le (test (d.trans r) l)
  exact ok.orDefault z

theorem Known.minNat (h : Known s S) (F : ∀ i, α i → ℕ) (z : Known s u)
    (test : ∀ {J : Type} {t : World J} {f : J → I}, Refines t s f →
      ∀ {x : ∀ j, α (f j)}, Known t x → Known t (fun j => F (f j) (x j))) :
    Known s (fun i => minimize (S i) (F i) (u i)) := by
  let L := fun i => (S i).filter fun v => ∀ x ∈ S i, F i v ≤ F i x
  have ok : Known s L := by
    unfold L
    apply h.filter
    intro J t f r y k _
    apply (h.pull r).all
    intro K w g d x l _
    exact ((test r k).pull d).nle (test (d.trans r) l)
  exact ok.orDefault z

open Lemmata.PerfectComm.Weighted

variable {A : Type} [Codec A]

theorem trim_sub (d : A → ℝ) (r : ℝ) (V : Finset A) (n : ℕ) :
    trimAux d r n V ⊆ V := by
  induction n generalizing V with
  | zero => exact le_rfl
  | succ n ih =>
    rw [trimAux]
    split
    · dsimp only
      split
      · exact (ih _).trans (erase_subset ..)
      · exact le_rfl
    · exact le_rfl

theorem trim_succ (d : A → ℝ) (r : ℝ) (V : Finset A) (n : ℕ) :
    trimAux d r (n+1) V = trimAux d r 1 (trimAux d r n V) := by
  induction n generalizing V with
  | zero => rfl
  | succ n ih =>
    rw [trimAux.eq_2 d r V (n+1),trimAux.eq_2 d r V n]
    split
    · dsimp only
      split
      · exact ih _
      · rw [trimAux.eq_2 d r V 0]
        split
        · dsimp only; split <;> first | contradiction | rfl
        · contradiction
    · rw [trimAux.eq_2 d r V 0]
      split <;> first | contradiction | rfl

theorem Known.boundedSets {Z : ∀ i, ℕ → Finset (α i)} (h : Known s S)
    (sub : ∀ i k, Z i k ⊆ S i) (a : I → ℕ) :
    ∃ c, ∀ i k, k < a i → Size (Z i k) (budget s c i) := by
  obtain ⟨c,hc⟩ := h.short
  obtain ⟨d,hd⟩ := (Small.budget s c).mul ((Small.budget s c).add (Small.const _ 1))
  exact ⟨d,fun i k _ => (Size.subset (hc i) (sub i k)).mono (hd i)⟩

theorem Known.trim (h : Known s S) {r : I → ℝ} (k : Known s r)
    (d : ∀ i, α i → ℝ)
    (test : ∀ {J : Type} {t : World J} {f : J → I}, Refines t s f →
      ∀ {x : ∀ j, α (f j)}, Known t x → Known t (fun j => d (f j) (x j))) :
    Known s (fun i => StabGen.trim (d i) (r i) (S i)) := by
  apply Known.iterate (fun i j => trimAux (d i) (r i) j (S i)) h.card h.short.card h
    (h.boundedSets (fun _ _ => trim_sub ..) _)
  intro J t f l j _ _ prev
  simp only [trim_succ _ _ _ (j _)]
  simp only [trimAux]
  apply Known.dite prev.nonempty
  · intro K w g m e
    have X := (prev.pull m).erase ((prev.pull m).least e)
    have val := X.sum (fun k => d (f (g k)))
      (fun {_ _ _} b {_} v _ => test (b.trans (m.trans l)) v)
    exact Known.ite ((k.pull (m.trans l)).le val) X (prev.pull m)
  · intro K w g m _
    exact prev.pull m

end Lemmata.PerfectComm.StabGen.Time

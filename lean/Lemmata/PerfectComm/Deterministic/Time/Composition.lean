module

public import Lemmata.PerfectComm.Deterministic.Time.Budget

@[expose] public section

/-! Composition, reindexing inputs and access to local variables. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Time
open Finset Classical

variable {I J K : Type} {s : World I} {t : World J} {w : World K} {f : J → I} {g : K → J}
  {x y : I → Word} {a b : I → ℕ} {α β : I → Type} [∀ i, Codec (α i)] [∀ i, Codec (β i)]
  {u : ∀ i, α i} {v : ∀ i, β i} {p q : I → Prop}

namespace Seen

theorem of_small (p : Prog) (ha : Small s a) (run : ∀ i, Run p (s.input i) (x i) (a i)) :
    Seen s x := by
  obtain ⟨c,hc⟩ := ha
  exact ⟨p,c,fun i => (run i).mono (hc i)⟩

theorem packed (h : Seen s x) : Packed s x := by
  obtain ⟨p,c,hc⟩ := h
  exact ⟨c,fun i => (hc i).fits⟩

theorem congr (h : Seen s x) (eq : ∀ i, x i = y i) : Seen s y := funext eq ▸ h

theorem prim (o : Op) (g : Packed s y) (eq : ∀ i, o.eval (s.input i) = y i) :
    Seen s y := by
  obtain ⟨c,hc⟩ := s.bounded
  obtain ⟨d,hd⟩ := g
  apply of_small (.atom o) (Small.budget s (c+d)).fee
  intro i
  rw [← eq]
  apply Run.atom ((hc i).mono (budget_mono s (Nat.le_add_right _ _) _)) _ le_rfl
  rw [eq]
  exact (hd i).mono (budget_mono s (Nat.le_add_left _ _) _)

theorem input (s : World I) : Seen s s.input := prim .input (Packed.input _) (fun _ => rfl)

theorem blank (s : World I) : Seen s (fun _ => []) :=
  prim .blank (Packed.of_small (Small.const _ 0) (fun _ => Fits.nil _)) (fun _ => rfl)

theorem nat (s : World I) (a : ℕ) : Seen s (fun _ => enc a) :=
  prim (.lit a) (Short.nat (Small.const s a)) (fun _ => rfl)

theorem seq (h : Seen s x) (q : Prog) (ha : Small s a)
    (run : ∀ i, Run q (x i) (y i) (a i)) : Seen s y := by
  obtain ⟨p,c,hc⟩ := h
  exact of_small (.seq p q) (((Small.budget s c).add ha).add (Small.const _ 1))
    (fun i => Run.seq (hc i) (run i) le_rfl)

theorem atom (h : Seen s x) (o : Op) (g : Packed s y) (eq : ∀ i, o.eval (x i) = y i) :
    Seen s y := by
  obtain ⟨c,hc⟩ := h.packed
  obtain ⟨d,hd⟩ := g
  apply h.seq (.atom o) (Small.budget s (c+d)).fee
  intro i
  rw [← eq]
  apply Run.atom ((hc i).mono (budget_mono s (Nat.le_add_right _ _) _)) _ le_rfl
  rw [eq]
  exact (hd i).mono (budget_mono s (Nat.le_add_left _ _) _)

theorem pair (h : Seen s x) (g : Seen s y) : Seen s (fun i => Word.pair (x i) (y i)) := by
  obtain ⟨p,c,hc⟩ := h
  obtain ⟨q,d,hd⟩ := g
  exact of_small (.pair p q) ((Small.budget s c).add (Small.budget s d)).fee
    (fun i => Run.pair (hc i) (hd i) le_rfl)

theorem left (h : Seen s (fun i => Word.pair (x i) (y i))) : Seen s x := by
  obtain ⟨c,hc⟩ := h.packed
  exact h.atom .left ⟨c,fun i => (hc i).split.1⟩ (fun _ => Word.left_pair ..)

theorem right (h : Seen s (fun i => Word.pair (x i) (y i))) : Seen s y := by
  obtain ⟨c,hc⟩ := h.packed
  exact h.atom .right ⟨c,fun i => (hc i).split.2⟩ (fun _ => Word.right_pair ..)

end Seen

structure Refines (t : World J) (s : World I) (f : J → I) : Prop where
  scale : ∀ j, t.scale j = s.scale (f j)
  input : Seen t (fun j => s.input (f j))

theorem Small.pull (h : Small s a) (r : Refines t s f) : Small t (fun j => a (f j)) :=
  h.reindex r.scale

theorem Packed.pull (h : Packed s x) (r : Refines t s f) : Packed t (fun j => x (f j)) :=
  h.reindex r.scale

theorem Short.pull (h : Short s u) (r : Refines t s f) : Short t (fun j => u (f j)) :=
  h.reindex r.scale

theorem Seen.pull (h : Seen s x) (r : Refines t s f) : Seen t (fun j => x (f j)) := by
  obtain ⟨p,c,hc⟩ := h
  exact r.input.seq p ((Small.budget s c).pull r) (fun j => hc (f j))

theorem Known.pull (h : Known s u) (r : Refines t s f) : Known t (fun j => u (f j)) :=
  Seen.pull h r

theorem Truth.pull (h : Truth s p) (r : Refines t s f) : Truth t (fun j => p (f j)) :=
  Seen.pull (x:=fun i => enc (decide (p i))) h r

theorem Refines.trans (r : Refines w t g) (l : Refines t s f) :
    Refines w s (fun k => f (g k)) :=
  ⟨fun k => (r.scale k).trans (l.scale (g k)),l.input.pull r⟩

theorem Refines.id (s : World I) : Refines s s (fun i => i) :=
  ⟨fun _ => rfl,Seen.input _⟩

namespace World

def along (s : World I) (f : J → I) : World J where
  scale j := s.scale (f j)
  positive j := s.positive (f j)
  input j := s.input (f j)
  bounded := by
    obtain ⟨c,hc⟩ := s.bounded
    exact ⟨c,fun j => hc (f j)⟩

theorem restrict (s : World I) (f : J → I) : Refines (s.along f) s f :=
  ⟨fun _ => rfl,Seen.input _⟩

variable {z : J → Word}

def over (s : World I) (f : J → I) (z : J → Word) (h : Packed (s.along f) z) : World J where
  scale j := s.scale (f j)
  positive j := s.positive (f j)
  input j := Word.pair (s.input (f j)) (z j)
  bounded := (Packed.input (s.along f)).pair h

theorem outer (h : Packed (s.along f) z) : Refines (s.over f z h) s f :=
  ⟨fun _ => rfl,Seen.left (y:=z) (Seen.input (s.over f z h))⟩

theorem localVar (h : Packed (s.along f) z) : Seen (s.over f z h) z :=
  Seen.right (x:=fun j => s.input (f j)) (Seen.input (s.over f z h))

end World

namespace Known

theorem seen (h : Known s u) : Seen s (fun i => enc (u i)) := h
theorem short (h : Known s u) : Short s u := h.seen.packed
theorem of_seen (h : Seen s (fun i => enc (u i))) : Known s u := h

theorem congr {u' : ∀ i, α i} (h : Known s u) (eq : ∀ i, u i = u' i) : Known s u' :=
  funext eq ▸ h

theorem code (h : Known s u) (eq : ∀ i, enc (u i) = enc (v i)) : Known s v :=
  h.seen.congr eq

theorem atom (h : Known s u) (o : Op) (g : Short s v) (eq : ∀ i, o.eval (enc (u i)) = enc (v i)) :
    Known s v := h.seen.atom o g eq

theorem pair (h : Known s u) (g : Known s v) : Known s (fun i => (u i,v i)) :=
  h.seen.pair g.seen

theorem fst {z : ∀ i, α i × β i} (h : Known s z) : Known s (fun i => (z i).1) :=
  Seen.left (y:=fun i => enc (z i).2) h

theorem snd {z : ∀ i, α i × β i} (h : Known s z) : Known s (fun i => (z i).2) :=
  Seen.right (x:=fun i => enc (z i).1) h

theorem val {P : ∀ i, α i → Prop} {z : ∀ i, Subtype (P i)} (h : Known s z) :
    Known s (fun i => (z i).val) := h

theorem subty (h : Known s u) {P : ∀ i, α i → Prop} (hu : ∀ i, P i (u i)) :
    Known s (fun i => (⟨u i,hu i⟩ : Subtype (P i))) := h

theorem finVal {z : ∀ i, Fin (a i)} (h : Known s z) : Known s (fun i => (z i).val) := h

theorem fin (h : Known s a) (lt : ∀ i, a i < b i) :
    Known s (fun i => (⟨a i,lt i⟩ : Fin (b i))) := h

end Known
end Lemmata.PerfectComm.StabGen.Time

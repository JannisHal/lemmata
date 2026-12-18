module

public import Lemmata.PerfectComm.Deterministic.Binary.Core

@[expose] public section

/-! Uniformity and resource closure for binary programs. The scale of
a subcomputation stays the scale of its original graph instance. -/

namespace Lemmata.PerfectComm.StabGen.Binary
open StabGen.Time (Small World budget)

structure Scope (I : Type) where
  base : World I
  input : I → Cell
  bounded : Small base (fun i => (input i).len)

def Can {I α : Type} [Wire α] (s : Scope I) (x : I → α) : Prop :=
  ∃ p : BitProg, (∀ i, (p.execute (s.input i)).1 = pack (x i)) ∧
    Small s.base (fun i => (p.execute (s.input i)).2)

structure Sub {I J : Type} (t : Scope J) (s : Scope I) (f : J → I) : Prop where
  scale : ∀ j, t.base.scale j = s.base.scale (f j)
  input : Can t (fun j => s.input (f j))
variable {I J K : Type} {s : Scope I} {t : Scope J} {w : Scope K} {f : J → I} {g : K → J}
  {α β γ : Type} [Wire α] [Wire β] [Wire γ]
  {x y : I → α} {u : I → β} {v : I → γ}
  {L M : I → List α} {a b d : I → ℕ} {p q : I → Bool}

theorem source (s : Scope I) : Can s s.input :=
  ⟨.input,fun _ => rfl,((((Small.const _ 0).add s.bounded).add s.bounded).add (Small.const _ 1))⟩

namespace Can

theorem congr (h : Can s x) (eq : ∀ i, x i = y i) : Can s y := funext eq ▸ h

theorem cast (h : Can s x) (eq : ∀ i, pack (x i) = pack (u i)) : Can s u := by
  obtain ⟨p,hp,k⟩ := h
  exact ⟨p,fun i => (hp i).trans (eq i),k⟩

theorem bound (h : Can s x) : Small s.base (fun i => size (x i)) := by
  obtain ⟨p,hp,k⟩ := h
  apply k.mono
  intro i
  have b := p.charged (s.input i)
  rw [hp i] at b
  unfold size
  omega

theorem fixed (s : Scope I) (v : α) : Can s (fun _ => v) :=
  ⟨.lit (pack v),fun _ => rfl,(((Small.const _ 0).add s.bounded).add (Small.const _ (size v))).add (Small.const _ 1)⟩

theorem pull (h : Can s x) (r : Sub t s f) : Can t (fun j => x (f j)) := by
  have b := h.bound.reindex r.scale
  obtain ⟨p,hp,k⟩ := h
  obtain ⟨q,hq,l⟩ := r.input
  refine ⟨q.seq p,fun j => by simp only [BitProg.execute,pay,hq,pack_cell,hp],?_⟩
  apply ((((l.add (k.reindex r.scale)).add t.bounded).add b).add (Small.const _ 1)).mono
  intro j
  simp only [BitProg.execute,pay,hq,pack_cell,hp,size,le_refl]

theorem pair (h : Can s x) (k : Can s u) : Can s (fun i => (x i,u i)) := by
  have b := (h.bound.add k.bound).add (Small.const _ 1)
  obtain ⟨p,hp,l⟩ := h
  obtain ⟨q,hq,r⟩ := k
  refine ⟨p.pair q,fun i => by simp only [BitProg.execute,pay,hp,hq,pack_pair],?_⟩
  apply ((((l.add r).add s.bounded).add b).add (Small.const _ 1)).mono
  intro i
  simp only [BitProg.execute,pay,hp,hq,Cell.len,size,le_refl]

theorem fst {z : I → α × β} (h : Can s z) : Can s (fun i => (z i).1) := by
  have b := h.bound
  obtain ⟨p,hp,l⟩ := h
  refine ⟨p.seq .left,fun i => ?_,?_⟩
  · simp only [BitProg.execute,pay,hp]
    rfl
  · apply (((((l.add b).add b).add b).add s.bounded).add (Small.const _ 2)).mono
    intro i
    simp only [BitProg.execute,pay,hp,size]
    rcases z i with ⟨x,y⟩
    rw [pack_pair,Cell.len,Cell.left]
    omega

theorem snd {z : I → α × β} (h : Can s z) : Can s (fun i => (z i).2) := by
  have b := h.bound
  obtain ⟨p,hp,l⟩ := h
  refine ⟨p.seq .right,fun i => ?_,?_⟩
  · simp only [BitProg.execute,pay,hp]
    rfl
  · apply (((((l.add b).add b).add b).add s.bounded).add (Small.const _ 2)).mono
    intro i
    simp only [BitProg.execute,pay,hp,size]
    rcases z i with ⟨x,y⟩
    rw [pack_pair,Cell.len,Cell.right]
    omega

end Can

theorem Sub.trans (a : Sub w t g) (b : Sub t s f) : Sub w s (f ∘ g) :=
  ⟨fun _ => (a.scale _).trans (b.scale _),b.input.pull a⟩

def narrow (s : Scope I) (P : I → Prop) : Scope {i // P i} where
  base := { scale i := s.base.scale i.val, positive i := s.base.positive i.val,
            input _ := [], bounded := ⟨0,fun _ => Time.Fits.nil _⟩ }
  input i := s.input i.val
  bounded := by
    obtain ⟨c,k⟩ := s.bounded
    exact ⟨c,fun i => k i.val⟩

theorem narrowed (s : Scope I) (P : I → Prop) : Sub (narrow s P) s Subtype.val :=
  ⟨fun _ => rfl,source _⟩

end Lemmata.PerfectComm.StabGen.Binary

module

public import Lemmata.PerfectComm.Deterministic.Sharp.Split

@[expose] public section

/-! The weighted alternative and a public algorithm for finding it. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Sharp
open Finset Classical Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
open Lemmata.PerfectComm (Perfect digits)

variable {α : Type} [Fintype α] {G F O : SimpleGraph α} {w : α → ℝ}
  {U V X Y Z D A B H P Q : Finset α} {x y z : α} {m n i j k d : ℕ} {a b : ℝ}

theorem Blocked.impossible (h : Blocked generatorScale G w V)
    (large : ∀ {F X}, Way G F → Form G w V 32 X →
      ¬ (7300000 ≤ Weighted.mass w X ∧ Sparse F w X 562000)) : False := by
  obtain ⟨F,f,X,form,many,sp⟩ := h.majority
  apply large f (form.mono (by decide))
  refine ⟨many,?_⟩
  intro z zx
  by_contra! hi
  let A := nbr F X z
  let B := nbr Fᶜ X z
  let H := lower B (deg F w A) (Weighted.mass w A - 454000)
  let Y := B \ H
  have sm : Weighted.mass w A ≤ 908000 := sp z zx
  change 562000 < Weighted.mass w A at hi
  have bad (x) (hx : x ∈ Y) : Weighted.mass w A - 454000 ≤ deg F w A x := by
    obtain ⟨xb,xh⟩ := mem_sdiff.mp hx
    exact le_of_not_gt fun t => xh (mem_filter.mpr ⟨xb,t.le⟩)
  have ys : Y ⊆ X := sdiff_subset.trans (nbr_sub ..)
  have cap := h.nn.cross bad
    (fun x hx => (h.nn.dmono F ys _).trans (sp x (nbr_sub F X z hx)))
  have bound : Weighted.mass w Y ≤ 4767000 := by
    apply le_of_mul_le_mul_right _ (show 0 < Weighted.mass w A - 454000 by linarith only [hi])
    linarith only [cap,hi]
  have sub : Weighted.mass w B ≤ Weighted.mass w Y + Weighted.mass w H := h.nn.diff ..
  have split : Weighted.mass w X ≤ w z + (Weighted.mass w A + Weighted.mass w B) := split_bound h.nn F X z
  have big : 1600000 ≤ Weighted.mass w H := by linarith only [many,sub,bound,split,h.atom z,sm]
  have u : Form G w V 4 A := (form.nbrs f z).mono (by decide)
  have v : Form G w V 8 H := ((form.nbrs f.compl z).low u f (a:=Weighted.mass w A-454000)
    (by simp)).mono (by decide)
  exact h.cut f f u (fun _ hx => (mem_nbr.mp hx).2) v
    (fun _ hx => (mem_nbr.mp (mem_filter.mp hx).1).2)
    (by norm_num [generatorScale]; linarith only [big]) (by
      intro b hb
      norm_num [generatorScale]
      exact (mem_filter.mp hb).2)

abbrev Choice (α : Type) := Bool × Bool × Finset α × Finset α

def valid (G : SimpleGraph α) (w : α → ℝ) (t : Choice α) : Prop :=
  if t.1 then Hole (color G t.2.1) w t.2.2.1 t.2.2.2 else Spot (color G t.2.1) w t.2.2.1

def flags := ({true,false} : Finset Bool)

def offers (G : SimpleGraph α) (w : α → ℝ) (V : Finset α) :=
  let L := pool G w V 32
  (flags ×ˢ flags ×ˢ L ×ˢ L).filter (valid G w)

omit [Fintype α] in
theorem Way.orient (h : Way G F) : ∃ f, F = color G f := by
  rcases h with rfl|rfl
  · exact ⟨true,rfl⟩
  · exact ⟨false,rfl⟩

theorem offer_exists (free : No5 G) (nn : NN w) (full : Weighted.mass w V = 8388608)
    (bound : ∀ X, Weighted.mass w X ≤ 8388608) : (offers G w V).Nonempty := by
  have flag (b : Bool) : b ∈ flags := by cases b <;> simp [flags]
  have put {X Y : Finset α} {p f : Bool} (u : Form G w V 32 X) (v : Form G w V 32 Y)
      (ok : valid G w (p,f,X,Y)) : (offers G w V).Nonempty := by
    unfold Form at u v
    exact ⟨_,mem_filter.mpr ⟨mem_product.mpr ⟨flag p,mem_product.mpr ⟨flag f,
      mem_product.mpr ⟨u,v⟩⟩⟩,ok⟩⟩
  by_contra bad
  have small {F X} (o : Way G F) (u : Form G w V 32 X) (sp : Spot F w X) : False := by
    obtain ⟨f,rfl⟩ := o.orient
    exact bad (put (p:=false) (f:=f) u u sp)
  apply Blocked.impossible (G:=G) (w:=w) (V:=V) _ (fun o u h => small o u (.inr h))
  refine ⟨free,nn,full,bound,?_,?_⟩
  · intro F X Y o u v hole
    obtain ⟨f,rfl⟩ := o.orient
    exact bad (put (p:=true) (f:=f) u v hole)
  · exact fun o u h => small o u (.inl h)

variable [Labels α]

def select (G : SimpleGraph α) (w : α → ℝ) (V : Finset α) : Choice α :=
  let L := offers G w V
  if e : L.Nonempty then least L e else (false,false,∅,∅)

theorem select_ok (free : No5 G) (nn : NN w) (full : Weighted.mass w V = 8388608)
    (bound : ∀ X, Weighted.mass w X ≤ 8388608) : valid G w (select G w V) := by
  have h := offer_exists free nn full bound
  unfold select
  dsimp only
  rw [dite_eq_left h]
  exact (mem_filter.mp (least_mem _ h)).2

end Lemmata.PerfectComm.StabGen.Sharp

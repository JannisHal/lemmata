module

public import Lemmata.PerfectComm.Deterministic.Sharp.Order

@[expose] public section

/-! A forward path of at most three edges ends at a common row.
The complement of that row gives the cut for the pivot lemma. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Sharp
open Finset Classical Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
open Lemmata.PerfectComm (Perfect digits)

variable {α : Type} [Fintype α] {G F O : SimpleGraph α} {w : α → ℝ}
  {U V X Y Z D A B H P Q : Finset α} {x y z : α} {m n i j k d : ℕ} {a b : ℝ}

namespace Blocked

variable {scale : CutScale} (h : Blocked scale G w V)
include h

theorem path (f : Way G F) (o : Way G O)
    (u : Form G w V 4 A) (side : ∀ a ∈ A, F.Adj z a)
    (p : Form G w V 10 P) (q : Form G w V 10 Q)
    (lp : ∀ a ∈ P, Fᶜ.Adj z a) (lq : ∀ a ∈ Q, Fᶜ.Adj z a)
    (pq : ∀ a ∈ P, ∀ b ∈ Q, deg O w A a ≤ deg O w A b)
    (xp : x ∈ P) (yq : y ∈ Q)
    (lo : 1 ≤ deg F w (upper P (deg O w A) (deg O w A x)) x)
    (hi : 1 ≤ deg F w (lower Q (deg O w A) (deg O w A y)) y) :
    deg O w (A \ nbr O A y) x ≤ 3 := by
  obtain ⟨a,ma,b,mb,e⟩ := h.meet f ((p.future u o x).nbrs f x)
    ((q.past u o y).nbrs f y) lo hi (by decide) (by decide)
  obtain ⟨aU,xa⟩ := mem_nbr.mp ma
  obtain ⟨bL,yb⟩ := mem_nbr.mp mb
  obtain ⟨ap,xa'⟩ := mem_filter.mp aU
  obtain ⟨bq,by'⟩ := mem_filter.mp bL
  let R := nbr O A
  have one := h.row f o u side (lp _ xp) (lp _ ap) xa xa'
  have two : Weighted.mass w (R a \ R b) ≤ 1 := by
    rcases e with rfl|e
    · simp [Weighted.mass]
    · exact h.row f o u side (lp _ ap) (lq _ bq) e (pq _ ap _ bq)
  have three := h.row f o u side (lq _ bq) (lq _ yq) yb.symm by'
  have sub : nbr O (A \ R y) x ⊆ R x \ R y := by
    intro v hv
    obtain ⟨va,xv⟩ := mem_nbr.mp hv
    exact mem_sdiff.mpr ⟨mem_nbr.mpr ⟨(mem_sdiff.mp va).1,xv⟩,(mem_sdiff.mp va).2⟩
  apply (h.nn.mono sub).trans
  have u₁ := loss_triangle h.nn (R x) (R a) (R y)
  have u₂ := loss_triangle h.nn (R a) (R b) (R y)
  unfold R at *
  linarith only [u₁,u₂,one,two,three]

theorem cut (f : Way G F) (o : Way G O)
    (u : Form G w V 4 A) (side : ∀ a ∈ A, F.Adj z a)
    (v : Form G w V 8 H) (off : ∀ b ∈ H, Fᶜ.Adj z b)
    (big : scale.B + (scale.D + scale.B) ≤ Weighted.mass w H) (sm : ∀ b ∈ H, deg O w A b ≤ Weighted.mass w A - scale.D) : False := by
  let s := deg O w A
  obtain ⟨t,_,q₀,p₀⟩ := threshold scale.pb (add_pos scale.pd scale.pb) h.nn big s
  let P := lower H s (s t)
  let Q := upper H s (s t)
  have p : Form G w V 10 P := (v.past u o t).mono (by decide)
  have q : Form G w V 10 Q := (v.future u o t).mono (by decide)
  have ph : P ⊆ H := filter_subset ..
  have qh : Q ⊆ H := filter_subset ..
  let B := bad F w P (score O w A true)
  let B' := bad F w Q (score O w A false)
  let C := P \ B
  have c := p.diff (p.rare u f o true)
  have small : Weighted.mass w B < scale.B := h.bad_mass f _ (p.rare u f o true) (by decide)
  have small' : Weighted.mass w B' < scale.B := h.bad_mass f _ (q.rare u f o false) (by decide)
  have mc : scale.D ≤ Weighted.mass w C := by
    change scale.D + scale.B ≤ Weighted.mass w P at p₀
    unfold C
    linarith only [p₀,h.nn.diff P B,small]
  have pos : 0 < Weighted.mass w (Q \ B') := by
    change scale.B ≤ Weighted.mass w Q at q₀
    linarith only [q₀,h.nn.diff Q B',small']
  obtain ⟨y,hy⟩ := nonempty_mass pos
  obtain ⟨yq,yb⟩ := mem_sdiff.mp hy
  have hi : 1 ≤ deg F w (lower Q s (s y)) y := by
    have eq : lower Q s (s y) = upper Q (score O w A false) (score O w A false y) := by
      ext
      simp [lower,upper,s,score]
    rw [eq]
    exact le_of_not_gt fun e => yb (mem_filter.mpr ⟨yq,e⟩)
  let D := A \ nbr O A y
  have d := u.diff (u.nbrs o y)
  have md : scale.D ≤ Weighted.mass w D := by
    have low := sm y (qh yq)
    unfold deg at low
    unfold D
    linarith only [low,h.nn.diff A (nbr O A y)]
  have l (b) (hb : b ∈ P) := off b (ph hb)
  have r (b) (hb : b ∈ Q) := off b (qh hb)
  have pq (a) (ha : a ∈ P) (b) (hb : b ∈ Q) : s a ≤ s b :=
    le_trans (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have lt : Light O w C D := by
    intro x hx
    obtain ⟨xp,xb⟩ := mem_sdiff.mp hx
    have lo : 1 ≤ deg F w (upper P s (s x)) x :=
      le_of_not_gt fun e => xb (mem_filter.mpr ⟨xp,e⟩)
    exact h.path f o u side p q l r pq xp yq lo hi
  have inside (a) (ha : a ∈ D) := side a (mem_sdiff.mp ha).1
  have outside (b) (hb : b ∈ C) := l b (mem_sdiff.mp hb).1
  rcases f.between o with e|e
  · subst O
    exact h.pivot f (d.mono (by decide)) (c.mono (by decide)) inside outside md mc (.inr lt)
  · subst O
    exact h.pivot f.compl (c.mono (by decide)) (d.mono (by decide)) outside
      (by rw [compl_compl]; exact inside) mc md (.inl lt)

end Blocked
end Lemmata.PerfectComm.StabGen.Sharp

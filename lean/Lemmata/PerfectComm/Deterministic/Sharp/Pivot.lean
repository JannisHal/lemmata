module

public import Lemmata.PerfectComm.Deterministic.Sharp.Obstruction

@[expose] public section

/-! The pivot is also an endpoint of both of the initial nonedges.
A sufficiently sparse cut across its neighborhood and its nonneighbors
forces a pentagon unless there is already a useful public candidate. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Sharp
open Finset Classical Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
open Lemmata.PerfectComm (Perfect digits)

variable {α : Type} [Fintype α] {G F O : SimpleGraph α} {w : α → ℝ}
  {U V X Y Z D A B H P Q : Finset α} {x y z : α} {m n i j k d : ℕ} {a b : ℝ}

def Light (F : SimpleGraph α) (w : α → ℝ) (X Y : Finset α) :=
  ∀ x ∈ X, deg F w Y x ≤ 3

def Cross (F : SimpleGraph α) (w : α → ℝ) (X Y : Finset α) :=
  Light F w X Y ∨ Light F w Y X

variable {p : CutScale}

def live (p : CutScale) (F O : SimpleGraph α) (w : α → ℝ) (X Y : Finset α) :=
  lower (X \ lower X (deg O w X) p.d) (deg F w Y) p.c

theorem Form.liveSet (p : CutScale) (u : Form G w V 24 X) (v : Form G w V 24 Y) (f : Way G F) (o : Way G O) :
    Form G w V 27 (live p F O w X Y) :=
  (u.diff (u.trim u o p.d)).trim v f p.c

omit [Fintype α] in
theorem mem_live (m : x ∈ live p F O w X Y) :
    x ∈ X ∧ p.d < deg O w X x ∧ deg F w Y x ≤ p.c := by
  obtain ⟨p,h⟩ := mem_filter.mp m
  obtain ⟨u,v⟩ := mem_sdiff.mp p
  exact ⟨u,lt_of_not_ge (fun e => v (mem_filter.mpr ⟨u,e⟩)),h⟩

namespace Blocked

variable (h : Blocked p G w V)
include h

theorem live_mass (_f : Way G F) (o : Way G O) (u : Form G w V 24 X)
    (big : p.D ≤ Weighted.mass w X) (le : Cross F w X Y) :
    1 ≤ Weighted.mass w (live p F O w X Y) := by
  let L := lower X (deg O w X) p.d
  let A := X \ L
  let Z := A.filter fun x => p.c < deg F w Y x
  have sm : Weighted.mass w L < p.A := h.few o u (by decide)
  have smallC := p.pc
  have size : Weighted.mass w Z ≤ p.D - p.A - 1 := by
    have zx := (filter_subset (fun x => p.c < deg F w Y x) A).trans (show A ⊆ X from sdiff_subset)
    rcases le with left | right
    · have eq : Z = ∅ := by
        apply eq_empty_of_forall_notMem
        intro x hx
        have hi : p.c < deg F w Y x := (mem_filter.mp hx).2
        linarith only [left x (zx hx),hi,smallC]
      simp only [eq,Weighted.mass,sum_empty]
      exact p.slack
    · have l := h.nn.cross (G:=F) (U:=Z) (V:=Y) (d:=p.c) (e:=3)
        (fun _ hx => (mem_filter.mp hx).2.le)
        (fun y hy => (h.nn.dmono F zx y).trans (right y hy))
      apply le_of_mul_le_mul_right _ p.pos
      linarith only [l,h.bound Y,p.cost]
  have sub : A ⊆ Z ∪ live p F O w X Y := by
    intro x hx
    by_cases heavy : p.c < deg F w Y x
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hx,heavy⟩))
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hx,le_of_not_gt heavy⟩))
  have sp : Weighted.mass w X ≤ Weighted.mass w A + Weighted.mass w L := h.nn.diff ..
  linarith only [h.nn.cover sub,size,sm,big,sp]

theorem pivot (f : Way G F) (u : Form G w V 24 X) (v : Form G w V 24 Y)
    (zx : ∀ a ∈ X, F.Adj z a) (zy : ∀ b ∈ Y, Fᶜ.Adj z b)
    (mx : p.D ≤ Weighted.mass w X) (my : p.D ≤ Weighted.mass w Y) (le : Cross F w X Y) : False := by
  have dis : Disjoint X Y := disjoint_left.mpr fun x hx hy => other (zy x hy) (zx x hx)
  have L := u.liveSet p v f f.compl
  have R := v.liveSet p u f f
  have sep : Disjoint (live p F Fᶜ w X Y) (live p F F w Y X) :=
    dis.mono (fun _ hx => (mem_live hx).1) (fun _ hy => (mem_live hy).1)
  obtain ⟨a,ma,b,mb,ab⟩ := h.edge f L R (h.live_mass f f.compl u mx le)
    (h.live_mass f f v my (Or.symm le)) sep (by decide) (by decide)
  obtain ⟨ax,large,small⟩ := mem_live ma
  obtain ⟨by',large',small'⟩ := mem_live mb
  let P := nbr Fᶜ X a \ nbr F X b
  let Q := nbr F Y b \ nbr F Y a
  have px : P ⊆ X := sdiff_subset.trans (nbr_sub ..)
  have qy : Q ⊆ Y := sdiff_subset.trans (nbr_sub ..)
  have mp : 1 ≤ Weighted.mass w P := by
    have t : Weighted.mass w (nbr Fᶜ X a) ≤ Weighted.mass w P + Weighted.mass w (nbr F X b) := h.nn.diff ..
    unfold deg at large small'
    linarith only [t,large,small',p.gap]
  have mq : 1 ≤ Weighted.mass w Q := by
    have t : Weighted.mass w (nbr F Y b) ≤ Weighted.mass w Q + Weighted.mass w (nbr F Y a) := h.nn.diff ..
    unfold deg at large' small
    linarith only [t,large',small,p.gap]
  obtain ⟨c,cp,d,dq,cd⟩ := h.edge f ((u.nbrs f.compl a).diff (u.nbrs f b))
    ((v.nbrs f b).diff (v.nbrs f a)) mp mq (dis.mono px qy) (by decide) (by decide)
  have bc : Fᶜ.Adj b c := (F.compl_adj b c).mpr
    ⟨fun e => disjoint_left.mp dis (px cp) (e ▸ by'),fun t => (mem_sdiff.mp cp).2 (mem_nbr.mpr ⟨px cp,t⟩)⟩
  have ad : Fᶜ.Adj a d := (F.compl_adj a d).mpr
    ⟨fun e => disjoint_left.mp dis ax (e.symm ▸ qy dq),fun t => (mem_sdiff.mp dq).2 (mem_nbr.mpr ⟨qy dq,t⟩)⟩
  exact f.no5 h.free z a b d c (zx a ax) ab (mem_nbr.mp (mem_sdiff.mp dq).1).2
    cd.symm (zx c (px cp)).symm (zy b by') ad bc (zy d (qy dq)).symm
    (mem_nbr.mp (mem_sdiff.mp cp).1).2.symm

end Blocked
end Lemmata.PerfectComm.StabGen.Sharp

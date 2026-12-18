module

public import Lemmata.PerfectComm.Deterministic.Sharp.Family

@[expose] public section

/-! Local consequences of having found neither a large sparse
set nor an anticomplete pair among the public candidates. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Sharp
open Finset Classical Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
open Lemmata.PerfectComm (Perfect digits)

variable {α : Type} [Fintype α] {G F O : SimpleGraph α} {w : α → ℝ}
  {U V X Y Z D A B H P Q : Finset α} {x y z : α} {m n i j k d : ℕ} {a b : ℝ}

def total : ℝ := 8388608

def Spot (F : SimpleGraph α) (w : α → ℝ) (X : Finset α) :=
  (420000 ≤ Weighted.mass w X ∧ Sparse F w X 1000) ∨ (7300000 ≤ Weighted.mass w X ∧ Sparse F w X 562000)

def Hole (F : SimpleGraph α) (w : α → ℝ) (X Y : Finset α) :=
  1 ≤ Weighted.mass w X ∧ 1 ≤ Weighted.mass w Y ∧ Anti F X Y

/-- Numerical data shared by the two weighted cuts. In both units the
small side of a pure pair has weight one. The two profiles trade a larger
sparse set against a larger guaranteed pure pair. -/
structure CutScale where
  W : ℝ
  A : ℝ
  d : ℝ
  c : ℝ
  B : ℝ
  D : ℝ
  big : A + 2 ≤ W
  gap : c + 1 ≤ d
  pos : 0 < c
  cost : 3 * W ≤ (D - A - 1) * c
  den : 2 < d
  tail : A * d ≤ (d - 2) * B
  pb : 0 < B
  pd : 0 < D
  pc : 3 ≤ c
  slack : 0 ≤ D - A - 1

def generatorScale : CutScale :=
  ⟨8388608,420000,1000,900,500000,454000,by norm_num,by norm_num,by norm_num,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩

def paperScale : CutScale :=
  ⟨2097152,8192,512,500,10000,32000,by norm_num,by norm_num,by norm_num,
    by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩

variable {p : CutScale}

structure Blocked (p : CutScale) (G : SimpleGraph α) (w : α → ℝ) (V : Finset α) : Prop where
  free : No5 G
  nn : NN w
  full : Weighted.mass w V = p.W
  bound : ∀ X, Weighted.mass w X ≤ p.W
  hole : ∀ {F X Y}, Way G F → Form G w V 32 X → Form G w V 32 Y → ¬ Hole F w X Y
  spot : ∀ {F X}, Way G F → Form G w V 32 X → ¬ (p.A ≤ Weighted.mass w X ∧ Sparse F w X p.d)

namespace Blocked

variable (h : Blocked p G w V)
include h

theorem meet (o : Way G F) (u : Form G w V i X) (v : Form G w V j Y)
    (ux : 1 ≤ Weighted.mass w X) (vy : 1 ≤ Weighted.mass w Y) (hi : i ≤ 32) (hj : j ≤ 32) :
    ∃ x ∈ X, ∃ y ∈ Y, x = y ∨ F.Adj x y := by
  by_contra! no
  exact h.hole o (u.mono hi) (v.mono hj)
    ⟨ux,vy,fun x hx y hy => (F.compl_adj x y).mpr (no x hx y hy)⟩

theorem edge (o : Way G F) (u : Form G w V i X) (v : Form G w V j Y)
    (ux : 1 ≤ Weighted.mass w X) (vy : 1 ≤ Weighted.mass w Y) (dis : Disjoint X Y)
    (hi : i ≤ 32) (hj : j ≤ 32) : ∃ x ∈ X, ∃ y ∈ Y, F.Adj x y := by
  obtain ⟨x,hx,y,hy,eq|xy⟩ := h.meet o u v ux vy hi hj
  · subst y
    exact False.elim (disjoint_left.mp dis hx hy)
  · exact ⟨x,hx,y,hy,xy⟩

theorem few (o : Way G F) (u : Form G w V i X) (hi : i+1 ≤ 32) :
    Weighted.mass w (lower X (deg F w X) p.d) < p.A := by
  by_contra! large
  apply h.spot o ((u.trim u o p.d).mono (by simpa using hi))
  exact ⟨large,fun x hx => (h.nn.dmono F (filter_subset ..) x).trans (mem_filter.mp hx).2⟩

theorem atom (x : α) : w x < 1 := by
  let X := Form.atom G w V x
  let S := Form.start G w V
  have sm : w x < p.A := by
    by_contra! big
    apply h.spot (Way.self G) (X.mono (by decide))
    refine ⟨by simpa [Weighted.mass] using big,?_⟩
    intro y hy
    rw [mem_singleton.mp hy]
    simp [deg,nbr,Weighted.mass,filter_singleton]
    linarith [p.den]
  by_contra! big
  have lo : 1 ≤ Weighted.mass w {x} := by simpa [Weighted.mass]
  have no {F : SimpleGraph α} (o : Way G F) : deg F w V x < 1 := by
    by_contra! many
    apply h.hole o.compl (X.mono (by decide)) ((S.nbrs o x).mono (by decide))
    refine ⟨lo,many,?_⟩
    intro y hy z hz
    simpa [mem_singleton.mp hy] using (mem_nbr.mp hz).2
  have sub : V ⊆ {x} ∪ (nbr G V x ∪ nbr Gᶜ V x) := by
    intro y hy
    by_cases xy : x = y
    · exact mem_union.mpr (.inl (mem_singleton.mpr xy.symm))
    exact mem_union.mpr (.inr (mem_union.mpr (if a : G.Adj x y then
      .inl (mem_nbr.mpr ⟨hy,a⟩) else .inr (mem_nbr.mpr ⟨hy,(G.compl_adj x y).mpr ⟨xy,a⟩⟩))))
  have few := (h.nn.cover sub).trans (add_le_add le_rfl (h.nn.join ..))
  rw [h.full,show Weighted.mass w {x} = w x by simp [Weighted.mass]] at few
  have d := no (Way.self G)
  have e := no (Way.self G).compl
  unfold deg at d e
  linarith only [d,e,few,sm,p.big]

end Blocked
end Lemmata.PerfectComm.StabGen.Sharp

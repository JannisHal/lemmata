module

public import Lemmata.PerfectComm.Deterministic.Sharp.Pivot

@[expose] public section

/-! Adjacent rows, ordered by mass, are nearly nested. We use both
neighborhood rows and their complements on the opposite side of a pivot. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Sharp
open Finset Classical Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
open Lemmata.PerfectComm (Perfect digits)

variable {α : Type} [Fintype α] {G F O : SimpleGraph α} {w : α → ℝ}
  {U V X Y Z D A B H P Q : Finset α} {x y z : α} {m n i j k d : ℕ} {a b : ℝ}

omit [Fintype α] in
theorem forbid (free : No5 F) {p q : α}
    (zp : F.Adj z p) (zq : F.Adj z q)
    (zx : Fᶜ.Adj z x) (zy : Fᶜ.Adj z y) (xy : F.Adj x y)
    (xp : F.Adj x p) (yp : ¬ F.Adj y p) (yq : F.Adj y q) (xq : ¬ F.Adj x q)
    (pq : Fᶜ.Adj p q) : False := by
  have pNe : y ≠ p := fun e => other zy (e.symm ▸ zp)
  have qNe : x ≠ q := fun e => other zx (e.symm ▸ zq)
  exact free z p x y q zp xp.symm xy yq zq.symm zx
    ((F.compl_adj y p).mpr ⟨pNe,yp⟩).symm ((F.compl_adj x q).mpr ⟨qNe,xq⟩) zy.symm pq.symm

omit [Fintype α] in
theorem row_block (free : No5 F) (o : Way F O) {p q : α}
    (side : ∀ a ∈ A, F.Adj z a) (zx : Fᶜ.Adj z x) (zy : Fᶜ.Adj z y)
    (xy : F.Adj x y) (hp : p ∈ nbr O A x \ nbr O A y) (hq : q ∈ nbr O A y \ nbr O A x)
    (pq : Fᶜ.Adj p q) : False := by
  obtain ⟨hp,no⟩ := mem_sdiff.mp hp
  obtain ⟨hq,miss⟩ := mem_sdiff.mp hq
  obtain ⟨pa,xp⟩ := mem_nbr.mp hp
  obtain ⟨qa,yq⟩ := mem_nbr.mp hq
  have yp : ¬ O.Adj y p := fun h => no (mem_nbr.mpr ⟨pa,h⟩)
  have xq : ¬ O.Adj x q := fun h => miss (mem_nbr.mpr ⟨qa,h⟩)
  rcases o with rfl|rfl
  · exact forbid free (side _ pa) (side _ qa) zx zy xy xp yp yq xq pq
  · have py := (F.compl_adj y p).not.mp yp
    have qx := (F.compl_adj x q).not.mp xq
    have py' : F.Adj y p := by_contra fun a => py ⟨fun e => other zy (e.symm ▸ side _ pa),a⟩
    have qx' : F.Adj x q := by_contra fun a => qx ⟨fun e => other zx (e.symm ▸ side _ qa),a⟩
    exact forbid free (side _ qa) (side _ pa) zx zy xy qx' (other yq) py' (other xp) pq.symm

omit [Fintype α] in
theorem mass_difference (w : α → ℝ) (X Y : Finset α) :
    Weighted.mass w (X \ Y) + Weighted.mass w Y = Weighted.mass w (Y \ X) + Weighted.mass w X := by
  unfold Weighted.mass
  rw [← sum_union (sdiff_disjoint : Disjoint (X \ Y) Y),
    ← sum_union (sdiff_disjoint : Disjoint (Y \ X) X)]
  exact sum_congr (by ext; simp; tauto) (fun _ _ => rfl)

theorem Blocked.row {p : CutScale} (h : Blocked p G w V) (f : Way G F) (o : Way G O)
    (u : Form G w V 4 A) (side : ∀ a ∈ A, F.Adj z a)
    (zx : Fᶜ.Adj z x) (zy : Fᶜ.Adj z y)
    (xy : F.Adj x y) (ord : deg O w A x ≤ deg O w A y) :
    Weighted.mass w (nbr O A x \ nbr O A y) ≤ 1 := by
  by_contra! big
  have big' : 1 ≤ Weighted.mass w (nbr O A y \ nbr O A x) := by
    unfold deg at ord
    linarith only [mass_difference w (nbr O A x) (nbr O A y),ord,big]
  have sub := u.nbrs o x
  have sub' := u.nbrs o y
  have dis : Disjoint (nbr O A x \ nbr O A y) (nbr O A y \ nbr O A x) :=
    sdiff_disjoint.mono_right sdiff_subset
  obtain ⟨p,hp,q,hq,pq⟩ := h.edge f.compl (sub.diff sub') (sub'.diff sub)
    big.le big' dis (by decide) (by decide)
  exact row_block (f.no5 h.free) (f.between o) side zx zy xy hp hq pq

omit [Fintype α] in
theorem loss_triangle (nn : NN w) (X Y Z : Finset α) :
    Weighted.mass w (X \ Z) ≤ Weighted.mass w (X \ Y) + Weighted.mass w (Y \ Z) := by
  apply nn.cover
  intro t ht
  simp only [mem_sdiff,mem_union] at *
  tauto

end Lemmata.PerfectComm.StabGen.Sharp

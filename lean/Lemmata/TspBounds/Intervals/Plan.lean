module

public import Lemmata.TspBounds.Intervals.Counting
public import Lemmata.TspBounds.Intervals.Exchange

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! Working directly with the existing paired plan. Its face bijection
partitions all rows into pairs in each color. The two hypotheses record
the color projection and the predecessor on a path. -/

namespace Intervals
open Finset
open FixedHost FixedHost.Rank FixedHost.Rank.Paired

structure Lines {J U X : Type} [DecidableEq U] {l : ℕ}
    (P : Plan J (Switch U l) X) : Prop where
  colors : ∀ i, P.color i = i.1.1
  prev : ∀ i, P.O.prev i = (i.1, Layered.prior i.2)

namespace Lines
variable {J U X : Type} [DecidableEq U] {l : ℕ}
    {P : Plan J (Switch U l) X} (L : Lines P)

def cell (c : Color) (u : U) (k : Fin l) (s : Bool) : J := P.row (((c,u),k),s)

def column (c : Color) : (U × Fin l × Bool) ≃ J where
  toFun i := cell (P := P) c i.1 i.2.1 i.2.2
  invFun j := ((P.atRow j c).1.1.2, (P.atRow j c).1.2, (P.atRow j c).2)
  left_inv := by
    rintro ⟨u,k,s⟩
    have h := P.at_row (((c,u),k),s)
    rw [L.colors] at h
    change P.atRow (cell (P := P) c u k s) c = _ at h
    dsimp only
    rw [h]
  right_inv := by
    intro j
    have hc := P.color_at j c
    rw [L.colors] at hc
    dsimp only [cell]
    refine Eq.trans (congrArg P.row ?_) (P.row_at j c)
    exact Prod.ext (Prod.ext (Prod.ext hc.symm rfl) rfl) rfl

def readings (c : Color) : (J → Bool) ≃ (U → Pairs l) where
  toFun f u k := (f (L.column c (u,k,false)), f (L.column c (u,k,true)))
  invFun x j :=
    let t := (L.column c).symm j
    if t.2.2 then (x t.1 t.2.1).2 else (x t.1 t.2.1).1
  left_inv f := by
    funext j
    obtain ⟨⟨u,k,s⟩,rfl⟩ := (L.column c).surjective j
    cases s <;> simp
  right_inv x := by funext u k; simp

variable [Fintype U] [Fintype J]

def layout : Layout J U l where
  read := L.readings
  preserve c f := by
    rw [← Equiv.prod_comp (L.column c) (fun j => wt (f j))]
    simp only [Fintype.prod_prod_type, Fintype.prod_bool, rows, rowWt, readings,
      Equiv.coe_fn_mk]
    apply prod_congr rfl
    intro u _
    apply prod_congr rfl
    intro i _
    exact mul_comm _ _

variable [DecidableEq J]

def flags (P : Plan J (Switch U l) X) (b : J → Bool) (w : Switch U l → Bool) :=
  fun j => decide (j ∈ P.G.flags b w)

omit [Fintype U] in
lemma flags_at (b : J → Bool) (w : Switch U l → Bool) (j : J) :
    flags P b w j = (b j ^^ parity univ (fun c => w (P.atRow j c).1)) := by
  simp only [flags, Cubic.mem_flags, P.parity_eq]
  cases b j <;> cases parity _ _ <;> decide

lemma flags_card (b : J → Bool) (w : Switch U l → Bool) (c : Color) :
    (P.G.flags b w).card = ∑ u, paired (L.readings c (flags P b w) u) := by
  have he : (P.G.flags b w).card = ∑ j, (flags P b w j).toNat := by
    simp [Cubic.flags, flags, card_filter, Bool.toNat]
  rw [he, ← Equiv.sum_comp (L.column c) (fun j => (flags P b w j).toNat)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, paired, hits, readings,
    Equiv.coe_fn_mk]
  exact sum_congr rfl (fun u _ => sum_congr rfl (fun i _ => add_comm _ _))

def line (w : Switch U l → Bool) (v : Color × U) : Bits l := fun k => w (v,k)

omit [Fintype J] [DecidableEq J] in
include L in
lemma broke_at (w : Switch U l → Bool) (i : Switch U l) :
    i ∈ P.O.marks w ↔ breaks (line w i.1) i.2 = true := by
  rw [Order.mem_marks, L.prev]
  simp only [breaks, line]
  cases w i <;> cases w (i.1, Layered.prior i.2) <;> decide

omit [Fintype J] [DecidableEq J] in
include L in
lemma marks_card (w : Switch U l → Bool) :
    (P.O.marks w).card = ∑ v, count (breaks (line w v)) := by
  have he : (P.O.marks w).card =
      ∑ i : Switch U l, (breaks (line w i.1) i.2).toNat := by
    simp [Bool.toNat]
    congr 1
    ext i
    rw [mem_filter]
    exact (L.broke_at w i).trans (and_iff_right (mem_univ i)).symm
  rw [he, Fintype.sum_prod_type]
  rfl

end Lines
end Intervals

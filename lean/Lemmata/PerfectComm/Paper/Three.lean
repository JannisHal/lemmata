module

public import Lemmata.PerfectComm.Paper.Paths
public import Lemmata.PerfectComm.Paper.Triple
public import Lemmata.PerfectComm.Paper.Triangle

@[expose] public section

/-! Initial degree reduction by an induced two-edge path across a triple,
or by triangle closure if there is no such path. -/
noncomputable section
namespace Lemmata.PerfectComm.Paper
open Finset Classical Lemmata.PerfectComm.Weighted
variable {α : Type} {G : SimpleGraph α} {w : α → ℝ}
  {U X Y Z A B C : Finset α} {δ β ρ t M : ℝ}

/-- Internal degree is bounded relative to the mass of the output. -/
def RelativeSpot (G : SimpleGraph α) (w : α → ℝ) (U : Finset α) (a d : ℝ) :=
  ∃ X ⊆ U, a ≤ Weighted.mass w X ∧ Sparse G w X (d * Weighted.mass w X)

namespace Reduction

private lemma rich (nn : NN w) (pd : 0 < δ)
    (no : ¬ RelativeSpot G w U t (64*δ)) (xu : X ⊆ U) (xm : 2*t ≤ Weighted.mass w X) :
    ∃ A ⊆ X, Weighted.mass w X / 2 ≤ Weighted.mass w A ∧ ∀ x ∈ A, 32*δ*Weighted.mass w X ≤ deg G w X x := by
  let D := X.filter fun x => deg G w X x ≤ 32*δ*Weighted.mass w X
  have dx : D ⊆ X := filter_subset ..
  have dm : Weighted.mass w D < Weighted.mass w X / 2 := by
    by_contra! h
    refine no ⟨D,dx.trans xu,by linarith,?_⟩
    intro x hx
    apply (nn.dmono G dx x).trans
    linarith only [(mem_filter.mp hx).2,mul_le_mul_of_nonneg_left h pd.le]
  refine ⟨X \ D,sdiff_subset,by linarith [nn.diff X D],?_⟩
  intro x hx
  obtain ⟨xx,xd⟩ := mem_sdiff.mp hx
  exact (lt_of_not_ge (fun e => xd (mem_filter.mpr ⟨xx,e⟩))).le

private lemma private_end (nn : NN w) (pd : 0 < δ)
    (xu : X ⊆ U) (xm : 2*t ≤ Weighted.mass w X)
    (xy : Cross G w δ X Y) (xz : Cross G w δ X Z)
    {x y z : α} (hy : y ∈ Y) (hz : z ∈ Z) (high : 32*δ*Weighted.mass w X ≤ deg G w X x) :
    16*δ*t ≤ Weighted.mass w (priv G U x y z) := by
  have sub : nbr G X x ⊆ priv G U x y z ∪ (nbr G X y ∪ nbr G X z) := by
    intro u hu
    obtain ⟨ux,xu'⟩ := mem_nbr.mp hu
    by_cases yu : G.Adj y u
    · exact mem_union.mpr (.inr (mem_union.mpr (.inl (mem_nbr.mpr ⟨ux,yu⟩))))
    by_cases zu : G.Adj z u
    · exact mem_union.mpr (.inr (mem_union.mpr (.inr (mem_nbr.mpr ⟨ux,zu⟩))))
    exact mem_union.mpr (.inl (mem_priv.mpr ⟨xu ux,xu',
      (G.compl_adj ..).mpr ⟨fun e => disjoint_left.mp xy.dis ux (e.symm ▸ hy),fun e => yu e.symm⟩,
      (G.compl_adj ..).mpr ⟨fun e => disjoint_left.mp xz.dis ux (e.symm ▸ hz),fun e => zu e.symm⟩⟩))
  have h : deg G w X x ≤ Weighted.mass w (priv G U x y z) + (deg G w X y + deg G w X z) :=
    (nn.cover sub).trans (add_le_add le_rfl (nn.join _ _))
  linarith only [high,h,xy.back y hy,xz.back z hz,mul_le_mul_of_nonneg_left xm pd.le]

private lemma closes (five : No5 G) (nn : NN w) (pd : 0 < δ)
    (no : ¬ Hole G w U (16*δ*t) (16*δ*t))
    (xu : X ⊆ U) (zu : Z ⊆ U) (xm : 2*t ≤ Weighted.mass w X) (zm : 2*t ≤ Weighted.mass w Z)
    (xy : Cross G w δ X Y) (xz : Cross G w δ X Z) (yz : Cross G w δ Y Z)
    {x y z : α} (hx : x ∈ X) (hy : y ∈ Y) (hz : z ∈ Z)
    (l : 32*δ*Weighted.mass w X ≤ deg G w X x) (r : 32*δ*Weighted.mass w Z ≤ deg G w Z z)
    (a : G.Adj x y) (b : G.Adj y z) : G.Adj x z := by
  by_contra h
  have gap : Gᶜ.Adj x z := (G.compl_adj ..).mpr ⟨fun e => disjoint_left.mp xz.dis hx (e.symm ▸ hz),h⟩
  refine no ⟨_,fun _ e => (mem_priv.mp e).1,_,fun _ e => (mem_priv.mp e).1,
    private_end nn pd xu xm xy xz hy hz l,private_end nn pd zu zm yz.symm xz.symm hy hx r,?_⟩
  intro u hu v hv
  obtain ⟨_,xu',uy,uz⟩ := mem_priv.mp hu
  obtain ⟨_,zv,vy,vx⟩ := mem_priv.mp hv
  exact (G.compl_adj ..).mpr ⟨fun e => other vx (e ▸ xu'.symm),
    fun uv => five u x y z v xu'.symm a b zv uv.symm uy gap vy.symm uz.symm vx⟩

private lemma from_quarter (ld : δ ≤ 1/2^16) (pt : 0 < t)
    (au : A ⊆ U) (bu : B ⊆ U) (am : t ≤ Weighted.mass w A) (bm : t ≤ Weighted.mass w B)
    (h : Quarter G w A B) : Hole G w U (16*δ*t) (16*δ*t) := by
  obtain ⟨X,xa,Y,yb,xm,ym,anti⟩ := h
  have small : 16*δ*t ≤ t/4 := by linarith [mul_le_mul_of_nonneg_right ld pt.le]
  exact ⟨X,xa.trans au,Y,yb.trans bu,by linarith,by linarith,anti⟩

lemma reduce (five : No5 G) (nn : NN w) (pd : 0 < δ) (ld : δ ≤ 1/2^16)
    (pt : 0 < t) (xu : X ⊆ U) (yu : Y ⊆ U) (zu : Z ⊆ U)
    (xm : 2*t ≤ Weighted.mass w X) (ym : 2*t ≤ Weighted.mass w Y) (zm : 2*t ≤ Weighted.mass w Z)
    (xy : Cross G w δ X Y) (xz : Cross G w δ X Z) (yz : Cross G w δ Y Z) :
    Hole G w U (16*δ*t) (16*δ*t) ∨ RelativeSpot G w U t (64*δ) := by
  by_cases cut : Hole G w U (16*δ*t) (16*δ*t)
  · exact .inl cut
  right
  by_contra no
  obtain ⟨A,ax,am,ah⟩ := rich nn pd no xu xm
  obtain ⟨B,by',bm,bh⟩ := rich nn pd no yu ym
  obtain ⟨C,cz,cm,ch⟩ := rich nn pd no zu zm
  have low (x) (hx : x ∈ A) : deg G w B x ≤ Weighted.mass w B / 8 := by
    refine ((nn.dmono G by' x).trans (xy.low x (ax hx))).trans ?_
    linarith [mul_le_mul_of_nonneg_right ld (nn.pos Y)]
  have out := triangle nn (by linarith : 0 < Weighted.mass w B) (xy.dis.mono ax by') (yz.dis.mono by' cz)
    low (fun x ha y hb z hc => closes five nn pd cut xu zu xm zm xy xz yz
      (ax ha) (by' hb) (cz hc) (ah x ha) (ch z hc))
    (fun x ha y hb z hc => closes five nn pd cut xu yu xm ym xz xy yz.symm
      (ax ha) (cz hc) (by' hb) (ah x ha) (bh y hb))
  exact cut (out.elim
    (from_quarter ld pt (ax.trans xu) (by'.trans yu) (by linarith) (by linarith))
    (from_quarter ld pt (by'.trans yu) (cz.trans zu) (by linarith) (by linarith)))

end Reduction

/-- Lemma three in its real-weighted form. A bound on individual atoms
replaces the graph order hypothesis. -/
theorem weighted_three (five : No5 G) (nn : NN w) (pu : 0 < Weighted.mass w U)
    (pd : 0 < δ) (ld : δ ≤ 1/2^16) (scale : β = δ^3 / 4) (scale' : ρ = β^3 / 4)
    (atom : ∀ x ∈ U, w x ≤ β^3 * Weighted.mass w U) :
    ∃ f, Hole (color G f) w U (16*δ*ρ*Weighted.mass w U) (16*δ*ρ*Weighted.mass w U) ∨
      RelativeSpot (color G f) w U (ρ*Weighted.mass w U) (64*δ) := by
  obtain ⟨f,X,xu,Y,yu,Z,zu,xm,ym,zm,xy,xz,yz⟩ :=
    Reduction.triple five nn pd (by linarith) scale pu atom
  have pf : No5 (color G f) := by cases f; exact five.compl; exact five
  have pt : 0 < ρ*Weighted.mass w U := by rw [scale',scale]; positivity
  refine ⟨f,?_⟩
  rw [mul_assoc (16*δ)]
  apply Reduction.reduce pf nn pd ld pt xu yu zu _ _ _ xy xz yz <;> rw [scale'] <;> linarith

/-- Lemma three, for vertex counts. Mass under counting is cardinality. -/
theorem three (five : No5 G) (size : (U.card : ℝ) = M)
    (pd : 0 < δ) (ld : δ ≤ 1/2^16) (scale : β = δ^3 / 4) (scale' : ρ = β^3 / 4)
    (large : 1 / β^3 ≤ M) :
    ∃ f, Hole (color G f) counting U (16*δ*ρ*M) (16*δ*ρ*M) ∨
      RelativeSpot (color G f) counting U (ρ*M) (64*δ) := by
  have pb : 0 < β := by rw [scale]; positivity
  have pu : 0 < M := lt_of_lt_of_le (by positivity) large
  rw [← (mass_counting U).trans size] at pu large ⊢
  apply weighted_three five counting_nn pu pd ld scale scale'
  intro _ _
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity)).mp large

end Lemmata.PerfectComm.Paper

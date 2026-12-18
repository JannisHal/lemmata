module

public import Lemmata.PerfectComm.Paper.Pentagon

@[expose] public section

/-! Three consecutive splits yield three large sets with small cross
degrees in the same graph. The bounds hold with the original weights. -/
noncomputable section
namespace Lemmata.PerfectComm.Paper.Reduction
open Finset Classical Lemmata.PerfectComm.Weighted
variable {α : Type} {G F : SimpleGraph α} {w : α → ℝ}
  {U X Y Z A B C : Finset α} {δ β s : ℝ}

private def Nested (G : SimpleGraph α) (w : α → ℝ) (U : Finset α) (δ s : ℝ) :=
  ∃ X ⊆ U, ∃ Y ⊆ U, ∃ Z ⊆ U,
    s ≤ Weighted.mass w X ∧ s ≤ Weighted.mass w Y ∧ s ≤ Weighted.mass w Z ∧
    Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z ∧
    Low G w δ X Y ∧ Low G w δ X Z ∧ Low G w δ Y Z

private lemma nested (five : No5 G) (nn : NN w)
    (pd : 0 < δ) (ld : δ ≤ 1) (scale : β = δ^3 / 4) (pu : 0 < Weighted.mass w U)
    (atom : ∀ x ∈ U, w x ≤ β^3 * Weighted.mass w U) :
    ∃ f, Nested (color G f) w U δ (β^3 * Weighted.mass w U) := by
  have pb : 0 < β := by rw [scale]; positivity
  have lb : β ≤ 1 := by linarith [pow_le_one₀ pd.le ld (n:=3)]
  have l₂ : β^2 * Weighted.mass w U ≤ β * Weighted.mass w U := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right pb.le lb) pu.le
  have l₃ : β^3 * Weighted.mass w U ≤ β^2 * Weighted.mass w U := by
    rw [pow_succ]; exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) lb) pu.le
  obtain ⟨f,A,au,B,bu,ab,am,bm,left⟩ :=
    split five nn pd ld pu (congrArg (· * Weighted.mass w U) scale)
      (fun x hx => (atom x hx).trans (l₃.trans l₂))
  have a₂ : β^2 * Weighted.mass w U ≤ β * Weighted.mass w A := by
    rw [sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left am pb.le
  have pa := (mul_pos pb pu).trans_le am
  obtain ⟨g,C,ca,D,da,cd,cm,dm,middle⟩ :=
    split five nn pd ld pa (congrArg (· * Weighted.mass w A) scale)
      (fun x hx => (atom x (au hx)).trans (l₃.trans a₂))
  have cu := ca.trans au
  have du := da.trans au
  have small := l₃.trans l₂
  by_cases fg : f = g
  · subst g
    exact ⟨f,C,cu,D,du,B,bu,l₃.trans (a₂.trans cm),l₃.trans (a₂.trans dm),small.trans bm,
      cd,ab.mono_left ca,ab.mono_left da,middle,
      fun x hx => left x (ca hx),fun x hx => left x (da hx)⟩
  have a₃ : β^3 * Weighted.mass w U ≤ β * Weighted.mass w C := by
    rw [show β^3 = β*β^2 by ring,mul_assoc]
    exact mul_le_mul_of_nonneg_left (a₂.trans cm) pb.le
  have pc := (mul_pos pb pa).trans_le cm
  obtain ⟨h,E,ec,H,hc,eh,em,hm,right⟩ :=
    split five nn pd ld pc (congrArg (· * Weighted.mass w C) scale)
      (fun x hx => (atom x (cu hx)).trans a₃)
  have cases' : h = f ∨ h = g := by cases f <;> cases g <;> cases h <;> simp_all
  rcases cases' with rfl | rfl
  · exact ⟨h,E,ec.trans cu,H,hc.trans cu,B,bu,a₃.trans em,a₃.trans hm,small.trans bm,
      eh,ab.mono_left (ec.trans ca),ab.mono_left (hc.trans ca),right,
      fun x hx => left x (ca (ec hx)),fun x hx => left x (ca (hc hx))⟩
  · exact ⟨h,E,ec.trans cu,H,hc.trans cu,D,du,a₃.trans em,a₃.trans hm,l₃.trans (a₂.trans dm),
      eh,cd.mono_left ec,cd.mono_left hc,right,
      fun x hx => middle x (ec hx),fun x hx => middle x (hc hx)⟩

private lemma prune (nn : NN w) (pd : 0 < δ) (px : 0 < Weighted.mass w X)
    (h : Low G w δ X Y) :
    ∃ D : Finset α, Weighted.mass w D ≤ Weighted.mass w Y / 4 ∧
      ∀ y ∈ Y \ D, deg G w X y ≤ 8*δ*Weighted.mass w X := by
  let D := Y.filter fun y => 8*δ*Weighted.mass w X < deg G w X y
  have dy : D ⊆ Y := filter_subset ..
  have bound := nn.cross (G:=G) (U:=D) (V:=X) (d:=8*δ*Weighted.mass w X) (e:=2*δ*Weighted.mass w Y)
    (fun _ hy => (mem_filter.mp hy).2.le)
    (fun x hx => (nn.dmono G dy x).trans (h x hx))
  refine ⟨D,?_,?_⟩
  · apply le_of_mul_le_mul_right _ (mul_pos pd px)
    linarith only [bound]
  · intro y hy
    obtain ⟨yy,yd⟩ := mem_sdiff.mp hy
    exact le_of_not_gt (fun e => yd (mem_filter.mpr ⟨yy,e⟩))

structure Cross (G : SimpleGraph α) (w : α → ℝ) (δ : ℝ) (X Y : Finset α) : Prop where
  dis : Disjoint X Y
  low : ∀ x ∈ X, deg G w Y x ≤ 12*δ*Weighted.mass w Y
  back : ∀ y ∈ Y, deg G w X y ≤ 12*δ*Weighted.mass w X

lemma Cross.symm (h : Cross G w δ X Y) : Cross G w δ Y X := ⟨h.dis.symm,h.back,h.low⟩

private lemma cross (nn : NN w) (pd : 0 < δ) (ax : A ⊆ X) (by' : B ⊆ Y)
    (am : 3*Weighted.mass w X/4 ≤ Weighted.mass w A) (bm : Weighted.mass w Y/2 ≤ Weighted.mass w B)
    (dis : Disjoint X Y) (h : Low G w δ X Y)
    (back : ∀ y ∈ B, deg G w X y ≤ 8*δ*Weighted.mass w X) : Cross G w δ A B := by
  refine ⟨dis.mono ax by',?_,?_⟩
  · intro x hx
    refine ((nn.dmono G by' x).trans (h x (ax hx))).trans ?_
    linarith only [mul_le_mul_of_nonneg_left bm pd.le,mul_nonneg pd.le (nn.pos B)]
  · intro y hy
    refine ((nn.dmono G ax y).trans (back y hy)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left am pd.le,mul_nonneg pd.le (nn.pos A)]

lemma triple (five : No5 G) (nn : NN w)
    (pd : 0 < δ) (ld : δ ≤ 1) (scale : β = δ^3 / 4) (pu : 0 < Weighted.mass w U)
    (atom : ∀ x ∈ U, w x ≤ β^3 * Weighted.mass w U) :
    ∃ f, ∃ A ⊆ U, ∃ B ⊆ U, ∃ C ⊆ U,
      β^3 * Weighted.mass w U / 2 ≤ Weighted.mass w A ∧ β^3 * Weighted.mass w U / 2 ≤ Weighted.mass w B ∧
      β^3 * Weighted.mass w U / 2 ≤ Weighted.mass w C ∧
      Cross (color G f) w δ A B ∧ Cross (color G f) w δ A C ∧ Cross (color G f) w δ B C := by
  obtain ⟨f,X,xu,Y,yu,Z,zu,xm,ym,zm,xy,xz,yz,l,m,r⟩ := nested five nn pd ld scale pu atom
  have pb : 0 < β := by rw [scale]; positivity
  have pos : 0 < β^3 * Weighted.mass w U := by positivity
  obtain ⟨D,dm,ds⟩ := prune nn pd (pos.trans_le xm) l
  obtain ⟨E,em,es⟩ := prune nn pd (pos.trans_le xm) m
  obtain ⟨H,hm,hs⟩ := prune nn pd (pos.trans_le ym) r
  let B := Y \ D
  let C := Z \ (E ∪ H)
  have by' : B ⊆ Y := sdiff_subset
  have cz : C ⊆ Z := sdiff_subset
  have bm : 3*Weighted.mass w Y/4 ≤ Weighted.mass w B := by unfold B; linarith [nn.diff Y D]
  have cm : Weighted.mass w Z/2 ≤ Weighted.mass w C := by
    unfold C; linarith [nn.diff Z (E ∪ H),nn.join E H]
  have xa : 3*Weighted.mass w X/4 ≤ Weighted.mass w X := by linarith
  refine ⟨f,X,xu,B,by'.trans yu,C,cz.trans zu,by linarith,by linarith,by linarith,
    cross nn pd le_rfl by' xa (by linarith) xy l ds,
    cross nn pd le_rfl cz xa cm xz m ?_,cross nn pd by' cz bm cm yz r ?_⟩
  · exact fun z hz => es z (mem_sdiff.mpr ⟨cz hz,fun e =>
      (mem_sdiff.mp hz).2 (mem_union.mpr (.inl e))⟩)
  · exact fun z hz => hs z (mem_sdiff.mpr ⟨cz hz,fun e =>
      (mem_sdiff.mp hz).2 (mem_union.mpr (.inr e))⟩)

end Lemmata.PerfectComm.Paper.Reduction

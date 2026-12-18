module

public import Lemmata.PerfectComm.Weighted.Alternative

@[expose] public section

/-! Initial degree reduction. If the two-color splitting procedure fails,
one can greedily embed an induced pentagon. We count mass at each step. -/
noncomputable section
namespace Lemmata.PerfectComm.Paper.Reduction
open Finset Classical Lemmata.PerfectComm.Weighted
variable {α : Type} {G F : SimpleGraph α} {w : α → ℝ} {U X Y Z : Finset α}
  {δ s : ℝ}

/-- The degree test is deliberately one-sided. -/
def Low (G : SimpleGraph α) (w : α → ℝ) (δ : ℝ) (X Y : Finset α) :=
  ∀ x ∈ X, deg G w Y x ≤ 2*δ*Weighted.mass w Y

def Split (G : SimpleGraph α) (w : α → ℝ) (U : Finset α) (δ s : ℝ) :=
  ∃ f, ∃ X ⊆ U, ∃ Y ⊆ U, Disjoint X Y ∧ s ≤ Weighted.mass w X ∧ s ≤ Weighted.mass w Y ∧
    Low (color G f) w δ X Y

structure Blocked (G : SimpleGraph α) (w : α → ℝ) (U : Finset α) (δ s : ℝ) : Prop where
  nn : NN w
  pd : 0 < δ
  ps : 0 < s
  atom : ∀ x ∈ U, w x ≤ s
  no : ¬ Split G w U δ s

private lemma Blocked.few (p : Blocked G w U δ s) (f : Bool) (yu : Y ⊆ U)
    (ym : 4*s ≤ Weighted.mass w Y) :
    Weighted.mass w (U.filter fun x => deg (color G f) w Y x < δ * Weighted.mass w Y) < s := by
  by_contra! h
  obtain ⟨A,aa,am,ah⟩ := p.nn.trim p.ps h (fun x hx => p.atom x (mem_filter.mp hx).1)
  have au := aa.trans (filter_subset ..)
  have left := p.nn.diff Y A
  refine p.no ⟨f,A,au,Y \ A,sdiff_subset.trans yu,disjoint_sdiff_self_right,am,
    by linarith [p.ps],?_⟩
  intro x hx
  refine (p.nn.dmono _ sdiff_subset x).trans ((mem_filter.mp (aa hx)).2.le.trans ?_)
  linarith only [mul_le_mul_of_nonneg_left
    (show Weighted.mass w Y ≤ 2*Weighted.mass w (Y \ A) by linarith) p.pd.le]

/-- At each step there are at most three different tests. Duplicating
a test handles the steps which require fewer than three. -/
private lemma Blocked.pick (p : Blocked G w U δ s) {T : Finset α}
    (tu : T ⊆ U) (tm : 4*s ≤ Weighted.mass w T)
    (a b c : Bool) (xu : X ⊆ U) (xm : 4*s ≤ Weighted.mass w X)
    (yu : Y ⊆ U) (ym : 4*s ≤ Weighted.mass w Y) (zu : Z ⊆ U) (zm : 4*s ≤ Weighted.mass w Z) :
    ∃ t ∈ T, δ*Weighted.mass w X ≤ deg (color G a) w X t ∧
      δ*Weighted.mass w Y ≤ deg (color G b) w Y t ∧ δ*Weighted.mass w Z ≤ deg (color G c) w Z t := by
  by_contra! h
  let A := U.filter fun t => deg (color G a) w X t < δ*Weighted.mass w X
  let B := U.filter fun t => deg (color G b) w Y t < δ*Weighted.mass w Y
  let C := U.filter fun t => deg (color G c) w Z t < δ*Weighted.mass w Z
  have sub : T ⊆ A ∪ (B ∪ C) := by
    intro t ht
    by_cases ha : δ*Weighted.mass w X ≤ deg (color G a) w X t
    · by_cases hb : δ*Weighted.mass w Y ≤ deg (color G b) w Y t
      · exact mem_union.mpr (.inr (mem_union.mpr (.inr
          (mem_filter.mpr ⟨tu ht,h t ht ha hb⟩))))
      · exact mem_union.mpr (.inr (mem_union.mpr (.inl
          (mem_filter.mpr ⟨tu ht,lt_of_not_ge hb⟩))))
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨tu ht,lt_of_not_ge ha⟩))
  have small := (p.nn.cover sub).trans (add_le_add le_rfl (p.nn.join B C))
  have am : Weighted.mass w A < s := p.few a xu xm
  have bm : Weighted.mass w B < s := p.few b yu ym
  have cm : Weighted.mass w C < s := p.few c zu zm
  linarith only [tm,small,am,bm,cm,p.ps]

lemma split (five : No5 G) (nn : NN w) (pd : 0 < δ) (ld : δ ≤ 1)
    (pu : 0 < Weighted.mass w U) (size : s = δ^3 / 4 * Weighted.mass w U)
    (atom : ∀ x ∈ U, w x ≤ s) : Split G w U δ s := by
  have ps : 0 < s := by rw [size]; positivity
  have third : δ^3 * Weighted.mass w U ≤ δ^2 * Weighted.mass w U := by
    rw [pow_succ]; exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) ld) pu.le
  have second : δ^2 * Weighted.mass w U ≤ δ * Weighted.mass w U := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right pd.le ld) pu.le
  have big : 4*s ≤ Weighted.mass w U := by linarith [mul_le_of_le_one_left pu.le ld]
  by_contra h
  have p : Blocked G w U δ s := ⟨nn,pd,ps,atom,h⟩
  obtain ⟨a,_,red,blue,_⟩ := p.pick le_rfl big true false false le_rfl big le_rfl big le_rfl big
  let R := nbr G U a
  let B := nbr Gᶜ U a
  have ru : R ⊆ U := nbr_sub ..
  have bu : B ⊆ U := nbr_sub ..
  have rm : δ * Weighted.mass w U ≤ Weighted.mass w R := red
  have bm : δ * Weighted.mass w U ≤ Weighted.mass w B := blue
  have r : 4*s ≤ Weighted.mass w R := by linarith
  have b : 4*s ≤ Weighted.mass w B := by linarith
  obtain ⟨x,xr,xy,xz,xc⟩ := p.pick ru r true false false bu b bu b ru r
  let Y := nbr G B x
  let Z := nbr Gᶜ B x
  let C := nbr Gᶜ R x
  have yu : Y ⊆ U := (nbr_sub ..).trans bu
  have zu : Z ⊆ U := (nbr_sub ..).trans bu
  have cu : C ⊆ U := (nbr_sub ..).trans ru
  have step {P Q : Finset α} (hP : δ*Weighted.mass w U ≤ Weighted.mass w P)
      (hQ : δ*Weighted.mass w P ≤ Weighted.mass w Q) : δ^2*Weighted.mass w U ≤ Weighted.mass w Q := by
    rw [sq,mul_assoc]
    exact (mul_le_mul_of_nonneg_left hP pd.le).trans hQ
  have ym := step (Q:=Y) bm xy
  have zm := step (Q:=Z) bm xz
  have cm := step (Q:=C) rm xc
  have c : 4*s ≤ Weighted.mass w C := by linarith
  obtain ⟨y,hy,yz,yc,_⟩ := p.pick yu (by linarith) true false false zu
    (by linarith) cu c cu c
  let D := nbr G Z y
  let E := nbr Gᶜ C y
  have du : D ⊆ U := (nbr_sub ..).trans zu
  have eu : E ⊆ U := (nbr_sub ..).trans cu
  have dm : δ*Weighted.mass w Z ≤ Weighted.mass w D := yz
  have em : δ*Weighted.mass w C ≤ Weighted.mass w E := yc
  have d : 4*s ≤ Weighted.mass w D := by linarith only [size,dm,mul_le_mul_of_nonneg_left zm pd.le]
  have e : 4*s ≤ Weighted.mass w E := by linarith only [size,em,mul_le_mul_of_nonneg_left cm pd.le]
  obtain ⟨z,hz,zc,_,_⟩ := p.pick du d true true true eu e eu e eu e
  have edge : δ*Weighted.mass w E ≤ deg G w E z := zc
  obtain ⟨v,hv,zv⟩ := pos_nbr ((mul_pos pd (by linarith : 0 < Weighted.mass w E)).trans_le edge)
  obtain ⟨yb,x_y⟩ := mem_nbr.mp hy
  obtain ⟨zz,y_z⟩ := mem_nbr.mp hz
  obtain ⟨zb,x_z⟩ := mem_nbr.mp zz
  obtain ⟨vc,y_v⟩ := mem_nbr.mp hv
  obtain ⟨vr,x_v⟩ := mem_nbr.mp vc
  exact five a x y z v (mem_nbr.mp xr).2 x_y y_z zv (mem_nbr.mp vr).2.symm
    (mem_nbr.mp yb).2 x_z y_v (mem_nbr.mp zb).2.symm x_v.symm

end Lemmata.PerfectComm.Paper.Reduction

module

public import Lemmata.PerfectComm.Weighted.Sparse

/-! Two sparse cuts give three classes with small cross degrees. If
there is no robust three-vertex path, every transversal two-edge path
through high internal degree vertices closes to a triangle. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm.Weighted
open Finset Classical
variable {α : Type} {G : SimpleGraph α} {w : α → ℝ}
  {U V A B C X Y Z : Finset α} {q W a s d : ℝ}

private structure Apart (G : SimpleGraph α) (w : α → ℝ) (X Y : Finset α) (d : ℝ) : Prop where
  dis : Disjoint X Y
  low : ∀ x ∈ X, deg G w Y x ≤ d
  back : ∀ y ∈ Y, deg G w X y ≤ d

private lemma Apart.symm (h : Apart G w X Y d) : Apart G w Y X d :=
  ⟨h.dis.symm,h.back,h.low⟩

private lemma Apart.sub (h : Apart G w X Y d) (nn : NN w) (ax : A ⊆ X) (by' : B ⊆ Y) :
    Apart G w A B d :=
  ⟨h.dis.mono ax by',fun x hx => (nn.dmono G by' x).trans (h.low x (ax hx)),
    fun y hy => (nn.dmono G ax y).trans (h.back y (by' hy))⟩

private lemma three (p : Scene G w U q W a) (few : ¬Robust G w U (q^5*W)) :
    ∃ A ⊆ U, ∃ B ⊆ U, ∃ C ⊆ U,
      16*a ≤ mass w A ∧ 16*a ≤ mass w B ∧ 16*a ≤ mass w C ∧
      Apart G w A B (q*W) ∧ Apart G w A C (q*W) ∧ Apart G w B C (q*W) := by
  have pw := p.pw
  have big := p.big
  obtain ⟨A,au,D,du,dis,am,dm,ad,da⟩ := path_cut p.nn (V:=U) le_rfl p.pw p.pq
    p.tiny p.size.le (b:=W/8) (by linarith) (by linarith [p.size])
    (fun x hx => (p.atom x hx).trans (by linarith))
    (p.sp.sub p.nn le_rfl (by linarith)) few
  have h : Apart G w A D (q*W) := ⟨dis,ad,da⟩
  obtain ⟨B,bd,C,cd,bc,bm,cm,bl,cl⟩ := path_cut p.nn du p.pw p.pq p.tiny
    ((p.nn.mono du).trans p.size.le) (b:=W/128) (by linarith) (by linarith)
    (fun x hx => (p.atom x (du hx)).trans (by linarith))
    (p.sp.sub p.nn du (by linarith)) few
  exact ⟨A,au,B,bd.trans du,C,cd.trans du,by linarith,by linarith,by linarith,
    h.sub p.nn le_rfl bd,h.sub p.nn le_rfl cd,⟨bc,bl,cl⟩⟩

private lemma rich (p : Scene G w U q W a) (no : ¬ Spot G w U a (5*q*W))
    (au : A ⊆ U) (am : 16*a ≤ mass w A) :
    ∃ X ⊆ A, 10*a ≤ mass w X ∧ ∀ x ∈ X, 5*q*W ≤ deg G w A x := by
  let D := A.filter (fun x => deg G w A x < 5*q*W)
  have da : D ⊆ A := filter_subset ..
  have dm : mass w D < a := by
    by_contra! large
    exact no ⟨D,da.trans au,large,fun x hx =>
      (p.nn.dmono G da x).trans (mem_filter.mp hx).2.le⟩
  refine ⟨A \ D,sdiff_subset,by linarith [p.nn.diff A D,p.pa],?_⟩
  intro x hx
  obtain ⟨xa,xd⟩ := mem_sdiff.mp hx
  exact le_of_not_gt fun h => xd (mem_filter.mpr ⟨xa,h⟩)

private lemma private_mass (p : Scene G w U q W a) (au : A ⊆ U)
    (ab : Apart G w A B (q*W)) (ac : Apart G w A C (q*W))
    {x y z : α} (yb : y ∈ B) (zc : z ∈ C) (high : 5*q*W ≤ deg G w A x) :
    q^5*W ≤ mass w (priv G U x y z) := by
  have sub : nbr G A x ⊆ priv G U x y z ∪ (nbr G A y ∪ nbr G A z) := by
    intro u hu
    obtain ⟨ua,xu⟩ := mem_nbr.mp hu
    by_cases uy : G.Adj u y
    · exact mem_union.mpr (.inr (mem_union.mpr (.inl (mem_nbr.mpr ⟨ua,uy.symm⟩))))
    by_cases uz : G.Adj u z
    · exact mem_union.mpr (.inr (mem_union.mpr (.inr (mem_nbr.mpr ⟨ua,uz.symm⟩))))
    apply mem_union.mpr
    left
    exact mem_priv.mpr ⟨au ua,xu,(G.compl_adj _ _).mpr
      ⟨fun e => disjoint_left.mp ab.dis ua (e.symm ▸ yb),uy⟩,
      (G.compl_adj _ _).mpr ⟨fun e => disjoint_left.mp ac.dis ua (e.symm ▸ zc),uz⟩⟩
  have h : deg G w A x ≤ mass w (priv G U x y z) + (deg G w A y + deg G w A z) :=
    (p.nn.cover sub).trans (add_le_add le_rfl (p.nn.join _ _))
  linarith only [h,high,ab.back y yb,ac.back z zc,mul_pos p.pq p.pw,
    mul_le_mul_of_nonneg_right (five_small p.pq p.tiny) p.pw.le]

private lemma closes (p : Scene G w U q W a) (few : ¬Robust G w U (q^5*W))
    (au : A ⊆ U) (bu : B ⊆ U) (cu : C ⊆ U)
    (ab : Apart G w A B (q*W)) (ac : Apart G w A C (q*W)) (bc : Apart G w B C (q*W))
    {x y z : α} (xa : x ∈ A) (yb : y ∈ B) (zc : z ∈ C)
    (hx : 5*q*W ≤ deg G w A x) (hz : 5*q*W ≤ deg G w C z)
    (xy : G.Adj x y) (yz : G.Adj y z) : G.Adj x z := by
  by_contra n
  have xz : Gᶜ.Adj x z := (G.compl_adj _ _).mpr
    ⟨fun e => disjoint_left.mp ac.dis xa (e.symm ▸ zc),n⟩
  exact few ⟨x,au xa,y,bu yb,z,cu zc,xy,yz,xz,
    private_mass p au ab ac yb zc hx,private_mass p cu bc.symm ac.symm yb xa hz⟩

theorem few_spot (p : Scene G w U q W a) (few : ¬Robust G w U (q^5*W)) :
    Spot G w U a (5*q*W) := by
  by_contra no
  obtain ⟨A,au,B,bu,C,cu,am,bm,cm,ab,ac,bc⟩ := three p few
  obtain ⟨X,xa,xm,xh⟩ := rich p no au am
  obtain ⟨Y,yb,ym,yh⟩ := rich p no bu bm
  obtain ⟨Z,zc,zm,zh⟩ := rich p no cu cm
  have yu := yb.trans bu
  have zu := zc.trans cu
  have xy := ab.sub p.nn xa yb
  have all := p.hit (xa.trans au) yu xy.dis (by linarith [p.small5,p.pa])
  obtain ⟨L,lx,rl,rh⟩ := shadow_trim p.nn (s:=2*a) (by linarith [p.pa])
    (by linarith [p.pa] : 2*a ≤ mass w (shadow G Y X)) xy.low
  let R := shadow G Y L
  let H := shadow G Z R
  have ry : R ⊆ Y := shadow_sub ..
  have hz : H ⊆ Z := shadow_sub ..
  have hm := p.hit (ry.trans yu) zu (bc.dis.mono (ry.trans yb) zc)
    (by dsimp [R]; linarith [p.small5,p.pa])
  have hlarge : a ≤ mass w H := by dsimp [H]; linarith [p.pa]
  have ylarge : q^5*W ≤ mass w (Y \ R) := by
    have rsmall : mass w R ≤ 3*a := by dsimp [R]; linarith [p.small]
    linarith only [p.nn.diff Y R,ym,rsmall,p.small5,p.pa]
  refine p.no ⟨H,hz.trans zu,Y \ R,sdiff_subset.trans yu,hlarge,ylarge,?_⟩
  intro z hzh t ht
  obtain ⟨ty,tn⟩ := mem_sdiff.mp ht
  obtain ⟨zz,y,yr,yz⟩ := mem_shadow.mp hzh
  obtain ⟨yy,x,xl,exy⟩ := mem_shadow.mp yr
  have xx := lx xl
  have xz := closes p few au bu cu ab ac bc (xa xx) (yb yy) (zc zz)
    (xh x xx) (zh z zz) exy yz
  apply (G.compl_adj _ _).mpr
  refine ⟨fun e => disjoint_left.mp bc.dis (yb ty) (e ▸ zc zz),?_⟩
  intro zt
  have xt := closes p few au cu bu ac ab bc.symm (xa xx) (zc zz) (yb ty)
    (xh x xx) (yh t ty) xz zt
  exact tn (mem_shadow.mpr ⟨ty,x,xl,xt⟩)

end Lemmata.PerfectComm.Weighted

module

public import Lemmata.PerfectComm.Iterated.Nine

/-! Through a core of radius two, opposite anchors admit an external
path of length at most six. The two candidate connections inside the
boundary would force some odd hole of length five, seven or nine. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm.Iterated
open Finset Classical Weighted
variable {α : Type} {G : SimpleGraph α} {D : Finset α} {a b : α}

def Hub (G : SimpleGraph α) (D : Finset α) :=
  ∃ r ∈ D, ∀ x ∈ D, x = r ∨ G.Adj r x ∨ ∃ y ∈ D, G.Adj r y ∧ G.Adj y x

/-- An edge and an open two-edge path have the same prescribed endpoints
on the boundary and miss the core. -/
structure Fork (G : SimpleGraph α) (D : Finset α) (a b : α) : Prop where
  ne : a ≠ b
  short : ∃ x y, G.Adj a x ∧ G.Adj x y ∧ G.Adj y b ∧ Gᶜ.Adj a y ∧ Gᶜ.Adj x b ∧
    (∀ d ∈ D, Gᶜ.Adj d x) ∧ (∀ d ∈ D, Gᶜ.Adj d y)
  long : ∃ u w v, G.Adj a u ∧ G.Adj u w ∧ G.Adj w v ∧ G.Adj v b ∧
    Gᶜ.Adj a w ∧ Gᶜ.Adj a v ∧ Gᶜ.Adj u v ∧ Gᶜ.Adj u b ∧ Gᶜ.Adj w b ∧
    (∀ d ∈ D, Gᶜ.Adj d u) ∧ (∀ d ∈ D, Gᶜ.Adj d w) ∧ (∀ d ∈ D, Gᶜ.Adj d v)

private lemma separated {x y z : α} (yz : G.Adj y z) (xz : Gᶜ.Adj x z)
    (no : ¬ G.Adj x y) : Gᶜ.Adj x y :=
  (G.compl_adj x y).mpr ⟨fun e => other xz (e.symm ▸ yz),no⟩

/- The six cases below first exclude each shortcut by the shorter cases.
After this the external walk is an induced path and one leg of the fork
closes the prohibited odd cycle. -/

private lemma no_link1 (h : Short G) (f : Fork G D a b)
    (p01 : G.Adj a b) : False := by
  obtain ⟨u,w,v,au,uw,wv,vb,aw,av,uv,ub,wb,du,dw,dv⟩ := f.long
  exact h.five a b v w u
    p01 vb.symm wv.symm uw.symm au.symm
    av wb.symm uv.symm aw.symm ub

private lemma no_link2 (h : Short G) (f : Fork G D a b)
    {d1 : α} (hd1 : d1 ∈ D)
    (p01 : G.Adj a d1) (p12 : G.Adj d1 b) : False := by
  have n02 : Gᶜ.Adj a b := (G.compl_adj _ _).mpr ⟨f.ne,fun e => no_link1 h f e⟩
  obtain ⟨x,y,ax,xy,yb,ay,xb,dx,dy⟩ := f.short
  exact h.five a d1 b y x
    p01 p12 yb.symm xy.symm ax.symm
    n02 (dy d1 hd1) xb.symm ay.symm (dx d1 hd1).symm

private lemma no_link3 (h : Short G) (f : Fork G D a b)
    {d1 d2 : α} (hd1 : d1 ∈ D) (hd2 : d2 ∈ D)
    (p01 : G.Adj a d1) (p12 : G.Adj d1 d2) (p23 : G.Adj d2 b) : False := by
  have n03 : Gᶜ.Adj a b := (G.compl_adj _ _).mpr ⟨f.ne,fun e => no_link1 h f e⟩
  have n02 : Gᶜ.Adj a d2 :=
    separated p23 n03 (fun e => no_link2 h f hd2 e p23)
  have n13 : Gᶜ.Adj d1 b := by
    exact (separated p01.symm n03.symm (fun e => no_link2 h f hd1 p01 e.symm)).symm
  obtain ⟨u,w,v,au,uw,wv,vb,aw,av,uv,ub,wb,du,dw,dv⟩ := f.long
  exact h.seven a d1 d2 b v w u
    p01 p12 p23 vb.symm wv.symm uw.symm au.symm
    n02 n13 (dv d2 hd2) wb.symm uv.symm aw.symm (du d1 hd1).symm
    n03 (dv d1 hd1) (dw d2 hd2) ub.symm av.symm (dw d1 hd1).symm (du d2 hd2).symm

private lemma no_link4 (h : Short G) (f : Fork G D a b)
    {d1 d2 d3 : α} (hd1 : d1 ∈ D) (hd2 : d2 ∈ D) (hd3 : d3 ∈ D)
    (p01 : G.Adj a d1) (p12 : G.Adj d1 d2) (p23 : G.Adj d2 d3)
    (p34 : G.Adj d3 b) : False := by
  have n04 : Gᶜ.Adj a b := (G.compl_adj _ _).mpr ⟨f.ne,fun e => no_link1 h f e⟩
  have n03 : Gᶜ.Adj a d3 :=
    separated p34 n04 (fun e => no_link2 h f hd3 e p34)
  have n14 : Gᶜ.Adj d1 b := by
    exact (separated p01.symm n04.symm (fun e => no_link2 h f hd1 p01 e.symm)).symm
  have n02 : Gᶜ.Adj a d2 :=
    separated p23 n03 (fun e => no_link3 h f hd2 hd3 e p23 p34)
  have n13 : Gᶜ.Adj d1 d3 :=
    separated p34 n14 (fun e => no_link3 h f hd1 hd3 p01 e p34)
  have n24 : Gᶜ.Adj d2 b := by
    exact (separated p12.symm n14.symm (fun e => no_link3 h f hd1 hd2 p01 p12 e.symm)).symm
  obtain ⟨x,y,ax,xy,yb,ay,xb,dx,dy⟩ := f.short
  exact h.seven a d1 d2 d3 b y x
    p01 p12 p23 p34 yb.symm xy.symm ax.symm
    n02 n13 n24 (dy d3 hd3) xb.symm ay.symm (dx d1 hd1).symm
    n03 n14 (dy d2 hd2) (dx d3 hd3) n04.symm (dy d1 hd1).symm (dx d2 hd2).symm

private lemma no_link5 (h : Short G) (f : Fork G D a b)
    {d1 d2 d3 d4 : α} (hd1 : d1 ∈ D) (hd2 : d2 ∈ D) (hd3 : d3 ∈ D) (hd4 : d4 ∈ D)
    (p01 : G.Adj a d1) (p12 : G.Adj d1 d2) (p23 : G.Adj d2 d3)
    (p34 : G.Adj d3 d4) (p45 : G.Adj d4 b) : False := by
  have n05 : Gᶜ.Adj a b := (G.compl_adj _ _).mpr ⟨f.ne,fun e => no_link1 h f e⟩
  have n04 : Gᶜ.Adj a d4 :=
    separated p45 n05 (fun e => no_link2 h f hd4 e p45)
  have n15 : Gᶜ.Adj d1 b := by
    exact (separated p01.symm n05.symm (fun e => no_link2 h f hd1 p01 e.symm)).symm
  have n03 : Gᶜ.Adj a d3 :=
    separated p34 n04 (fun e => no_link3 h f hd3 hd4 e p34 p45)
  have n14 : Gᶜ.Adj d1 d4 :=
    separated p45 n15 (fun e => no_link3 h f hd1 hd4 p01 e p45)
  have n25 : Gᶜ.Adj d2 b := by
    exact (separated p12.symm n15.symm (fun e => no_link3 h f hd1 hd2 p01 p12 e.symm)).symm
  have n02 : Gᶜ.Adj a d2 :=
    separated p23 n03 (fun e => no_link4 h f hd2 hd3 hd4 e p23 p34 p45)
  have n13 : Gᶜ.Adj d1 d3 :=
    separated p34 n14 (fun e => no_link4 h f hd1 hd3 hd4 p01 e p34 p45)
  have n24 : Gᶜ.Adj d2 d4 :=
    separated p45 n25 (fun e => no_link4 h f hd1 hd2 hd4 p01 p12 e p45)
  have n35 : Gᶜ.Adj d3 b := by
    exact (separated p23.symm n25.symm (fun e => no_link4 h f hd1 hd2 hd3 p01 p12 p23 e.symm)).symm
  obtain ⟨u,w,v,au,uw,wv,vb,aw,av,uv,ub,wb,du,dw,dv⟩ := f.long
  exact h.nine a d1 d2 d3 d4 b v w u
    p01 p12 p23 p34 p45 vb.symm wv.symm uw.symm au.symm
    n02 n13 n24 n35 (dv d4 hd4) wb.symm uv.symm aw.symm (du d1 hd1).symm
    n03 n14 n25 (dv d3 hd3) (dw d4 hd4) ub.symm av.symm (dw d1 hd1).symm (du d2 hd2).symm
    n04 n15 (dv d2 hd2) (dw d3 hd3) (du d4 hd4) n05.symm (dv d1 hd1).symm (dw d2 hd2).symm (du d3 hd3).symm

private lemma no_link6 (h : Short G) (f : Fork G D a b)
    {d1 d2 d3 d4 d5 : α} (hd1 : d1 ∈ D) (hd2 : d2 ∈ D) (hd3 : d3 ∈ D) (hd4 : d4 ∈ D) (hd5 : d5 ∈ D)
    (p01 : G.Adj a d1) (p12 : G.Adj d1 d2) (p23 : G.Adj d2 d3)
    (p34 : G.Adj d3 d4) (p45 : G.Adj d4 d5) (p56 : G.Adj d5 b) : False := by
  have n06 : Gᶜ.Adj a b := (G.compl_adj _ _).mpr ⟨f.ne,fun e => no_link1 h f e⟩
  have n05 : Gᶜ.Adj a d5 :=
    separated p56 n06 (fun e => no_link2 h f hd5 e p56)
  have n16 : Gᶜ.Adj d1 b := by
    exact (separated p01.symm n06.symm (fun e => no_link2 h f hd1 p01 e.symm)).symm
  have n04 : Gᶜ.Adj a d4 :=
    separated p45 n05 (fun e => no_link3 h f hd4 hd5 e p45 p56)
  have n15 : Gᶜ.Adj d1 d5 :=
    separated p56 n16 (fun e => no_link3 h f hd1 hd5 p01 e p56)
  have n26 : Gᶜ.Adj d2 b := by
    exact (separated p12.symm n16.symm (fun e => no_link3 h f hd1 hd2 p01 p12 e.symm)).symm
  have n03 : Gᶜ.Adj a d3 :=
    separated p34 n04 (fun e => no_link4 h f hd3 hd4 hd5 e p34 p45 p56)
  have n14 : Gᶜ.Adj d1 d4 :=
    separated p45 n15 (fun e => no_link4 h f hd1 hd4 hd5 p01 e p45 p56)
  have n25 : Gᶜ.Adj d2 d5 :=
    separated p56 n26 (fun e => no_link4 h f hd1 hd2 hd5 p01 p12 e p56)
  have n36 : Gᶜ.Adj d3 b := by
    exact (separated p23.symm n26.symm (fun e => no_link4 h f hd1 hd2 hd3 p01 p12 p23 e.symm)).symm
  have n02 : Gᶜ.Adj a d2 :=
    separated p23 n03 (fun e => no_link5 h f hd2 hd3 hd4 hd5 e p23 p34 p45 p56)
  have n13 : Gᶜ.Adj d1 d3 :=
    separated p34 n14 (fun e => no_link5 h f hd1 hd3 hd4 hd5 p01 e p34 p45 p56)
  have n24 : Gᶜ.Adj d2 d4 :=
    separated p45 n25 (fun e => no_link5 h f hd1 hd2 hd4 hd5 p01 p12 e p45 p56)
  have n35 : Gᶜ.Adj d3 d5 :=
    separated p56 n36 (fun e => no_link5 h f hd1 hd2 hd3 hd5 p01 p12 p23 e p56)
  have n46 : Gᶜ.Adj d4 b := by
    exact (separated p34.symm n36.symm (fun e => no_link5 h f hd1 hd2 hd3 hd4 p01 p12 p23 p34 e.symm)).symm
  obtain ⟨x,y,ax,xy,yb,ay,xb,dx,dy⟩ := f.short
  exact h.nine a d1 d2 d3 d4 d5 b y x
    p01 p12 p23 p34 p45 p56 yb.symm xy.symm ax.symm
    n02 n13 n24 n35 n46 (dy d5 hd5) xb.symm ay.symm (dx d1 hd1).symm
    n03 n14 n25 n36 (dy d4 hd4) (dx d5 hd5) n06.symm (dy d1 hd1).symm (dx d2 hd2).symm
    n04 n15 n26 (dy d3 hd3) (dx d4 hd4) n05.symm n16.symm (dy d2 hd2).symm (dx d3 hd3).symm

private lemma no_fork (h : Short G) (hub : Hub G D) (f : Fork G D a b)
    (left : ∃ s ∈ D, G.Adj a s) (right : ∃ t ∈ D, G.Adj b t) : False := by
  obtain ⟨r,hr,go⟩ := hub
  obtain ⟨s,hs,pa⟩ := left
  obtain ⟨t,ht,pb⟩ := right
  rcases go s hs with rfl | rs | ⟨l,hl,rl,ls⟩
  · rcases go t ht with rfl | st | ⟨m,hm,sm,mt⟩
    · exact no_link2 h f ht pa pb.symm
    · exact no_link3 h f hs ht pa st pb.symm
    · exact no_link4 h f hs hm ht pa sm mt pb.symm
  · rcases go t ht with rfl | rt | ⟨m,hm,rm,mt⟩
    · exact no_link3 h f hs ht pa rs.symm pb.symm
    · exact no_link4 h f hs hr ht pa rs.symm rt pb.symm
    · exact no_link5 h f hs hr hm ht pa rs.symm rm mt pb.symm
  · rcases go t ht with rfl | rt | ⟨m,hm,rm,mt⟩
    · exact no_link4 h f hs hl ht pa ls.symm rl.symm pb.symm
    · exact no_link5 h f hs hl hr ht pa ls.symm rl.symm rt pb.symm
    · exact no_link6 h f hs hl hr hm ht pa ls.symm rl.symm rm mt pb.symm

/-- The only property of the core used to group common neighborhoods. -/
def ExcludesFork (G : SimpleGraph α) (D : Finset α) :=
  ∀ {a b}, Fork G D a b → (∃ s ∈ D, G.Adj a s) → (∃ t ∈ D, G.Adj b t) → False

lemma excludes_of_hub (h : Short G) (hub : Hub G D) : ExcludesFork G D :=
  fun f left right => no_fork h hub f left right

/-- One witnessed edge between two exclusive neighborhoods forces
transversal two-edge paths between them to close. -/
theorem boundary_triangle_of_exclusion (excluded : ExcludesFork G D)
    (left : ∃ s ∈ D, G.Adj a s) (right : ∃ t ∈ D, G.Adj b t)
    {U : Finset α} (anti : Anti G D U)
    {x y u w v : α} (hx : x ∈ U) (hy : y ∈ U) (hu : u ∈ U) (hw : w ∈ U) (hv : v ∈ U)
    (ax : G.Adj a x) (xy : G.Adj x y) (by' : G.Adj b y)
    (ay : Gᶜ.Adj a y) (bx : Gᶜ.Adj b x)
    (au : G.Adj a u) (uw : G.Adj u w) (wv : G.Adj w v) (bv : G.Adj b v)
    (aw : Gᶜ.Adj a w) (av : Gᶜ.Adj a v) (bu : Gᶜ.Adj b u) (bw : Gᶜ.Adj b w) :
    G.Adj u v := by
  by_contra no
  have uv : Gᶜ.Adj u v := (G.compl_adj u v).mpr ⟨fun e => other av (e ▸ au),no⟩
  refine excluded ⟨?_,?_,?_⟩ left right
  · intro e
    exact other bx (e ▸ ax)
  · exact ⟨x,y,ax,xy,by'.symm,ay,bx.symm,
      fun d hd => anti d hd x hx,fun d hd => anti d hd y hy⟩
  · exact ⟨u,w,v,au,uw,wv,bv.symm,aw,av,uv,bu.symm,bw.symm,
      fun d hd => anti d hd u hu,fun d hd => anti d hd w hw,fun d hd => anti d hd v hv⟩

/-- One witnessed edge between two exclusive neighborhoods forces
transversal two-edge paths between them to close. -/
theorem boundary_triangle (h : Short G) (hub : Hub G D)
    (left : ∃ s ∈ D, G.Adj a s) (right : ∃ t ∈ D, G.Adj b t)
    {U : Finset α} (anti : Anti G D U)
    {x y u w v : α} (hx : x ∈ U) (hy : y ∈ U) (hu : u ∈ U) (hw : w ∈ U) (hv : v ∈ U)
    (ax : G.Adj a x) (xy : G.Adj x y) (by' : G.Adj b y)
    (ay : Gᶜ.Adj a y) (bx : Gᶜ.Adj b x)
    (au : G.Adj a u) (uw : G.Adj u w) (wv : G.Adj w v) (bv : G.Adj b v)
    (aw : Gᶜ.Adj a w) (av : Gᶜ.Adj a v) (bu : Gᶜ.Adj b u) (bw : Gᶜ.Adj b w) :
    G.Adj u v :=
  boundary_triangle_of_exclusion (excludes_of_hub h hub) left right anti hx hy hu hw hv
    ax xy by' ay bx au uw wv bv aw av bu bw

end Lemmata.PerfectComm.Iterated

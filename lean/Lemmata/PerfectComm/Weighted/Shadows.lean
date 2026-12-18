module

public import Lemmata.PerfectComm.Weighted.Sparse

/-! The two exclusive shadows of a private pair are anticomplete. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm.Weighted
open Finset Classical
variable {α : Type} {G : SimpleGraph α} {w : α → ℝ}
  {U V A B T Z : Finset α} {q W a s : ℝ}

/-- Adjacent vertices away from the path have no exclusive witnesses on
opposite sides of the path. -/
private def Shield (G : SimpleGraph α) (A B T : Finset α) : Prop :=
  ∀ r ∈ A, ∀ t ∈ B, ∀ u ∈ T, ∀ v ∈ T, G.Adj r u → G.Adj t v →
    G.Adj u v → G.Adj r v ∨ G.Adj t u

private lemma Shield.symm (h : Shield G A B T) : Shield G B A T := by
  intro t ht r hr v hv u hu tv ru vu
  exact (h r hr t ht u hu v hv ru tv vu.symm).symm

private lemma near_path (five : No5 G) (seven : No7 G) (p : Scene G w U q W a)
    (good : Robust G w U (q^5*W)) :
    ∃ A ⊆ U, ∃ B ⊆ U, ∃ T ⊆ U, q^5*W ≤ mass w A ∧ q^5*W ≤ mass w B ∧
      W - 60*a ≤ mass w T ∧ Disjoint A T ∧ Disjoint B T ∧ Shield G A B T := by
  obtain ⟨x,xu,y,yu,z,zu,xy,yz,xz,left,right⟩ := good
  let X := nbr Gᶜ U x
  let Y := nbr Gᶜ X y
  let D := nbr Gᶜ Y z
  have xs : X ⊆ U := nbr_sub ..
  have ys : Y ⊆ U := (nbr_sub ..).trans xs
  have ds : D ⊆ U := (nbr_sub ..).trans ys
  have dm : W - 60*a ≤ mass w D := by
    have a1 : mass w U ≤ mass w X + 20*a := p.loss le_rfl xu
    have a2 : mass w X ≤ mass w Y + 20*a := p.loss xs yu
    have a3 : mass w Y ≤ mass w D + 20*a := p.loss ys zu
    linarith only [a1,a2,a3,p.size]
  have avoid (v) (hv : v ∈ D) : Gᶜ.Adj x v ∧ Gᶜ.Adj y v ∧ Gᶜ.Adj z v := by
    obtain ⟨vy,zv⟩ := mem_nbr.mp hv
    obtain ⟨vx,yv⟩ := mem_nbr.mp vy
    exact ⟨(mem_nbr.mp vx).2,yv,zv⟩
  have da : Disjoint (priv G U x y z) D :=
    disjoint_left.mpr fun u ha hu => other (avoid u hu).1 (mem_priv.mp ha).2.1
  have db : Disjoint (priv G U z y x) D :=
    disjoint_left.mpr fun v hb hv => other (avoid v hv).2.2 (mem_priv.mp hb).2.1
  refine ⟨_,fun _ h => (mem_priv.mp h).1,_,fun _ h => (mem_priv.mp h).1,
    D,ds,left,right,dm,da,db,?_⟩
  intro r hr t ht u hu v hv ru tv uv
  obtain ⟨_,xr,ry,rz⟩ := mem_priv.mp hr
  obtain ⟨_,zt,ty,tx⟩ := mem_priv.mp ht
  obtain ⟨xu',yu',zu'⟩ := avoid u hu
  obtain ⟨xv,yv,zv⟩ := avoid v hv
  have ne : r ≠ t := fun he => other tx (he ▸ xr.symm)
  have rt : Gᶜ.Adj r t := (G.compl_adj _ _).mpr ⟨ne,fun e =>
    five r x y z t xr.symm xy yz zt e.symm ry xz ty.symm rz.symm tx⟩
  by_contra! h
  have rv : Gᶜ.Adj r v := (G.compl_adj _ _).mpr
    ⟨fun e => disjoint_left.mp da hr (e.symm ▸ hv),h.1⟩
  have tu : Gᶜ.Adj t u := (G.compl_adj _ _).mpr
    ⟨fun e => disjoint_left.mp db ht (e.symm ▸ hu),h.2⟩
  exact seven u r x y z t v ru.symm xr.symm xy yz zt tv uv.symm
    xu'.symm ry xz ty.symm zv tu rv.symm yu'.symm rz tx.symm yv zu' rt.symm xv.symm

/-- A small shadow on one side bounds every degree from the opposite side
into its complement. -/
private lemma guard (p : Scene G w U q W a) (au : A ⊆ U) (bu : B ⊆ U)
    (tu : T ⊆ U) (am : q^5*W ≤ mass w A) (tm : W - 60*a ≤ mass w T)
    (da : Disjoint A T) (sh : Shield G A B T) :
    ∃ J, mass w J ≤ 30*a ∧ ∀ t ∈ B, deg G w (T \ J) t ≤ q^5*W := by
  have enough : 20*a ≤ mass w (shadow G T A) := by
    linarith only [p.hit au tu da am,tm,p.big,p.pa]
  obtain ⟨P,pa,pl,ph⟩ := shadow_trim p.nn (by linarith [p.pa]) enough
    (d:=10*a) (fun r hr => (p.nn.dmono G tu r).trans ((p.sp r (au hr)).trans (by linarith [p.pa])))
  let J := shadow G T P
  have jt : J ⊆ T := shadow_sub ..
  refine ⟨J,by dsimp [J]; linarith,?_⟩
  intro t ht
  let L := J \ nbr G T t
  let R := nbr G (T \ J) t
  have lu : L ⊆ U := sdiff_subset.trans (jt.trans tu)
  have rt : R ⊆ T \ J := nbr_sub ..
  have ru : R ⊆ U := (rt.trans sdiff_subset).trans tu
  have lm : a ≤ mass w L := by
    have lim : mass w (nbr G T t) ≤ 10*a := (p.nn.dmono G tu t).trans ((p.sp t (bu ht)).trans (by linarith [p.pa]))
    dsimp only [L,J]
    linarith only [p.nn.diff (shadow G T P) (nbr G T t),lim,pl,p.pa]
  have anti : Anti G L R := by
    intro u hu v hv
    obtain ⟨uj,un⟩ := mem_sdiff.mp hu
    obtain ⟨ut,r,rp,hr⟩ := mem_shadow.mp uj
    obtain ⟨vsub,tv⟩ := mem_nbr.mp hv
    obtain ⟨vt,vn⟩ := mem_sdiff.mp vsub
    apply (G.compl_adj _ _).mpr
    refine ⟨fun e => vn (e ▸ uj),?_⟩
    intro uv
    rcases sh r (pa rp) t ht u ut v vt hr tv uv with rv | t'
    · exact vn (mem_shadow.mpr ⟨vt,r,rp,rv⟩)
    · exact un (mem_nbr.mpr ⟨ut,t'⟩)
  exact le_of_not_gt (fun h => p.no ⟨L,lu,R,ru,lm,h.le,anti⟩)

private def link (G : SimpleGraph α) (A Z : Finset α) (u : α) :=
  Z.filter (fun v => ∀ r ∈ A, G.Adj r u → G.Adj r v)

private def incoming (G : SimpleGraph α) (B Z : Finset α) (u : α) :=
  Z.filter (fun v => ∀ t ∈ B, G.Adj t v → G.Adj t u)

private lemma flow (G : SimpleGraph α) (w : α → ℝ) (B Z : Finset α) :
    ∑ u ∈ Z, w u * mass w (incoming G B Z u) =
    ∑ v ∈ Z, w v * mass w (link G B Z v) := by
  simp only [incoming,link,mass,sum_filter,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro u _
  split <;> simp [mul_comm]

private lemma link_bound (nn : NN w) (cover : ∀ u ∈ Z, ∃ r ∈ A, G.Adj r u)
    (low : ∀ x ∈ A, deg G w Z x ≤ s) :
    ∑ u ∈ Z, w u * mass w (link G A Z u) ≤ mass w Z * s := by
  apply nn.sum_upper
  intro u hu
  obtain ⟨r,ra,ru⟩ := cover u hu
  apply le_trans _ (low r ra)
  apply nn.mono
  intro v hv
  obtain ⟨vz,h⟩ := mem_filter.mp hv
  exact mem_nbr.mpr ⟨vz,h r ra ru⟩

private lemma edge_bound (nn : NN w) (zt : Z ⊆ T) (sh : Shield G A B T)
    (ca : ∀ u ∈ Z, ∃ r ∈ A, G.Adj r u) (cb : ∀ u ∈ Z, ∃ t ∈ B, G.Adj t u)
    (la : ∀ x ∈ A, deg G w Z x ≤ s) (lb : ∀ x ∈ B, deg G w Z x ≤ s) :
    ∑ u ∈ Z, w u * deg G w Z u ≤ mass w Z * s + mass w Z * s := by
  have hd (u) (hu : u ∈ Z) : deg G w Z u ≤
      mass w (link G A Z u) + mass w (incoming G B Z u) := by
    apply nn.cover
    intro v hv
    obtain ⟨vz,uv⟩ := mem_nbr.mp hv
    by_cases mem : v ∈ link G A Z u
    · exact mem_union.mpr (.inl mem)
    apply mem_union.mpr
    right
    refine mem_filter.mpr ⟨vz,?_⟩
    intro t tb tv
    by_contra ntu
    apply mem
    exact mem_filter.mpr ⟨vz,fun r ra ru =>
      (sh r ra t tb u (zt hu) v (zt vz) ru tv uv).resolve_right ntu⟩
  have bound := sum_le_sum (fun u hu => mul_le_mul_of_nonneg_left (hd u hu) (nn u))
  simp only [mul_add,sum_add_distrib,flow] at bound
  exact bound.trans (add_le_add (link_bound nn ca la) (link_bound nn cb lb))

theorem robust_spot_of_cycles (five : No5 G) (seven : No7 G) (p : Scene G w U q W a)
    (good : Robust G w U (q^5*W)) : Spot G w U a (5*q*W) := by
  obtain ⟨A,au,B,bu,T,tu,am,bm,tm,da,db,sh⟩ := near_path five seven p good
  obtain ⟨J,jm,lb⟩ := guard p au bu tu am tm da sh
  obtain ⟨K,km,la⟩ := guard p bu au tu bm tm db sh.symm
  let V := T \ (J ∪ K)
  let H := shadow G V A
  let Z := shadow G H B
  have vt : V ⊆ T := sdiff_subset
  have hv : H ⊆ V := shadow_sub ..
  have zh : Z ⊆ H := shadow_sub ..
  have zt := (zh.trans hv).trans vt
  have zu := zt.trans tu
  have vm : W - 120*a ≤ mass w V := by
    dsimp only [V]
    linarith only [jm,km,tm,p.nn.diff T (J ∪ K),p.nn.join J K]
  have hm : mass w V ≤ mass w H + a :=
    p.hit au (vt.trans tu) (da.mono_right vt) am
  have mz : mass w H ≤ mass w Z + a :=
    p.hit bu ((hv.trans vt).trans tu) (db.mono_right (hv.trans vt)) bm
  have zm : W/2 ≤ mass w Z := by linarith only [vm,hm,mz,p.big,p.pa]
  have zj : Z ⊆ T \ J := by
    intro v hv'
    exact mem_sdiff.mpr ⟨zt hv',fun h => (mem_sdiff.mp (hv (zh hv'))).2
      (mem_union.mpr (.inl h))⟩
  have zk : Z ⊆ T \ K := by
    intro v hv'
    exact mem_sdiff.mpr ⟨zt hv',fun h => (mem_sdiff.mp (hv (zh hv'))).2
      (mem_union.mpr (.inr h))⟩
  have total := edge_bound p.nn zt sh
    (fun _ hu => (mem_shadow.mp (zh hu)).2) (fun _ hu => (mem_shadow.mp hu).2)
    (fun x hx => (p.nn.dmono G zk x).trans (la x hx))
    (fun x hx => (p.nn.dmono G zj x).trans (lb x hx))
  let D := Z.filter (fun u => 5*q*W < deg G w Z u)
  have dz : D ⊆ Z := filter_subset ..
  have lower : mass w D * (5*q*W) ≤ ∑ u ∈ Z, w u * deg G w Z u :=
    (p.nn.sum_lower (U:=D) (f:=deg G w Z) (fun _ hd => (mem_filter.mp hd).2.le)).trans
      (sum_le_sum_of_subset_of_nonneg dz (fun u _ _ =>
        mul_nonneg (p.nn u) (p.nn.dpos G Z u)))
  have dm : mass w D ≤ mass w Z / 2 := by
    have pq := p.pq
    have pw := p.pw
    have h1 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (five_small pq p.tiny) pw.le) (p.nn.pos Z)
    have h2 : 0 ≤ mass w Z * q * W := mul_nonneg (mul_nonneg (p.nn.pos Z) pq.le) pw.le
    apply le_of_mul_le_mul_right _ (mul_pos pq pw)
    linarith only [lower,total,h1,h2]
  refine ⟨Z \ D,sdiff_subset.trans zu,?_,?_⟩
  · linarith only [dm,zm,p.nn.diff Z D,p.big,p.pa]
  · intro u hu
    obtain ⟨uz,ud⟩ := mem_sdiff.mp hu
    exact (p.nn.dmono G sdiff_subset u).trans
      (le_of_not_gt fun ht => ud (mem_filter.mpr ⟨uz,ht⟩))

theorem robust_spot (free : Free G) (p : Scene G w U q W a)
    (good : Robust G w U (q^5*W)) : Spot G w U a (5*q*W) :=
  robust_spot_of_cycles free.five free.seven p good

end Lemmata.PerfectComm.Weighted

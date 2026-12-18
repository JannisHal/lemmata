module

public import Lemmata.PerfectComm.Weighted.Layers

/-! Few private endpoints force a sparse cut. We only need to charge
four-position prefixes whose first vertex belongs to a small private set.
The final reservoir supplies the entire other private set. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm.Weighted
open Finset Classical
variable {α : Type} {G : SimpleGraph α} {w : α → ℝ}
  {V U : Finset α} {q W b s : ℝ}

def priv (G : SimpleGraph α) (U : Finset α) (x y z : α) :=
  (nbr G U x).filter fun a => Gᶜ.Adj a y ∧ Gᶜ.Adj a z

@[simp] lemma mem_priv {a x y z : α} :
    a ∈ priv G U x y z ↔ a ∈ U ∧ G.Adj x a ∧ Gᶜ.Adj a y ∧ Gᶜ.Adj a z := by
  simp [priv,and_assoc]

def Robust (G : SimpleGraph α) (w : α → ℝ) (U : Finset α) (s : ℝ) :=
  ∃ x ∈ U, ∃ y ∈ U, ∃ z ∈ U, G.Adj x y ∧ G.Adj y z ∧ Gᶜ.Adj x z ∧
    s ≤ mass w (priv G U x y z) ∧ s ≤ mass w (priv G U z y x)

private def avg (w : α → ℝ) (V : Finset α) (f : α → ℝ) :=
  ∑ x ∈ V, w x * f x

private lemma avg_pos (nn : NN w) {f : α → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ avg w V f := sum_nonneg (fun x _ => mul_nonneg (nn x) (h x))

private lemma avg_bound (nn : NN w) {f : α → ℝ} {d : ℝ} (h : ∀ x, f x ≤ d) :
    avg w V f ≤ mass w V * d := nn.sum_upper (fun x _ => h x)

private lemma avg_swap (w : α → ℝ) (V : Finset α) (f : α → α → ℝ) :
    avg w V (fun x => avg w V (fun y => f x y)) =
    avg w V (fun y => avg w V (fun x => f x y)) := by
  simp only [avg,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

private lemma avg_sum (w : α → ℝ) (V P : Finset α) (f : α → α → ℝ) :
    avg w V (fun x => ∑ a ∈ P, f a x) = ∑ a ∈ P, avg w V (fun x => f a x) := by
  simp only [avg,mul_sum]
  rw [sum_comm]

private def flag (G : SimpleGraph α) (w : α → ℝ) (U : Finset α)
    (s : ℝ) (a x y z : α) : ℝ :=
  if a ∈ priv G U x y z ∧ mass w (priv G U x y z) < s then 1 else 0

private lemma avg_flag (nn : NN w) (ps : 0 ≤ s) (G : SimpleGraph α) (U V : Finset α)
    (x y z : α) : avg w V (fun a => flag G w U s a x y z) ≤ s := by
  by_cases h : mass w (priv G U x y z) < s
  · have sub : (V.filter fun a => a ∈ priv G U x y z) ⊆ priv G U x y z :=
      fun _ ha => (mem_filter.mp ha).2
    apply le_trans _ (nn.mono sub |>.trans h.le)
    simp only [avg,flag,h,and_true,mul_ite,mul_one,mul_zero]
    simp only [mass,sum_filter,le_refl]
  · simpa [flag,h,avg] using ps

private lemma initial_cost (nn : NN w) (pW : 0 < W) (pq : 0 < q)
    (tiny : q ≤ (1:ℝ)/10^12) (vm : mass w V ≤ W) (G : SimpleGraph α) (U : Finset α) :
    avg w V (fun a => avg w V (fun x => avg w V (fun y =>
      avg w V (fun z => flag G w U (q^5*W) a x y z)))) ≤
    q*W*(q*W*(q*W*(W/10^6)/10^6)/10^6)/10^6 := by
  have h : avg w V (fun a => avg w V (fun x => avg w V (fun y =>
      avg w V (fun z => flag G w U (q^5*W) a x y z)))) ≤
      mass w V * (mass w V * (mass w V * (q^5*W))) := by
    rw [avg_swap]
    apply avg_bound nn
    intro x
    rw [avg_swap]
    apply avg_bound nn
    intro y
    rw [avg_swap]
    exact avg_bound nn (fun z => avg_flag nn (by positivity) G U V x y z)
  apply h.trans
  have nV := nn.pos V
  calc
    _ ≤ W * (W * (W * (q^5*W))) := by gcongr
    _ = q^2 * (q^3 * W^4) := by ring
    _ ≤ (1/10^12 : ℝ)^2 * (q^3 * W^4) := by gcongr
    _ = _ := by ring

private lemma stage_one (p : Pool G w V q W b) (U : Finset α)
    (tiny : q ≤ (1:ℝ)/10^12) (large : 8*b ≤ mass w V)
    (atom : ∀ x ∈ V, w x ≤ b/8) :
    ∃ P D R, P ⊆ V ∧ D ⊆ V ∧ R ⊆ V ∧ Disjoint D R ∧
    b ≤ mass w D ∧ 5*b ≤ mass w R ∧ Anti G P R ∧
    (∀ x ∈ D, ∃ a ∈ P, G.Adj a x) ∧
    avg w V (fun x => avg w V (fun y => avg w V
      (fun z => ∑ a ∈ P, flag G w U (q^5*W) a x y z))) ≤
      q*W*(q*W*(W/10^6)/10^6)/10^6 := by
  have pw := p.pw
  have pq := p.pq
  have pb : 0 < b := by linarith [p.big]
  obtain ⟨F,fv,fl,fh⟩ := p.nn.trim pb (by linarith : b ≤ mass w V) atom
  let cost (a : α) := avg w V (fun x => avg w V (fun y =>
    avg w V (fun z => flag G w U (q^5*W) a x y z)))
  have pos (a) : 0 ≤ cost a := by
    apply avg_pos p.nn; intro x
    apply avg_pos p.nn; intro y
    apply avg_pos p.nn; intro z
    unfold flag
    split <;> norm_num
  obtain ⟨P,D,h,saved⟩ := p.grow fv (R:=V \ F) sdiff_subset disjoint_sdiff_self_right fl
    (by linarith [p.nn.diff V F]) pos
    (by positivity : 0 < q*W*(q*W*(W/10^6)/10^6)/10^6)
    (initial_cost p.nn pw pq tiny p.total G U)
  refine ⟨P,D,(V \ F) \ D,h.source.trans fv,h.sub.trans sdiff_subset,
    sdiff_subset.trans sdiff_subset,disjoint_sdiff_self_right,h.lo,?_,h.miss,h.pred,?_⟩
  · linarith [h.hi,p.nn.diff V F,p.nn.diff (V \ F) D]
  · simpa only [avg_sum] using saved

lemma five_small (pq : 0 < q) (tiny : q ≤ (1:ℝ)/10^12) :
    q^5 ≤ q/400 := by
  have h : q^4 ≤ (1/10^12 : ℝ)^4 := by gcongr
  rw [show (5 : ℕ) = 4+1 by rfl,pow_succ]
  linarith [mul_le_mul_of_nonneg_right h pq.le]

/-- At either scale, the absence of sparse cuts forces a three-vertex
path with both private endpoint sets large. -/
theorem path_cut (nn : NN w) (vu : V ⊆ U) (pw : 0 < W) (pq : 0 < q)
    (tiny : q ≤ (1:ℝ)/10^12) (vm : mass w V ≤ W)
    (big : W ≤ 200*b) (large : 8*b ≤ mass w V)
    (atom : ∀ x ∈ V, w x ≤ b/8) (sp : Sparse G w V (b/8))
    (few : ¬Robust G w U (q^5*W)) :
    Thin G w V (b/2) (q*W) := by
  by_contra h
  have p : Pool G w V q W b := ⟨nn,pw,pq,big,vm,sp,h⟩
  have pb : 0 < b := by linarith
  obtain ⟨P,D,R,pv,dv,rv,dis,dm,rm,miss,pred,start⟩ := stage_one p U tiny large atom
  let f := flag G w U (q^5*W)
  let g (x y z : α) := ∑ a ∈ P, f a x y z
  have fp (a x y z) : 0 ≤ f a x y z := by unfold f flag; split <;> norm_num
  have gp (x y z) : 0 ≤ g x y z := sum_nonneg (fun a _ => fp a x y z)
  let c₂ (x : α) := avg w V (fun y => avg w V (fun z => g x y z))
  have cp₂ (x) : 0 ≤ c₂ x := avg_pos nn (fun y => avg_pos nn (gp x y))
  obtain ⟨Q,E,layer₂,cost₂⟩ := p.grow dv rv dis dm (by linarith) cp₂
    (by positivity : 0 < q*W*(W/10^6)/10^6) start
  let j (y z : α) := ∑ x ∈ Q, g x y z
  have jp (y z) : 0 ≤ j y z := sum_nonneg (fun x _ => gp x y z)
  let c₃ (y : α) := avg w V (fun z => j y z)
  have cp₃ (y) : 0 ≤ c₃ y := avg_pos nn (jp y)
  have budget₃ : avg w V c₃ ≤ q*W*(W/10^6)/10^6 := by
    simpa only [c₃,j,avg_sum,c₂] using cost₂
  have ev := layer₂.sub.trans rv
  have r₂ : R \ E ⊆ V := sdiff_subset.trans rv
  have r₂m : 3*b ≤ mass w (R \ E) := by linarith [layer₂.hi,nn.diff R E]
  obtain ⟨T,F,layer₃,cost₃⟩ := p.grow ev r₂ disjoint_sdiff_self_right layer₂.lo
    (by linarith) cp₃ (by positivity : 0 < W/10^6) budget₃
  let c₄ (z : α) := ∑ y ∈ T, j y z
  have cp₄ (z) : 0 ≤ c₄ z := sum_nonneg (fun y _ => jp y z)
  have budget₄ : avg w V c₄ ≤ q*W*(1/q)/10^6 := by
    rw [show q*W*(1/q)/10^6 = W/10^6 by field_simp]
    simpa only [c₄,avg_sum,c₃] using cost₃
  have fv := layer₃.sub.trans r₂
  have r₃ : (R \ E) \ F ⊆ V := sdiff_subset.trans r₂
  obtain ⟨z,zf,zdeg,hz⟩ := p.cheap fv r₃ disjoint_sdiff_self_right layer₃.lo
    (by linarith [layer₃.hi,nn.diff (R \ E) F]) cp₄ (by positivity : 0 < 1/q) budget₄
  obtain ⟨y,yt,yz⟩ := layer₃.pred z zf
  have ye := layer₃.source yt
  obtain ⟨x,xq,xy⟩ := layer₂.pred y ye
  have xd := layer₂.source xq
  obtain ⟨a,ap,ax⟩ := pred x xd
  have xz := layer₂.miss x xq z (layer₃.sub zf)
  have aleft : a ∈ priv G U x y z :=
    mem_priv.mpr ⟨vu (pv ap),ax.symm,miss a ap y (layer₂.sub ye),
      miss a ap z (mem_sdiff.mp (layer₃.sub zf)).1⟩
  have right : q^5*W ≤ mass w (priv G U z y x) := by
    have t := mul_le_mul_of_nonneg_right (five_small pq tiny) pw.le
    apply le_trans ((show q^5*W ≤ q*W/400 by linarith only [t]).trans zdeg)
    apply nn.mono
    intro u hu
    obtain ⟨ur,zu⟩ := mem_nbr.mp hu
    exact mem_priv.mpr ⟨vu (r₃ ur),zu,(layer₃.miss y yt u ur).symm,
      (layer₂.miss x xq u (mem_sdiff.mp ur).1).symm⟩
  have small : mass w (priv G U x y z) < q^5*W :=
    lt_of_not_ge fun hl => few ⟨x,vu (dv xd),y,vu (ev ye),z,vu (fv zf),xy,yz,xz,hl,right⟩
  have one : f a x y z = 1 := by simp only [f,flag,ite_eq_left (And.intro aleft small)]
  have le₁ : f a x y z ≤ g x y z :=
    single_le_sum (f:=fun v => f v x y z) (fun v _ => fp v x y z) ap
  have le₂ : g x y z ≤ j y z :=
    single_le_sum (f:=fun v => g v y z) (fun v _ => gp v y z) xq
  have le₃ : j y z ≤ c₄ z :=
    single_le_sum (f:=fun v => j v z) (fun v _ => jp v z) yt
  rw [show q*(1/q)/400 = (1:ℝ)/400 by field_simp] at hz
  linarith only [one,le₁,le₂,le₃,hz]

end Lemmata.PerfectComm.Weighted

module

public import Lemmata.PerfectComm.Weighted.Alternative

@[expose] public section

/-! The two path lemmas of Appendix B. An ordered tuple is retained
precisely when each of its first four entries belongs to the corresponding
set of chosen predecessors. -/
noncomputable section
namespace Lemmata.PerfectComm.Paper
open Finset Classical Lemmata.PerfectComm.Weighted
variable {α : Type} {G : SimpleGraph α} {V F R : Finset α} {M q b z : ℝ}

def counting (_ : α) : ℝ := 1

lemma counting_nn : NN (counting (α:=α)) := fun _ => zero_le_one

lemma mass_counting (V : Finset α) : Weighted.mass counting V = V.card := by
  simp [Weighted.mass,counting]

/-- Every pair of positions is tested. Using the simple complement on
nonconsecutive positions also enforces that all five entries are distinct. -/
def paths₅ (G : SimpleGraph α) (V : Finset α) : Finset (α × α × α × α × α) :=
  (V ×ˢ V ×ˢ V ×ˢ V ×ˢ V).filter fun (a,x,y,z,c) =>
    G.Adj a x ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z c ∧
    Gᶜ.Adj a y ∧ Gᶜ.Adj a z ∧ Gᶜ.Adj a c ∧
    Gᶜ.Adj x z ∧ Gᶜ.Adj x c ∧ Gᶜ.Adj y c

private lemma advance {ι : Type} (p : Pool G counting V q M b)
    (fv : F ⊆ V) (rv : R ⊆ V) (dis : Disjoint F R)
    (fm : b ≤ Weighted.mass counting F) (rm : 2*b ≤ Weighted.mass counting R)
    (P : Finset ι) (pos : ι → α) (pz : 0 < z)
    (budget : (P.card : ℝ) ≤ q*b/10*z) :
    ∃ S D, Layer G counting F R S D b ∧
      ((P.filter (fun t => pos t ∈ S)).card : ℝ) ≤ z := by
  let cost (x : α) := ((P.filter fun t => pos t = x).card : ℝ)
  have eq (S : Finset α) :
      ∑ x ∈ S, cost x = ((P.filter (fun t => pos t ∈ S)).card : ℝ) := by
    unfold cost
    exact_mod_cast sum_card_fiberwise_eq_card_filter P S pos
  have bound : ∑ x ∈ V, counting x * cost x ≤ q*b*z/10 := by
    simp only [counting,one_mul,eq]
    apply le_trans (Nat.cast_le.mpr (card_filter_le ..) : _ ≤ (P.card : ℝ))
    linarith only [budget]
  obtain ⟨S,D,h,c⟩ := p.grow_sharp fv rv dis fm rm
    (cost:=cost) (fun _ => Nat.cast_nonneg _) pz bound
  exact ⟨S,D,h,(eq S).symm.le.trans c⟩

private lemma layers (p : Pool G counting V q M b)
    (size : 8*b = Weighted.mass counting V) (large : 8 ≤ b) :
    (9*b/10)*(q*b/10)^4 ≤ ((paths₅ G V).card : ℝ) := by
  have pq := p.pq
  have pb : 0 < b := by linarith
  let k := q*b/10
  have pk : 0 < k := by unfold k; positivity
  let l := 9*b/10
  have pl : 0 < l := by unfold l; positivity
  by_contra! h
  obtain ⟨F,fv,fl,fh⟩ := counting_nn.trim pb (by linarith : b ≤ Weighted.mass counting V)
    (b:=b/8) (fun _ _ => by unfold counting; linarith)
  let R := V \ F
  have rv : R ⊆ V := sdiff_subset
  have rm : 6*b ≤ Weighted.mass counting R := by
    unfold R
    linarith [p.nn.diff V F]
  let P := paths₅ G V
  have start : (P.card : ℝ) ≤ k*(l*k^3) := by
    convert h.le using 1
    unfold k l; ring
  obtain ⟨S,D,u,c⟩ := advance p fv rv disjoint_sdiff_self_right fl (by linarith)
    P Prod.fst (by positivity : 0 < l*k^3) start
  let P₁ := P.filter (fun t => t.1 ∈ S)
  let R₁ := R \ D
  have v₁ : R₁ ⊆ V := sdiff_subset.trans rv
  have m₁ : 4*b ≤ Weighted.mass counting R₁ := by
    unfold R₁; linarith [u.hi,p.nn.diff R D]
  obtain ⟨T,E,v,d⟩ := advance p (u.sub.trans rv) v₁ disjoint_sdiff_self_right u.lo
    (by linarith) P₁ (fun t => t.2.1) (by positivity : 0 < l*k^2) (by
      change (P₁.card : ℝ) ≤ k*(l*k^2)
      convert c using 1
      ring)
  let P₂ := P₁.filter (fun t => t.2.1 ∈ T)
  let R₂ := R₁ \ E
  have v₂ : R₂ ⊆ V := sdiff_subset.trans v₁
  have m₂ : 5*b/2 ≤ Weighted.mass counting R₂ := by
    unfold R₂; linarith [v.hi,p.nn.diff R₁ E]
  obtain ⟨U,H,w,e⟩ := advance p (v.sub.trans v₁) v₂ disjoint_sdiff_self_right v.lo
    (by linarith) P₂ (fun t => t.2.2.1) (by positivity : 0 < l*k) (by
      change (P₂.card : ℝ) ≤ k*(l*k)
      convert d using 1
      ring)
  let P₃ := P₂.filter (fun t => t.2.2.1 ∈ U)
  let R₃ := R₂ \ H
  have v₃ : R₃ ⊆ V := sdiff_subset.trans v₂
  have m₃ : 2*b ≤ Weighted.mass counting R₃ := by
    unfold R₃
    have r₁ := p.nn.diff R D
    have r₂ := p.nn.diff R₁ E
    have r₃ := p.nn.diff R₂ H
    change Weighted.mass counting R ≤ Weighted.mass counting R₁ + _ at r₁
    change Weighted.mass counting R₁ ≤ Weighted.mass counting R₂ + _ at r₂
    linarith [u.hi,v.hi,w.hi]
  obtain ⟨J,L,s,f⟩ := advance p (w.sub.trans v₂) v₃ disjoint_sdiff_self_right w.lo m₃
    P₃ (fun t => t.2.2.2.1) pl (by
      change (P₃.card : ℝ) ≤ k*l
      rw [mul_comm]; exact e)
  let P₄ := P₃.filter (fun t => t.2.2.2.1 ∈ J)
  have endpts : L ⊆ P₄.image (fun t => t.2.2.2.2) := by
    intro i hi
    obtain ⟨z,zj,zi⟩ := s.pred i hi
    obtain ⟨y,yu,yz⟩ := w.pred z (s.source zj)
    obtain ⟨x,xt,xy⟩ := v.pred y (w.source yu)
    obtain ⟨a,as',ax⟩ := u.pred x (v.source xt)
    have ir := s.sub hi
    have ir₂ : i ∈ R₂ := sdiff_subset ir
    have ir₁ : i ∈ R₁ := sdiff_subset ir₂
    have zr := w.sub (s.source zj)
    have zr₁ : z ∈ R₁ := sdiff_subset zr
    have yr := v.sub (w.source yu)
    have path : (a,x,y,z,i) ∈ P := by
      apply mem_filter.mpr
      refine ⟨?_,ax,xy,yz,zi,u.miss a as' y yr,
        u.miss a as' z zr₁,u.miss a as' i ir₁,
        v.miss x xt z zr,v.miss x xt i ir₂,w.miss y yu i ir⟩
      simp only [mem_product]
      exact ⟨fv (u.source as'),rv (u.sub (v.source xt)),v₁ yr,v₂ zr,v₃ ir⟩
    exact mem_image.mpr ⟨(a,x,y,z,i),mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨path,as'⟩,xt⟩,yu⟩,zj⟩,rfl⟩
  have fin : (L.card : ℝ) ≤ (P₄.card : ℝ) :=
    Nat.cast_le.mpr ((card_le_card endpts).trans card_image_le)
  have lo := s.lo
  rw [mass_counting] at lo
  change (P₄.card : ℝ) ≤ 9*b/10 at f
  linarith only [lo,fin,f,pb]

/-- Lemma paths. The actual lower bound furnished by the proof is
0.9 (M / 8) (q M / 80)⁴. -/
theorem paths (size : (V.card : ℝ) = M) (large : 1000 ≤ M)
    (sp : Sparse G counting V (M/64)) (pq : 0 < q) (_lt : q < 1) :
    Thin G counting V (M/16) (q*M) ∨
    (1/10^9 : ℝ)*q^4*M^5 ≤ ((paths₅ G V).card : ℝ) := by
  have pw : 0 < M := by linarith
  by_cases cut : Thin G counting V (M/16) (q*M)
  · exact .inl cut
  have vm := (mass_counting V).trans size
  have pool : Pool G counting V q M (M/8) := ⟨counting_nn,pw,pq,by linarith,vm.le,
    sp.sub counting_nn le_rfl (by linarith),by rwa [show M/8/2=M/16 by ring]⟩
  right
  apply le_trans _ (layers pool (by linarith) (by linarith))
  linarith only [show 0 ≤ q^4*M^5 by positivity]

/-- Lemma sparse, with counting measure. The weighted statement used to
pass to arbitrary probability measures is sparse_case_sharp. -/
theorem sparse (size : (V.card : ℝ) = M) (large : (2:ℝ)^16 ≤ M)
    (sp : Sparse G counting V (M/1024)) (five : No5 G) (seven : No7 G)
    (pq : 0 < q) (tiny : q ≤ (1:ℝ)/2^180) :
    Hole G counting V (M/2^12) (q^5*M) ∨ Spot G counting V (M/2^12) (5*q*M) := by
  have vm := (mass_counting V).trans size
  rw [← vm] at large sp ⊢
  rw [show (2:ℝ)^12 = 4096 by norm_num]
  exact sparse_case_sharp five seven counting_nn (by linarith) pq
    (tiny.trans (by norm_num)) sp

end Lemmata.PerfectComm.Paper

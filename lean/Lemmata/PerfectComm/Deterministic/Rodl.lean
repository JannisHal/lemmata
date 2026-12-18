module

public import Lemmata.PerfectComm.Deterministic.Pairs

@[expose] public section

/-! A deterministic fixed-depth search for a sparse induced subgraph.
At each node first select one valid pair from a polynomial sized pool.
The two recursive calls and their unions have depth independent of n. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Weak
open Finset Classical Lemmata.PerfectComm.Weighted

variable {α : Type} [Labels α] {G H : SimpleGraph α} {w : α → ℝ}
  {U X Y : Finset α} {k s : ℝ} {i j n : ℕ} {L : Finset (Finset α)}

def crossOK (G : SimpleGraph α) (w : α → ℝ) (s : ℝ) (X Y : Finset α) :=
  (∀ x ∈ X, deg G w Y x ≤ s) ∧ (∀ y ∈ Y, deg G w X y ≤ s)

def Valid (G : SimpleGraph α) (w : α → ℝ) (U : Finset α) (k s : ℝ) (X Y : Finset α) :=
  X ⊆ U ∧ Y ⊆ U ∧ Disjoint X Y ∧ k*s ≤ Weighted.mass w X ∧ k*s ≤ Weighted.mass w Y ∧
  (crossOK G w s X Y ∨ crossOK Gᶜ w s X Y)

def splitPool (G : SimpleGraph α) (w : α → ℝ) (U : Finset α) (k s : ℝ) :=
  let L := pool G w U k s
  ((L ×ˢ L).filter fun t => Valid G w U k s t.1 t.2).image toLex

def splitPair (G : SimpleGraph α) (w : α → ℝ) (U : Finset α) (k s : ℝ) :=
  let B := splitPool G w U k s
  if e : B.Nonempty then ofLex (least B e) else (∅,∅)

theorem split_ok (h : No5 G) (nn : NN w) (atom : ∀ x ∈ U, w x ≤ s) (ps : 0 < s)
    (hk : 1 ≤ k) (hu : tower k * s ≤ Weighted.mass w U) :
    let P := splitPair G w U k s
    Valid G w U k s P.1 P.2 := by
  have ne : (splitPool G w U k s).Nonempty := by
    rcases pair_step h nn atom ps hk hu with a | b
    · obtain ⟨X,xl,xu,Y,yl,yu,dis,xm,ym,e⟩ := a
      exact ⟨_,mem_image.mpr ⟨(X,Y),mem_filter.mpr ⟨mem_product.mpr ⟨xl,yl⟩,
        xu,yu,dis,xm,ym,Or.inl e⟩,rfl⟩⟩
    · obtain ⟨X,xl,xu,Y,yl,yu,dis,xm,ym,e⟩ := b
      exact ⟨_,mem_image.mpr ⟨(X,Y),mem_filter.mpr ⟨mem_product.mpr ⟨xl,yl⟩,
        xu,yu,dis,xm,ym,Or.inr e⟩,rfl⟩⟩
  obtain ⟨t,mem,eq⟩ := mem_image.mp (least_mem _ ne)
  simp only [splitPair,dite_eq_left ne,← eq,ofLex_toLex]
  exact (mem_filter.mp mem).2

def ratio : ℕ → ℝ
  | 0 => 1
  | n+1 => tower (ratio n)

theorem ratio_ge (n : ℕ) : 1 ≤ ratio n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have step {t : ℝ} (ht : 1 ≤ t) : 1 ≤ scale (ratio n) t := by linarith [scale_lb ih ht]
    exact step (step (step (step le_rfl)))

def combine (A B : Finset (Finset α)) :=
  A ∪ B ∪ (A ×ˢ B).image (fun t => t.1 ∪ t.2)

def family (G : SimpleGraph α) (w : α → ℝ) (s : ℝ) : ℕ → Finset α → Finset (Finset α)
  | 0,U => {trim w s U}
  | n+1,U =>
    let P := splitPair G w U (ratio n) s
    insert (trim w s U) (combine (family G w s n P.1) (family G w s n P.2))

def Good (G : SimpleGraph α) (w : α → ℝ) (U : Finset α) (s : ℝ) (i : ℕ)
    (L : Finset (Finset α)) :=
  ∃ X ∈ L, X ⊆ U ∧ 2^i*s ≤ Weighted.mass w X ∧ Sparse G w X ((i+2 : ℝ)*s)

omit [Labels α] in
theorem Good.lift {J : Finset (Finset α)} (h : Good G w X s i L)
    (xu : X ⊆ U) (inc : L ⊆ J) : Good G w U s i J := by
  obtain ⟨A,al,ax,ha⟩ := h
  exact ⟨A,inc al,ax.trans xu,ha⟩

theorem base (H : SimpleGraph α) (nn : NN w) (ps : 0 < s)
    (atom : ∀ x ∈ U, w x ≤ s) (h : ratio n * s ≤ Weighted.mass w U)
    (G : SimpleGraph α) : Good H w U s 0 (family G w s n U) := by
  have use := (mul_le_mul_of_nonneg_right (ratio_ge n) ps.le).trans h
  obtain ⟨xu,xl,xh⟩ := trim_ok ps (by simpa using use : s ≤ Weighted.mass w U) atom
  refine ⟨trim w s U,?_,xu,by simpa using xl,fun x _ => (nn.dle H _ x).trans
    (by push_cast; linarith only [xh])⟩
  cases n
  · exact mem_singleton_self _
  · exact mem_insert_self ..

omit [Labels α] in
theorem join {A B : Finset (Finset α)} (nn : NN w) (pairs : crossOK G w s X Y)
    (dis : Disjoint X Y) (xu : X ⊆ U) (yu : Y ⊆ U) (sub : combine A B ⊆ L)
    (left : Good G w X s i A ∨ Good H w X s j A)
    (right : Good G w Y s i B ∨ Good H w Y s j B) :
    Good G w U s (i+1) L ∨ Good H w U s j L := by
  rcases left with ⟨P,pa,px,pl,ph⟩ | b
  · rcases right with ⟨Q,qb,qy,ql,qh⟩ | b
    · left
      refine ⟨P ∪ Q,sub (mem_union.mpr (.inr (mem_image.mpr ⟨(P,Q),
        mem_product.mpr ⟨pa,qb⟩,rfl⟩))),union_subset (px.trans xu) (qy.trans yu),?_,?_⟩
      · have plus : Weighted.mass w (P ∪ Q) = Weighted.mass w P + Weighted.mass w Q := sum_union (dis.mono px qy)
        rw [plus,pow_succ]
        linarith
      · intro x hx
        apply (nn.djoin G P Q x).trans
        push_cast
        rcases mem_union.mp hx with ha | hd
        · linarith [ph x ha,(nn.dmono G qy x).trans (pairs.1 x (px ha))]
        · linarith [qh x hd,(nn.dmono G px x).trans (pairs.2 x (qy hd))]
    · exact .inr (b.lift yu ((subset_union_right.trans subset_union_left).trans sub))
  · exact .inr (b.lift xu ((subset_union_left.trans subset_union_left).trans sub))

theorem search (h : No5 G) (nn : NN w) (ps : 0 < s)
    (atom : ∀ x ∈ U, w x ≤ s) (big : ratio n * s ≤ Weighted.mass w U) (hn : i+j ≤ n) :
    Good G w U s i (family G w s n U) ∨ Good Gᶜ w U s j (family G w s n U) := by
  induction n generalizing U i j with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    exact .inl (base _ nn ps atom big _)
  | succ n ih =>
    cases i with
    | zero => exact .inl (base _ nn ps atom big _)
    | succ i =>
      cases j with
      | zero => exact .inr (base _ nn ps atom big _)
      | succ j =>
        let P := splitPair G w U (ratio n) s
        obtain ⟨xu,yu,dis,xm,ym,both⟩ := split_ok h nn atom ps (ratio_ge n) big
        have sub : combine (family G w s n P.1) (family G w s n P.2) ⊆
            family G w s (n+1) U := subset_insert ..
        rcases both with cross | cross
        · exact join nn cross dis xu yu sub
            (ih (fun x hx => atom x (xu hx)) xm (by omega))
            (ih (fun y hy => atom y (yu hy)) ym (by omega))
        · exact (join nn cross dis xu yu sub
            (ih (fun x hx => atom x (xu hx)) xm (by omega)).symm
            (ih (fun y hy => atom y (yu hy)) ym (by omega)).symm).symm

/-- A fixed absolute fraction. Its recursive definition uses only
positive integer arithmetic. -/
def fraction (d : ℕ) := 1 / ratio (d+d)

theorem positive (d : ℕ) : 0 < fraction d := by
  unfold fraction
  exact one_div_pos.mpr (lt_of_lt_of_le zero_lt_one (ratio_ge _))

theorem le_one (d : ℕ) : fraction d ≤ 1 :=
  (one_div_le_one_div_of_le zero_lt_one (ratio_ge _)).trans (by norm_num)

def candidates (G : SimpleGraph α) (w : α → ℝ) (U : Finset α) (d : ℕ) :=
  (U.image fun x => ({x} : Finset α)) ∪ family G w (fraction d * Weighted.mass w U) (d+d) U

def OK (G : SimpleGraph α) (w : α → ℝ) (U : Finset α) (d : ℕ) (V : Finset α) :=
  V ⊆ U ∧ fraction d * Weighted.mass w U ≤ Weighted.mass w V ∧
  (Sparse G w V (Weighted.mass w V / 256) ∨ Sparse Gᶜ w V (Weighted.mass w V / 256))

def pick (G : SimpleGraph α) (w : α → ℝ) (U : Finset α) (d : ℕ) :=
  let L := (candidates G w U d).filter (OK G w U d)
  if e : L.Nonempty then least L e else ∅

theorem pick_ok (h : No5 G) (nn : NN w) (pu : 0 < Weighted.mass w U)
    {d : ℕ} (depth : ((d:ℝ)+2)*256 ≤ 2^d) :
    OK G w U d (pick G w U d) := by
  suffices hh : ((candidates G w U d).filter (OK G w U d)).Nonempty by
    simp only [pick,dite_eq_left hh]
    exact (mem_filter.mp (least_mem _ hh)).2
  let s := fraction d * Weighted.mass w U
  have ps : 0 < s := mul_pos (positive d) pu
  by_cases atom : ∀ x ∈ U, w x ≤ s
  · have use {F : SimpleGraph α} (hs : Good F w U s d (family G w s (d+d) U)) :
        ∃ V ∈ candidates G w U d, V ⊆ U ∧ s ≤ Weighted.mass w V ∧ Sparse F w V (Weighted.mass w V / 256) := by
      obtain ⟨V,mem,vu,vl,vh⟩ := hs
      refine ⟨V,mem_union.mpr (.inr mem),vu,?_,vh.sub nn le_rfl ?_⟩
      · exact (le_mul_of_one_le_left ps.le (one_le_pow₀ (by norm_num))).trans vl
      · linarith only [mul_le_mul_of_nonneg_right depth ps.le,vl]
    have pr := lt_of_lt_of_le zero_lt_one (ratio_ge (d+d))
    have big : ratio (d+d) * s ≤ Weighted.mass w U := le_of_eq (by unfold s fraction; field_simp)
    rcases search h nn ps atom big (le_refl (d+d)) with red | blue
    · obtain ⟨V,mem,vu,vl,vh⟩ := use red
      exact ⟨V,mem_filter.mpr ⟨mem,vu,vl,.inl vh⟩⟩
    · obtain ⟨V,mem,vu,vl,vh⟩ := use blue
      exact ⟨V,mem_filter.mpr ⟨mem,vu,vl,.inr vh⟩⟩
  · push Not at atom
    obtain ⟨x,hx,gt⟩ := atom
    refine ⟨{x},mem_filter.mpr ⟨mem_union.mpr (.inl (mem_image_of_mem _ hx)),
      singleton_subset_iff.mpr hx,by simpa [Weighted.mass,s] using gt.le,.inl ?_⟩⟩
    intro y hy
    have eq := mem_singleton.mp hy
    subst y
    have empty : nbr G {x} x = ∅ := by ext y; simp; rintro rfl; exact G.irrefl
    rw [deg,empty]
    simp only [Weighted.mass,sum_empty,sum_singleton]
    exact div_nonneg (nn x) (by positivity)

end Lemmata.PerfectComm.StabGen.Weak

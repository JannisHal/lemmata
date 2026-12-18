module

public import Lemmata.PerfectComm.Weighted.Paths
public import Lemmata.PerfectComm.Weighted.Cycles

/-! Common notation for the two branches of the weighted sparse graph lemma. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm.Weighted
open Finset Classical
variable {α : Type} {G : SimpleGraph α} {w : α → ℝ}
  {U V A B X Y : Finset α} {q W a s d : ℝ}

def Hole (G : SimpleGraph α) (w : α → ℝ) (U : Finset α) (a s : ℝ) :=
  ∃ A ⊆ U, ∃ B ⊆ U, a ≤ mass w A ∧ s ≤ mass w B ∧ Anti G A B

def Spot (G : SimpleGraph α) (w : α → ℝ) (U : Finset α) (a d : ℝ) :=
  ∃ X ⊆ U, a ≤ mass w X ∧ Sparse G w X d

structure Scene (G : SimpleGraph α) (w : α → ℝ) (U : Finset α) (q W a : ℝ) : Prop where
  nn : NN w
  size : mass w U = W
  big : W = 4096 * a
  pw : 0 < W
  pq : 0 < q
  tiny : q ≤ (1:ℝ)/10^12
  atom : ∀ x ∈ U, w x ≤ 4*a
  sp : Sparse G w U (4*a)
  no : ¬ Hole G w U a (q^5*W)

def shadow (G : SimpleGraph α) (V A : Finset α) :=
  V.filter fun y => ∃ x ∈ A, G.Adj x y

@[simp] lemma mem_shadow {y : α} : y ∈ shadow G V A ↔ y ∈ V ∧ ∃ x ∈ A, G.Adj x y :=
  mem_filter

lemma shadow_sub (G : SimpleGraph α) (V A : Finset α) : shadow G V A ⊆ V :=
  filter_subset ..

lemma shadow_avoid (dis : Disjoint A V) :
    Anti G A (V \ shadow G V A) := by
  intro x hx y hy
  obtain ⟨yv,h⟩ := mem_sdiff.mp hy
  exact (G.compl_adj _ _).mpr ⟨fun e => disjoint_left.mp dis hx (e.symm ▸ yv),
    fun g => h (mem_shadow.mpr ⟨yv,x,hx,g⟩)⟩

lemma shadow_trim (nn : NN w) (ps : 0 < s) (stop : s ≤ mass w (shadow G V A))
    (bound : ∀ x ∈ A, deg G w V x ≤ d) :
    ∃ P ⊆ A, s ≤ mass w (shadow G V P) ∧ mass w (shadow G V P) ≤ s + d := by
  refine cross_threshold w (shadow G V) (by simpa [shadow,mass] using ps) stop ?_
  intro X _ x hx
  have sub : shadow G V (insert x X) ⊆ shadow G V X ∪ nbr G V x := by
    intro y hy
    obtain ⟨yv,z,zh,zy⟩ := mem_shadow.mp hy
    rcases mem_insert.mp zh with rfl | zx
    · exact mem_union.mpr (.inr (mem_nbr.mpr ⟨yv,zy⟩))
    · exact mem_union.mpr (.inl (mem_shadow.mpr ⟨yv,z,zx,zy⟩))
  exact (nn.cover sub).trans (add_le_add le_rfl (bound x hx))

lemma NN.avoid (nn : NN w) (G : SimpleGraph α) (V : Finset α) (x : α) :
    mass w V ≤ mass w (nbr Gᶜ V x) + (w x + deg G w V x) := by
  have sub : V ⊆ nbr Gᶜ V x ∪ ({x} ∪ nbr G V x) := by
    intro y hy
    by_cases e : x = y
    · subst y; simp
    by_cases g : G.Adj x y
    · exact mem_union.mpr (.inr (mem_union.mpr (.inr (mem_nbr.mpr ⟨hy,g⟩))))
    · exact mem_union.mpr (.inl (mem_nbr.mpr ⟨hy,(G.compl_adj x y).mpr ⟨e,g⟩⟩))
  have h := (nn.cover sub).trans (add_le_add le_rfl (nn.join _ _))
  simpa only [deg,mass,sum_singleton] using h

namespace Scene

variable (p : Scene G w U q W a)
include p

lemma pa : 0 < a := by linarith [p.big,p.pw]

lemma small : q*W ≤ a := by
  linarith [p.big,p.pw,mul_le_mul_of_nonneg_right p.tiny p.pw.le]

lemma small5 : q^5*W ≤ a := by
  linarith [p.small,p.pa,mul_le_mul_of_nonneg_right (five_small p.pq p.tiny) p.pw.le]

lemma loss (vu : V ⊆ U) {x : α} (xu : x ∈ U) :
    mass w V ≤ mass w (nbr Gᶜ V x) + 20*a := by
  linarith only [p.pa,p.nn.avoid G V x,p.atom x xu,(p.nn.dmono G vu x).trans (p.sp x xu)]

lemma hit (au : A ⊆ U) (vu : V ⊆ U) (dis : Disjoint A V)
    (am : q^5*W ≤ mass w A) : mass w V ≤ mass w (shadow G V A) + a := by
  have m : mass w (V \ shadow G V A) < a := by
    by_contra! h
    exact p.no ⟨_,sdiff_subset.trans vu,A,au,h,am,(shadow_avoid dis).symm⟩
  linarith only [m,p.nn.diff V (shadow G V A)]

end Scene

end Lemmata.PerfectComm.Weighted

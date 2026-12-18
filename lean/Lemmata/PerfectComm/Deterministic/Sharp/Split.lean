module

public import Lemmata.PerfectComm.Deterministic.Sharp.Cut

@[expose] public section

/-! A pivot with two substantial sides permits the cut in one
orientation. If there is no such pivot one orientation has bounded
degree on a set of mass at least 7,300,000. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Sharp
open Finset Classical Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
open Lemmata.PerfectComm (Perfect digits)

variable {α : Type} [Fintype α] {G F O : SimpleGraph α} {w : α → ℝ}
  {U V X Y Z D A B H P Q : Finset α} {x y z : α} {m n i j k d : ℕ} {a b : ℝ}

omit [Fintype α] in
theorem apart (F : SimpleGraph α) (w : α → ℝ) (X : Finset α) (zx : z ∉ X) :
    deg F w X z + deg Fᶜ w X z = Weighted.mass w X := by
  have eq : nbr F X z ∪ nbr Fᶜ X z = X := by
    ext x
    simp only [mem_union,mem_nbr,SimpleGraph.compl_adj]
    by_cases h : z = x
    · subst x; simp [zx]
    · tauto
  have dis : Disjoint (nbr F X z) (nbr Fᶜ X z) := disjoint_left.mpr
    fun _ e f => other (mem_nbr.mp f).2 (mem_nbr.mp e).2
  unfold deg Weighted.mass
  rw [← sum_union dis,eq]

omit [Fintype α] in
theorem split_bound (nn : NN w) (F : SimpleGraph α) (X : Finset α) (z : α) :
    Weighted.mass w X ≤ w z + (deg F w X z + deg Fᶜ w X z) := by
  have l := nn.diff X {z}
  have eq := apart F w (X \ {z}) (z:=z) (by simp)
  have bd := add_le_add (nn.dmono F (sdiff_subset (s:=X) (t:={z})) z)
    (nn.dmono Fᶜ (sdiff_subset (s:=X) (t:={z})) z)
  rw [eq] at bd
  rw [show Weighted.mass w {z} = w z by simp [Weighted.mass]] at l
  linarith only [l,bd]

namespace Blocked

section
variable {p : CutScale} (h : Blocked p G w V)
include h

theorem balanced (f : Way G F)
    (lo : 2*p.D ≤ deg F w V z) (hi : 2*(p.B + (p.D + p.B)) ≤ deg Fᶜ w V z) : False := by
  let A := nbr F V z
  let B := nbr Fᶜ V z
  let H (O : SimpleGraph α) := lower B (deg O w A) (Weighted.mass w A - p.D)
  have s := Form.start G w V
  have u := s.nbrs f z
  have v := s.nbrs f.compl z
  have size (O : SimpleGraph α) (o : Way G O) : Weighted.mass w (H O) < p.B + (p.D + p.B) := by
    by_contra! big
    have form : Form G w V 8 (H O) :=
      (v.trim u o (Weighted.mass w A - p.D)).mono (by decide)
    exact h.cut f o (u.mono (by decide)) (fun _ hx => (mem_nbr.mp hx).2) form
      (fun _ hx => (mem_nbr.mp (mem_filter.mp hx).1).2) big (fun _ hx => (mem_filter.mp hx).2)
  have cover : B ⊆ H F ∪ H Fᶜ := by
    intro x hx
    have out : x ∉ A := fun m => other (mem_nbr.mp hx).2 (mem_nbr.mp m).2
    have split := apart F w A out
    change 2*p.D ≤ Weighted.mass w A at lo
    by_cases small : deg F w A x ≤ Weighted.mass w A - p.D
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hx,small⟩))
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hx,by linarith only [small,lo,split]⟩))
  change 2*(p.B + (p.D + p.B)) ≤ Weighted.mass w B at hi
  linarith only [hi,h.nn.cover cover,size F f,size Fᶜ f.compl]

theorem low_degree (gap : 1 + 4*(p.B + (p.D + p.B)) ≤ p.W) (x : α) : deg G w V x ≤ 2*p.D ∨ deg Gᶜ w V x ≤ 2*p.D := by
  by_contra! both
  have s := split_bound h.nn G V x
  rw [h.full] at s
  by_cases a : 2*(p.B + (p.D + p.B)) ≤ deg Gᶜ w V x
  · exact h.balanced (Way.self G) both.1.le a
  exact h.balanced (Way.self G).compl both.2.le
    (by rw [compl_compl]; linarith only [s,h.atom x,a,gap])

end

theorem majority (h : Blocked generatorScale G w V) : ∃ F, Way G F ∧ ∃ X, Form G w V 2 X ∧
    7300000 ≤ Weighted.mass w X ∧ Sparse F w X 908000 := by
  have lowDegree (x) : deg G w V x ≤ 908000 ∨ deg Gᶜ w V x ≤ 908000 := by
    have d := h.low_degree (by norm_num [generatorScale]) x
    norm_num [generatorScale] at d
    exact d
  let X := lower V (deg G w V) 908000
  let Y := V \ X
  have xv : X ⊆ V := filter_subset ..
  have yv : Y ⊆ V := sdiff_subset
  have S := Form.start G w V
  have form : Form G w V 1 X := S.low S (Way.self G) (by simp)
  have low (x) (hx : x ∈ X) : deg G w V x ≤ 908000 := (mem_filter.mp hx).2
  have low' (y) (hy : y ∈ Y) : deg Gᶜ w V y ≤ 908000 :=
    (lowDegree y).resolve_left (fun le => (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨yv hy,le⟩))
  by_cases big : 7300000 ≤ Weighted.mass w X
  · exact ⟨G,Way.self G,X,form.mono (by decide),big,
      fun x hx => (h.nn.dmono G xv _).trans (low x hx)⟩
  refine ⟨Gᶜ,(Way.self G).compl,Y,S.diff form,?_,
    fun y hy => (h.nn.dmono Gᶜ yv _).trans (low' y hy)⟩
  by_contra! small
  have edges (x) (hx : x ∈ X) : Weighted.mass w Y - 908000 ≤ deg Gᶜ w Y x := by
    have out : x ∉ Y := fun m => (mem_sdiff.mp m).2 hx
    have one := (h.nn.dmono G yv _).trans (low x hx)
    linarith only [one,apart G w Y out]
  have bd := h.nn.cross edges (fun y hy => (h.nn.dmono Gᶜ xv _).trans (low' y hy))
  have eq : Weighted.mass w Y + Weighted.mass w X = 8388608 := (show Weighted.mass w Y + Weighted.mass w X = Weighted.mass w V
    from sum_sdiff xv).trans h.full
  have prod := mul_nonneg (sub_nonneg.mpr (le_of_not_ge big))
    (sub_nonneg.mpr small.le)
  linarith only [prod,bd,eq]

end Blocked
end Lemmata.PerfectComm.StabGen.Sharp

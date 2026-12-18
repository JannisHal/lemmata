module

public import Lemmata.PerfectComm.Weighted.Sparse

@[expose] public section

/-! Appendix B. The triangle argument works for real weights, including atoms. -/
noncomputable section
namespace Lemmata.PerfectComm.Paper
open Finset Classical Lemmata.PerfectComm.Weighted
variable {α : Type} {G : SimpleGraph α} {w : α → ℝ} {X Y Z : Finset α}

/-- A quarter of each of the two indicated sets, with no cross edge. -/
def Quarter (G : SimpleGraph α) (w : α → ℝ) (X Y : Finset α) :=
  ∃ A ⊆ X, ∃ B ⊆ Y, Weighted.mass w X / 4 ≤ Weighted.mass w A ∧ Weighted.mass w Y / 4 ≤ Weighted.mass w B ∧ Anti G A B

/-- Lemma B.1. Only degrees from X into Y and two orders of the
triangle-closure hypothesis are needed. -/
theorem triangle (nn : NN w) (py : 0 < Weighted.mass w Y)
    (xy : Disjoint X Y) (yz : Disjoint Y Z)
    (low : ∀ x ∈ X, deg G w Y x ≤ Weighted.mass w Y / 8)
    (throughY : ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, G.Adj x y → G.Adj y z → G.Adj x z)
    (throughZ : ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, G.Adj x z → G.Adj z y → G.Adj x y) :
    Quarter G w X Y ∨ Quarter G w Y Z := by
  by_cases small : Weighted.mass w (shadow G Y X) < Weighted.mass w Y / 4
  · exact .inl ⟨X,le_rfl,_,sdiff_subset,by linarith [nn.pos X],
      by linarith [nn.diff Y (shadow G Y X)],shadow_avoid xy⟩
  obtain ⟨P,px,pmin,pmax⟩ := shadow_trim nn (by linarith) (le_of_not_gt small) low
  let R := shadow G Y P
  let H := shadow G Z R
  have ry : R ⊆ Y := shadow_sub ..
  have hz : H ⊆ Z := shadow_sub ..
  change Weighted.mass w Y / 4 ≤ Weighted.mass w R at pmin
  change Weighted.mass w R ≤ _ at pmax
  right
  by_cases big : Weighted.mass w Z / 4 ≤ Weighted.mass w (Z \ H)
  · exact ⟨R,ry,_,sdiff_subset,pmin,big,shadow_avoid (yz.mono_left ry)⟩
  refine ⟨Y \ R,sdiff_subset,H,hz,by linarith [nn.diff Y R],
    by linarith [nn.diff Z H,nn.pos Z],?_⟩
  intro t ht z zh
  obtain ⟨ty,miss⟩ := mem_sdiff.mp ht
  obtain ⟨zz,y,yr,yz'⟩ := mem_shadow.mp zh
  obtain ⟨yy,x,xp,exy⟩ := mem_shadow.mp yr
  refine (G.compl_adj ..).mpr ⟨fun e => disjoint_left.mp yz ty (e.symm ▸ zz),fun tz => ?_⟩
  have xz := throughY x (px xp) y yy z zz exy yz'
  exact miss (mem_shadow.mpr ⟨ty,x,xp,throughZ x (px xp) t ty z zz xz tz.symm⟩)

end Lemmata.PerfectComm.Paper

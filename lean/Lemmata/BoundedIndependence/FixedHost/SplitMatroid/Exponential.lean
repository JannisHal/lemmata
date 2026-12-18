module

public import Lemmata.BoundedIndependence.FixedHost.SplitMatroid.Sizes
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.SplitMatroid
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
The size parameter N is the number of elements, including arbitrary
padding. One matroid at each size works for both models and every
factor in a fixed interval below two.
-/

variable {E : Type} [DecidableEq E] [Fintype E]

/-- A rank-size family of capped sets, all with the same cap between
half the rank and the rank. Every member has the full rank as its size. -/
def UniformCaps (M : Matroid E) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (G : Rules E X) (h : ∃ B, G.Base B) (r : ℕ),
    M = G.realize h ∧ r < G.rank ∧ G.rank ≤ r+r ∧
      ∀ x, G.cap x = r ∧ (G.flat x).card = G.rank

lemma Good.uniform_caps {m h k a r : ℕ} {A : Family m h}
    (G : Good A k a) (e : Grid m h ↪ E) (hr : a+m ≤ r+r) (ha : a ≤ r)
    (hu : r < m) : UniformCaps (G.matroid e hr ha) := by
  refine ⟨Input m,inferInstance,G.rules e hr,G.exists_base e hr ha,r,rfl,hu,?_,?_⟩
  · change m ≤ r+r
    omega
  · exact fun x => ⟨rfl,row_card _ _⟩

theorem exponential {b : ℝ} (hb : b < 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ M : Matroid (Fin N), M.E = Set.univ ∧ UniformCaps M ∧
      ∀ (P R : Type) [AddCommGroup P] [Module ℝ P] [Fintype R] (α : ℝ),
        1 ≤ α → α ≤ b →
        (BaseLP M P R α → exp (c*N) ≤ Fintype.card R) ∧
        (BaseSDP M P R α → exp (c*N) ≤ Fintype.card R) := by
  obtain ⟨t,ht,ht'⟩ := near_two hb
  have hp : 0 < margin t := by unfold margin; positivity
  obtain ⟨c,u,δ,hc,hu,_,hg,N₀,h₀⟩ := Local.parameters (k := width t) hp (rate_pos ht)
  refine ⟨c,hc,max N₀ (stride t),?_⟩
  intro N hN
  obtain ⟨hN,hS⟩ := max_le_iff.mp hN
  obtain ⟨n,hn,hrate,⟨e⟩⟩ := sizes ht hS
  obtain ⟨hm,hr,ha,hl⟩ := dims ht hn
  obtain ⟨A,G⟩ := generator ht hn
  refine ⟨G.matroid e hr ha,G.all_elements _ _ _,G.uniform_caps e hr ha hl,?_⟩
  intro P R _ _ _ α hα hα'
  obtain ⟨hd,hsize⟩ := h₀ N hN n hrate
  have hcmp := comparison t n (hα'.trans ht')
  obtain ⟨hL,hD⟩ := G.finite (P := P) (R := R) e hr ha hm (zero_le_one.trans hα)
    hcmp hp hu hd hg
  exact ⟨fun F => hsize _ (hL F),fun F => hsize _ (hD F)⟩

end FixedHost.Rank.SplitMatroid

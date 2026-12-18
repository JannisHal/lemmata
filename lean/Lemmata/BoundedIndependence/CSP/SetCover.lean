module

public import Lemmata.BoundedIndependence.CSP.Bounds
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! **Vertex cover as set cover and as a hitting set (Appendix A).** Vertex cover with
zero-one weights on a graph `G` is set cover with zero-one weights, taking the edges as the
elements and the vertex stars as the sets; every element lies in exactly two sets. It is also
the problem of hitting all pairs of the fixed family `G.edgeSet`. The solutions and their
values coincide, so the formulation complexities are equal, and the lower bounds of
`CSP.cover_bounds` hold for these problems as well. -/
noncomputable section
open Finset Lemmata.ExtendedFormulations
open scoped Classical
namespace CSP

section SetCover
variable {I E : Type} [DecidableEq I]

/-- A subfamily `U` of the sets `T i` covers every element. -/
def IsSetCover (T : I → Set E) (U : Finset I) : Prop := ∀ e, ∃ i ∈ U, e ∈ T i

/-- The optimum of set cover for the zero-one weights given by `W`. -/
def setCoverOpt (T : I → Set E) (W : Finset I) : ℝ :=
  ⨅ U : {U : Finset I // IsSetCover T U}, ((U.1 ∩ W).card : ℝ)

/-- The LP formulation complexity of set cover with zero-one weights at factor `ρ`. -/
def fcSetCover (T : I → Set E) (ρ : ℝ) : ℕ∞ :=
  fcLP (-1) (fun (W : Finset I) (U : {U : Finset I // IsSetCover T U}) => ((U.1 ∩ W).card : ℝ))
    (fun W => setCoverOpt T W / ρ) (fun W => setCoverOpt T W)

/-- The SDP formulation complexity of set cover with zero-one weights at factor `ρ`. -/
def fcSDSetCover (T : I → Set E) (ρ : ℝ) : ℕ∞ :=
  fcSDP (-1) (fun (W : Finset I) (U : {U : Finset I // IsSetCover T U}) => ((U.1 ∩ W).card : ℝ))
    (fun W => setCoverOpt T W / ρ) (fun W => setCoverOpt T W)

end SetCover

section Hitting
variable {V : Type} [DecidableEq V]

/-- A set `U` of vertices meets every pair of the family `P`. -/
def IsHitting (P : Set (Sym2 V)) (U : Finset V) : Prop := ∀ e ∈ P, ∃ v ∈ U, v ∈ e

/-- The optimum of the hitting problem for the zero-one weights given by `W`. -/
def hittingOpt (P : Set (Sym2 V)) (W : Finset V) : ℝ :=
  ⨅ U : {U : Finset V // IsHitting P U}, ((U.1 ∩ W).card : ℝ)

/-- The LP formulation complexity of hitting all pairs of `P`, zero-one weights, factor `ρ`. -/
def fcHitting (P : Set (Sym2 V)) (ρ : ℝ) : ℕ∞ :=
  fcLP (-1) (fun (W : Finset V) (U : {U : Finset V // IsHitting P U}) => ((U.1 ∩ W).card : ℝ))
    (fun W => hittingOpt P W / ρ) (fun W => hittingOpt P W)

/-- The SDP formulation complexity of hitting all pairs of `P`. -/
def fcSDHitting (P : Set (Sym2 V)) (ρ : ℝ) : ℕ∞ :=
  fcSDP (-1) (fun (W : Finset V) (U : {U : Finset V // IsHitting P U}) => ((U.1 ∩ W).card : ℝ))
    (fun W => hittingOpt P W / ρ) (fun W => hittingOpt P W)

end Hitting

section Graph
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)

/-- The star of `v`: the set of edges at `v`. -/
def star (v : V) : Set G.edgeSet := {e | v ∈ (e : Sym2 V)}

omit [DecidableEq V] in
lemma isSetCover_star_iff (U : Finset V) : IsSetCover (star G) U ↔ IsVertexCover G U := by
  constructor
  · intro h a b hab
    obtain ⟨v, hv, hve⟩ := h ⟨s(a, b), (SimpleGraph.mem_edgeSet G).2 hab⟩
    have hve' : v ∈ s(a, b) := hve
    rcases Sym2.mem_iff.1 hve' with rfl | rfl
    · exact Or.inl hv
    · exact Or.inr hv
  · rintro h ⟨e, he⟩
    revert he
    refine Sym2.ind (fun a b hab => ?_) e
    rcases h a b ((SimpleGraph.mem_edgeSet G).1 hab) with ha | hb
    · exact ⟨a, ha, by simp [star]⟩
    · exact ⟨b, hb, by simp [star]⟩

omit [DecidableEq V] in
lemma isHitting_edgeSet_iff (U : Finset V) : IsHitting G.edgeSet U ↔ IsVertexCover G U := by
  constructor
  · intro h a b hab
    obtain ⟨v, hv, hve⟩ := h s(a, b) ((SimpleGraph.mem_edgeSet G).2 hab)
    rcases Sym2.mem_iff.1 hve with rfl | rfl
    · exact Or.inl hv
    · exact Or.inr hv
  · intro h e
    refine Sym2.ind (fun a b hab => ?_) e
    rcases h a b ((SimpleGraph.mem_edgeSet G).1 hab) with ha | hb
    · exact ⟨a, ha, Sym2.mem_mk_left a b⟩
    · exact ⟨b, hb, Sym2.mem_mk_right a b⟩

/-- Every edge lies in exactly two stars: the sets have frequency two. -/
lemma star_frequency [Fintype V] (e : G.edgeSet) :
    (univ.filter fun v => e ∈ star G v).card = 2 := by
  obtain ⟨e, he⟩ := e
  revert he
  refine Sym2.ind (fun a b hab => ?_) e
  have hne : a ≠ b := G.ne_of_adj ((SimpleGraph.mem_edgeSet G).1 hab)
  have : (univ.filter fun v => (⟨s(a, b), hab⟩ : G.edgeSet) ∈ star G v) = {a, b} := by
    ext v; simp [star, Sym2.mem_iff]
  rw [this, card_pair hne]

omit [DecidableEq V] in
lemma isSetCover_star_eq : IsSetCover (star G) = IsVertexCover G :=
  funext fun U => propext (isSetCover_star_iff G U)

omit [DecidableEq V] in
lemma isHitting_edgeSet_eq : IsHitting G.edgeSet = IsVertexCover G :=
  funext fun U => propext (isHitting_edgeSet_iff G U)

/-- Set cover on the stars of `G` has the formulation complexities of vertex cover on `G`. -/
theorem fcSetCover_star (ρ : ℝ) :
    fcSetCover (star G) ρ = fcVertexCover G ρ ∧ fcSDSetCover (star G) ρ = fcSDCover G ρ := by
  unfold fcSetCover fcSDSetCover setCoverOpt fcVertexCover fcSDCover coverValue vertexCoverOpt
  rw [isSetCover_star_eq]
  exact ⟨rfl, rfl⟩

/-- Hitting all pairs of `G.edgeSet` has the formulation complexities of vertex cover on `G`. -/
theorem fcHitting_edgeSet (ρ : ℝ) :
    fcHitting G.edgeSet ρ = fcVertexCover G ρ ∧ fcSDHitting G.edgeSet ρ = fcSDCover G ρ := by
  unfold fcHitting fcSDHitting hittingOpt fcVertexCover fcSDCover coverValue vertexCoverOpt
  rw [isHitting_edgeSet_eq]
  exact ⟨rfl, rfl⟩

end Graph

/-- **The lower bounds of `cover_bounds` for set cover with sets of frequency two** (the
stars of the conflict graph) and for hitting all pairs of a fixed family (its edges). -/
theorem setcover_bounds {α : ℝ} (h1 : 1 ≤ α) (h2 : α < 7/6) :
    ∃ (L : ℕ) (c : ℝ), 0 < L ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ S : Fin (L*n) → Finset (Fin (3*n)), System L n S ∧
        Fintype.card (Pattern S) = 8*(L*n) ∧
        (∀ e, (univ.filter fun v => e ∈ star (conflict S) v).card = 2) ∧
        (⌈Real.exp (c*n)⌉₊ : ℕ∞) ≤ fcSDSetCover (star (conflict S)) α ∧
        (⌈Real.exp (c*n)⌉₊ : ℕ∞) ≤ fcSetCover (star (conflict S)) α ∧
        (⌈Real.exp (c*n)⌉₊ : ℕ∞) ≤ fcSDHitting (conflict S).edgeSet α ∧
        (⌈Real.exp (c*n)⌉₊ : ℕ∞) ≤ fcHitting (conflict S).edgeSet α := by
  obtain ⟨L, c, hL, hc, N₀, h⟩ := cover_bounds h1 h2
  refine ⟨L, c, hL, hc, N₀, fun n hn => ?_⟩
  obtain ⟨S, hS, hcard, -, hsd, hlp⟩ := h n hn
  obtain ⟨e1, e2⟩ := fcSetCover_star (conflict S) α
  obtain ⟨e3, e4⟩ := fcHitting_edgeSet (conflict S) α
  exact ⟨S, hS, hcard, star_frequency (conflict S), e2 ▸ hsd, e1 ▸ hlp, e4 ▸ hsd, e3 ▸ hlp⟩

end CSP

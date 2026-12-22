module

public import Lemmata.TspBounds.Families
public import Lemmata.TspBounds.Hamilton.Lower

/-! Take the full-price endpoint of the interpolated Hamiltonian construction.
The host and its family of graphs are fixed before the choice of formulation. -/

@[expose] public noncomputable section

namespace Lemmata.TspBounds.Listed
open Lemmata.BoundedIndependence.FixedHost.Rank.Graphic
open Finset TspCount
variable {N : ℕ} {W : Type} [Fintype W] {reg : Bool} {κ c b : ℝ}

/-- The entire class of bridgeless graph inputs, not just one host. -/
def GraphBound (N : ℕ) (reg : Bool) (c a : ℝ) : Prop :=
  SizeBound (fun G : {G : SimpleGraph (Fin N) // Allowed reg G} =>
    fun i j => (G.val.dist i j : ℝ)) c a

private lemma four (H : SimpleGraph W) (h : ∀ v, valency H v ≤ 4) : AtMostFour H := by
  classical
  exact fun v => ⟨univ.filter (H.Adj v),h v,fun _ ha => mem_filter.mpr ⟨mem_univ _,ha⟩⟩

private lemma within {H G : SimpleGraph W} (sub : G ≤ H) (r : TspCount.Robust G)
    (d : ∀ v, valency G v ≤ 3) (eq : reg = true → ∀ v, valency G v = 3)
    (det : ∀ u v, H.Adj u v → ¬G.Adj u v → G.dist u v = 3) :
    Allowed reg G ∧ G ≤ H ∧ ∀ u v, H.Adj u v → G.dist u v ≤ 3 := by
  classical
  refine ⟨⟨r.connected,?_,?_,?_⟩,sub,?_⟩
  · rintro ⟨u,v⟩ h
    exact r.noBridge u v (h.reachable_iff_adj.mp (r.connected u v)) h
  · exact fun v => ⟨univ.filter (G.Adj v),d v,fun _ ha => mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  · exact fun hr v => ⟨univ.filter (G.Adj v),eq hr v,fun _ => by simp⟩
  · intro u v huv
    by_cases h : G.Adj u v
    · rw [SimpleGraph.dist_eq_one_iff_adj.mpr h]; decide
    exact (det u v huv h).le

/-- Full distances, with detour three rather than the paired construction's
eleven. The same hard instance family gives the two conclusions. -/
theorem graph (hN : 2 ≤ N) (h : Hamilton.Graphic N reg κ c) (hb : b ≤ c) :
    GraphFamily N 3 reg b (1+κ) ∧ GraphBound N reg b (1+κ) := by
  obtain ⟨W,X,Y,hW,hX,_,hx,_,H,G,T,hcard,h4,hg,hd,_,hf,hl⟩ := h
  let e := (Fintype.equivFinOfCardEq hcard).symm
  let F (i : X) := (G i).comap e
  let D (i : X) (u v : Fin N) := ((F i).dist u v : ℝ)
  have promise (i) : Allowed reg (F i) ∧ F i ≤ H.comap e ∧
      ∀ u v, (H.comap e).Adj u v → (F i).dist u v ≤ 3 := by
    obtain ⟨sub,r,d,eq⟩ := hg i
    obtain ⟨allowed,_,short⟩ := within sub r d eq (hd i)
    have w : Within H reg (G i) := ⟨allowed,sub,fun {_ _} a => (short _ _ a).trans (by decide)⟩
    refine ⟨(w.pull e).toAllowed,(w.pull e).sub,fun u v a => ?_⟩
    unfold F
    rw [relabel_dist e r.connected]
    exact short _ _ a
  have low : SizeBound D c (1+κ) := by
    apply of_bound (M := fun i => Hamilton.priceDist H (G i) 1) (T := T) e id _ hN
    · intro α ha hα
      exact (hl 1 zero_lt_one le_rfl).2 α ha (by simpa using hα)
    · intro i u v
      unfold D F id
      rw [relabel_dist e (hg i).2.1.connected]
      exact (hf i _ _).symm
  have bound := low.weaken hb
  obtain ⟨m,hm,f,he⟩ := enumerate bound.requires
  exact ⟨⟨H.comap e,(four H h4).pull e,m,hm,F ∘ f,fun i => promise _,he⟩,
    bound.extend _ (fun i => ⟨F i,(promise i).1⟩) (fun _ => rfl)⟩

end Lemmata.TspBounds.Listed

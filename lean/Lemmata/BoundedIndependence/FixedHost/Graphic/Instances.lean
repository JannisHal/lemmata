module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.Sizes
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Graphic
open Finset
open scoped BigOperators symmDiff
open Real (exp)

open Paired Venue

/-!
After choosing the labeled graphs, every common formulation
for their costs is large. The host can depend on size and on
whether the degree is required to be exactly three.
-/
variable {J E X : Type} [DecidableEq E] [DecidableEq J] [Fintype E] [Fintype J]

def Used (F : Frame J E X) (D : Fill J) (σ : Cube J → Side E → Bool)
    (G : SimpleGraph (F.stretch D).City) : Prop := ∃ z, F.graphs D σ z = G

structure Instances (F : Frame J E X) (D : Fill J) (c : ℝ) (N : ℕ) (regular : Bool) where
  σ : Cube J → Side E → Bool
  signals : ∀ z, F.P.Signals z (σ z)
  size : Fintype.card (F.stretch D).City = N
  reg : D.regular = regular
  hostFour : AtMostFour (host (F.graphs D σ))
  within : ∀ z, Within (host (F.graphs D σ)) regular (F.graphs D σ z)
  lower : Lower c regular (Used F D σ)

theorem Frame.expand [Nonempty E] {F : Frame J E X} {D : Fill J}
    {σ : Cube J → Side E → Bool} {V : Type} {k : ℕ} {φ ψ : V → Cube J}
    (hR : Single F.R) (h : Core (fun z => F.net (σ z)) φ ψ (F.stretch D) k
      (Fintype.card J) D.regular) :
    Certificate (F.graphs D σ) φ ψ k (Fintype.card J) D.regular ∧
    AtMostFour (host (F.graphs D σ)) ∧
    ∀ z, Within (host (F.graphs D σ)) D.regular (F.graphs D σ z) := by
  have hv : Nontrivial (Venue J E) := by
    obtain ⟨i⟩ := (inferInstance : Nonempty E)
    exact ⟨⟨node true i 0,node false i 0,by simp⟩⟩
  exact ⟨h.certificate,h.four,qualifies h.certificate (F.robust_graphs D σ hR) h.cubic⟩

namespace Concrete
variable {H : Type} [Group H] [Fintype H] [DecidableEq H] {l g : ℕ}

theorem family (A : Alphabet H g) (hl : l = Layered.steps) (hg : 100000000 ≤ g) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) (regular : Bool),
      N₀ ≤ N → (regular = true → N%2 = 0) →
      ∃ (n : ℕ) (F : Place H l n) (D : Fill (Layered.Row H l n)),
        Nonempty (Instances F D c N regular) := by
  let B := Fintype.card H
  let M := Layered.scale H l
  have hB : 0 < B := Fintype.card_pos
  have hl' : 0 < l := by rw [hl]; decide
  have hM : 0 < M := by unfold M Layered.scale Layered.width; positivity
  obtain ⟨c,hc,N₀,h₀⟩ := certified (2*l) (fraction_pos hB hM)
  refine ⟨c,hc,max N₀ (limit B M),?_⟩
  intro N regular hN hz
  obtain ⟨hN,hT⟩ := max_le_iff.mp hN
  obtain ⟨n,u,d,he,hn,hu,hz',hd,hκ⟩ := sizes hB hM hT hz
  obtain ⟨ω,a,F,D,hD,hsize,hω,hR,hσ,core⟩ := construct A hl hg hn hu hz' he hd
  have ht : Nonempty (Layered.Tile H l n) := Fintype.card_pos_iff.mp (by
    rw [Layered.tiles_card H n hl]; positivity)
  let σ := Layered.labels A ω
  let G := F.graphs D σ
  obtain ⟨Hc,h₄,hw⟩ := Frame.expand (D := D) (σ := σ) hR core
  subst regular
  refine ⟨n,F,D,⟨⟨σ,hσ,hsize,rfl,h₄,hw,?_⟩⟩⟩
  intro P R _ _ _ clip α ha hb
  rw [← hsize] at hN hκ
  exact h₀ _ _ _ _ P R α d _ G _ _ (Used F D σ) _ clip hN ha hb hκ
      (translate_uniform hω a) (evaluate_uniform hω) Hc (fun _ => ⟨_,rfl⟩)

end Concrete

end FixedHost.Rank.Graphic

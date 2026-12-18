module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.Mask
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Graphic
open Finset
open scoped BigOperators symmDiff
open Real (exp)

open Paired Venue
namespace Frame
variable {J E X : Type} [DecidableEq E] (F : Frame J E X)
    (s : Side E → Bool) (K : Pattern J E)

/-!
Read the retained edge at each terminal directly. The original
eight-vertex switch lemmas apply with both external sets singletons.
-/
def tile (b : Bool) (i : E) : Tile (Venue J E) where
  pt := ⟨node b i,by intro x y he; simpa using he⟩
  before := F.target s b (i,false) false
  after := F.target s b (i,true) false
  cs := {F.target s b (i,false) true}
  ds := {F.target s b (i,true) true}
  outside := F.off_node s b (i,false) false
  afterOut := F.off_node s b (i,true) false
  cs1 := fun h => F.off_node s b (i,false) true _ (mem_singleton.mp h).symm
  cs3 := fun h => F.off_node s b (i,false) true _ (mem_singleton.mp h).symm
  ds4 := fun h => F.off_node s b (i,true) true _ (mem_singleton.mp h).symm
  ds6 := fun h => F.off_node s b (i,true) true _ (mem_singleton.mp h).symm

variable [Fintype J] [Fintype E] {F s} {D : SubtourFree (Venue J E)}

lemma wired (h : Supported (F.net s) D) (b : Bool) (i : E) :
    Wired D (F.tile s b i) := by
  constructor <;> intro y hy
  all_goals
    simp only [tile,mem_singleton] at hy ⊢
    obtain (⟨z,hz,rfl⟩|⟨ht,rfl⟩) := (F.net_node s _ _ _ _).mp (h hy)
  all_goals first
    | (fin_cases z <;> first
      | exact Or.inl rfl
      | exact Or.inr rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr rfl)
      | simp [Town.adjacent] at hz)
    | exact Or.inr (Or.inr rfl)
    | simp [terminal,Town.index,Town.sideOf,mode] at ht

omit [DecidableEq E] [Fintype E] [Fintype J] in
lemma switch_vote (A : Switch) :
    ∃ w, votes (oddBit A.p) (oddBit A.c) (oddBit A.d) (oddBit A.q) w ≤ A.deficit := by
  by_cases h : A.deficit = 0
  · rcases A.clean h with ⟨a,b,c,d,_⟩|⟨a,b,c,d,_⟩
    · exact ⟨false,by simp [votes,oddBit,a,b,c,d,mismatch]⟩
    · exact ⟨true,by simp [votes,oddBit,a,b,c,d,mismatch]⟩
  obtain ⟨w,hw,he⟩ := best_vote (oddBit A.p) (oddBit A.c) (oddBit A.d) (oddBit A.q)
  refine ⟨w,?_⟩
  by_cases h₁ : A.deficit = 1
  · rw [h₁]
    apply he
    simp only [bit_toNat]
    have := A.change_le
    have := A.row_parity
    have := A.change_parity
    omega
  · exact hw.trans (by omega)

end Frame

end FixedHost.Rank.Graphic

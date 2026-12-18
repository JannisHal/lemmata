module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.NetDecode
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
It suffices to find two different incident letters at every
occupied group coordinate. We never need to recover a cyclic
ordering of the projected edges.
-/
variable {H : Type} [Group H] {g n : ℕ} {A : Alphabet H g} {Z : Finset H}

def Branch (A : Alphabet H g) (Z : Finset H) (z : H) :=
  ∃ a b, a ≠ b ∧ z * A.step a ∈ Z ∧ z * A.step b ∈ Z

def Spans (A : Alphabet H g) (Z : Finset H) : Prop :=
  ∀ z ∈ Z, Branch A Z z

namespace Spans
variable (h : Spans A Z)
include h

lemma more {z : H} (hz : z ∈ Z) (c : Letter) : ∃ a, c ≠ a ∧ z * A.step a ∈ Z := by
  obtain ⟨a,b,hn,ha,hb⟩ := h z hz
  by_cases hc : c = a
  · exact ⟨b,by rwa [hc],hb⟩
  · exact ⟨a,hc,ha⟩

lemma ray (hn : n ≤ g) {z : H} (hz : z ∈ Z) {a : Letter} (ha : z * A.step a ∈ Z) :
    ∃ U : Finset H, U ⊆ Z ∧ U.card = n+1 ∧ ∀ x ∈ U, x = z ∨
      ∃ w : List Letter, (a::w).length ≤ n ∧ (a::w).IsChain (· ≠ ·) ∧
        x = z * ((a::w).map A.step).prod := by
  classical
  induction n generalizing z a with
  | zero =>
    exact ⟨{z},singleton_subset_iff.mpr hz,by simp,fun _ hx => .inl (mem_singleton.mp hx)⟩
  | succ n ih =>
    obtain ⟨b,hab,hb⟩ := h.more ha a
    obtain ⟨U,hu,hc,he⟩ := ih (by omega) ha hb
    have hh (x : H) (hx : x ∈ U) :
        ∃ w : List Letter, (a::w).length ≤ n+1 ∧ (a::w).IsChain (· ≠ ·) ∧
          x = z * ((a::w).map A.step).prod := by
      rcases he x hx with hx'|⟨w,hw,hc,hx'⟩
      · exact ⟨[],by simp,by simp,by simpa using hx'⟩
      · exact ⟨b::w,by simpa only [List.length_cons,Nat.succ_le_succ_iff] using hw,
          List.isChain_cons_cons.mpr ⟨hab,hc⟩,by simp only [hx',List.map_cons,List.prod_cons,mul_assoc]⟩
    have hm : z ∉ U := by
      intro hx
      obtain ⟨w,hw,hc,hx'⟩ := hh _ hx
      have hp : ((a::w).map A.step).prod = 1 := mul_left_cancel (a := z)
        (hx'.symm.trans (mul_one _).symm)
      exact (A.long _ (by simp) hc hp).not_ge (hw.trans hn)
    refine ⟨insert z U,insert_subset hz hu,by rw [card_insert_of_notMem hm,hc],?_⟩
    intro x hx
    exact (mem_insert.mp hx).imp id (hh x)

theorem large (hz : Z.Nonempty) : g < Z.card := by
  obtain ⟨z,hz⟩ := hz
  obtain ⟨a,_,_,ha,_⟩ := h z hz
  obtain ⟨U,hu,hc,_⟩ := h.ray (le_refl g) hz ha
  have := card_le_card hu
  omega

end Spans

end FixedHost.Rank.Graphic

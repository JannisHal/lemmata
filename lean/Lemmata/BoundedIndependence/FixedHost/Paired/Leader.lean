module

public import Lemmata.BoundedIndependence.FixedHost.Paired.Flags
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Paired
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-! One minimum description of each target. -/

variable {J E X : Type} [Fintype E] [DecidableEq E] [Fintype J] [DecidableEq J]

omit [DecidableEq E] in
lemma prioritize (s f t : E → ℕ) [Nonempty E] :
    ∃ i : E, ∀ j, s i ≤ s j ∧
      (s i = s j → f i ≤ f j ∧ (f i = f j → t j ≤ t i)) := by
  obtain ⟨a,_,ha⟩ := exists_min_image univ s univ_nonempty
  let A := univ.filter (fun i => s a = s i)
  have han : A.Nonempty := ⟨a,by simp [A]⟩
  obtain ⟨b,hb,hb'⟩ := exists_min_image A f han
  let B := A.filter (fun i => f b = f i)
  have hbn : B.Nonempty := ⟨b,by simp [B,hb]⟩
  obtain ⟨c,hc,hc'⟩ := exists_max_image B t hbn
  obtain ⟨hcA,hfc⟩ := mem_filter.mp hc
  have he := (mem_filter.mp hcA).2
  refine ⟨c,fun j => ⟨he ▸ ha j (mem_univ _),fun hj => ?_⟩⟩
  have hjA : j ∈ A := mem_filter.mpr ⟨mem_univ _, he.trans hj⟩
  exact ⟨hfc ▸ hb' j hjA,fun hf => hc' j (mem_filter.mpr ⟨hjA,hfc.trans hf⟩)⟩

namespace Cubic
variable (G : Cubic J E X) (O : Order E)

def score (b : Cube J) (w : Cube E) :=
  (G.flags b w).card + (O.marks w).card

def Leader (b : Cube J) (w : Cube E) : Prop :=
  (∀ v, G.score O b w ≤ G.score O b v) ∧ G.Independent (G.flags b w) ∧
    O.marks w ⊆ (G.touched (G.flags b w))ᶜ

theorem leader (b : Cube J) : ∃ w, G.Leader O b w := by
  obtain ⟨w,hw⟩ := prioritize (G.score O b) (fun v => (G.flags b v).card)
    (fun v => ∑ j ∈ O.marks v, O.depth j)
  refine ⟨w,fun v => (hw v).1,?_,?_⟩
  · intro i hl hr
    let v := Fourth.flip i w
    have hc : (G.flags b v).card + 2 ≤ (G.flags b w).card := G.remove_pair hl hr
    have hm : (O.marks v).card ≤ (O.marks w).card + 2 := O.increase w i
    obtain ⟨hs,he⟩ := hw v
    unfold score at *
    have hh := (he (by omega)).1
    omega
  · intro i hi
    apply mem_compl.mpr
    intro ht
    let v := Fourth.flip i w
    have hc : (G.flags b v).card ≤ (G.flags b w).card := G.move ht
    obtain ⟨hm,ht'⟩ := O.incoming hi
    change (O.marks v).card ≤ (O.marks w).card at hm
    obtain ⟨hs,he⟩ := hw v
    unfold score at hs he
    have h1 : (O.marks v).card = (O.marks w).card := by omega
    exact (not_le_of_gt (ht' h1)) ((he (by omega)).2 (by omega))

end Cubic

end FixedHost.Rank.Paired

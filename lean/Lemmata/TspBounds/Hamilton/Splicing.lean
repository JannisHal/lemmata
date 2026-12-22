module

public import Lemmata.TspBounds.Common.Splice
public import Lemmata.TspBounds.Hamilton.Signals

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! The splice is a deterministic function of the set of marked rows.
The same strip lengths and matching edges are used in each column. -/
noncomputable section
namespace Hamilton.Network
open Finset TspCount TspCount.Road
open FixedHost.Rank (Cube)
variable {I V : Type} [DecidableEq V] [DecidableEq I] [Fintype I] [Fintype V]
variable (P : Network I V) (u : Cube V) (s : Tie I → Strip)

def tip (i : I) : Route s := Bundle.entry (i,1)
def spliceAt (J : Finset I) := (rotate J).symm

omit [Fintype I] in
lemma fixes (J : Finset I) (i : I) (h : i ∉ J) : spliceAt J i = i :=
  (rotate J).symm_apply_eq.mpr (rotate_fixed J i h).symm

omit [Fintype V] [Fintype I] in
lemma moved (J : Finset I) : (P.before u s).Shift (P.road (P.yes u) (spliceAt J) s) (tip s) J := by
  constructor
  · intro i _
    rfl
  · rintro (e|((a|a)|a)) <;> rfl
  · rintro (e|((⟨i,a⟩|h)|e)) hf
    · rfl
    · change Sum.inl ((if a = 1 then rotate J i else i),Row.left a) =
        Sum.inl ((if a = 1 then i else i),Row.left a)
      by_cases ha : a = 1
      · subst a
        have hn : i ∉ J := fun hi => hf i hi rfl
        rw [rotate_fixed _ _ hn]
      · simp [ha]
    · rfl
    · rfl

theorem marks {K : ℕ} (hk : K ≤ Fintype.card V) :
    ∃ J, (P.before u s).Marks (P.factor u s) (tip s) J ∧
      (K:ℝ)*J.card ≤ Fintype.card I + K*small P.name K := by
  classical
  let c := (P.before u s).part (P.factor u s)
  let D := univ.image c
  let f (d : ↥D) (x) := c x = d.val
  let S (d : ↥D) := turnsAt s (f d)
  let z (d : ↥D) := P.signal u s (f d)
  have ht (d : ↥D) : P.Trace (S d) (z d) := by
    refine trace (part_stable _) ?_
    obtain ⟨x,_,hx⟩ := mem_image.mp d.property
    exact ⟨x,hx⟩
  have hc (d : ↥D) (i : I) (hi : i ∈ S d) : c (.inl (i,1)) = d.val :=
    by simpa only [S,turnsAt,mem_filter,mem_univ,true_and,f] using hi
  have hd (d e : ↥D) (i : I) (hi : i ∈ S d) (hj : i ∈ S e) : d = e :=
    Subtype.ext ((hc d i hi).symm.trans (hc e i hj))
  choose t h using fun d => (ht d).nonempty
  have hinj : Function.Injective t := fun d e he => hd d e (t d) (h d) (he.symm ▸ h e)
  have hm (d) : c ((P.before u s).src (tip s (t d))) = d.val := hc d _ (h d)
  refine ⟨univ.image t,⟨?_,?_⟩,?_⟩
  · intro x
    let d : ↥D := ⟨c x,mem_image_of_mem c (mem_univ _)⟩
    exact ⟨t d,mem_image_of_mem t (mem_univ _),(hm d).symm⟩
  · intro i hi j hj he
    obtain ⟨d,_,rfl⟩ := mem_image.mp hi
    obtain ⟨e,_,rfl⟩ := mem_image.mp hj
    exact congrArg t (Subtype.ext ((hm d).symm.trans (he.trans (hm e))))
  · rw [card_image_of_injective _ hinj,card_univ]
    exact count S z ht hd hk

variable {P u s}

omit [Fintype V] in
theorem linked {J : Finset I} (h : (P.before u s).Marks (P.factor u s) (tip s) J) :
    (P.road (P.yes u) (spliceAt J) s).Linked (P.factor u s) := by
  exact splice h (P.moved u s J) (fun v => by rw [before,P.two]; decide) (fun _ _ => rfl)

omit [Fintype V] in
theorem selected_tour {J : Finset I} (h : (P.before u s).Marks (P.factor u s) (tip s) J) :
    ∃ C : Tour (City s), (∀ x, ∃ e, 0 < P.factor u s e ∧
      (P.road (P.yes u) (spliceAt J) s).Touches e x (C.visit x)) ∧
      ∀ D : City s → City s → ℝ, (∀ x y, D x y = D y x) →
        C.cost D = (P.road (P.yes u) (spliceAt J) s).sumCost (P.factor u s) D := by
  obtain ⟨p⟩ := orient (P.two u (spliceAt J) s)
  exact ⟨p.tour (linked h),p.follows,p.cost _⟩

end Hamilton.Network

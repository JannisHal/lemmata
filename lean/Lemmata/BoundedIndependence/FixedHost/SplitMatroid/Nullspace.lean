module

public import Lemmata.BoundedIndependence.FixedHost.SplitMatroid.Tower
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.SplitMatroid
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Checking the nonzero condition in the first system requires only a
scan of a spanning family of the ordinary homogeneous system.
-/
variable {m h r : ℕ} {E F : Type} [_root_.Field F]

lemma answer_exists {X : Type} (P : X → Prop) : ∃ a : Option X, Answer P a := by
  by_cases h : ∃ x, P x
  · obtain ⟨x,hx⟩ := h
    exact ⟨some x,hx⟩
  · exact ⟨none,not_exists.mp h⟩

namespace Spaces
variable (L : Spaces F m r) (e : Grid m h ↪ E) (σ : Cube (Fin h) ≃ F) (W : Finset E)

def kernel : Submodule F (Vec F m × Vec F m) where
  carrier := {z | z.1 ∈ L.prod ∧ z.2 ∈ L.aux ∧
    ∀ i w, e (i,w) ∈ W → z.1 i = σ w * z.2 i}
  zero_mem' := ⟨L.prod.zero_mem,L.aux.zero_mem,fun _ _ _ => by simp⟩
  add_mem' := by
    rintro z t ⟨hz,hd,he⟩ ⟨ht,hc,hf⟩
    refine ⟨L.prod.add_mem hz ht,L.aux.add_mem hd hc,?_⟩
    intro i w hw
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,he _ _ hw,hf _ _ hw,mul_add]
  smul_mem' := by
    rintro a z ⟨hz,hd,he⟩
    refine ⟨L.prod.smul_mem a hz,L.aux.smul_mem a hd,?_⟩
    intro i w hw
    change a*z.1 i = σ w * (a*z.2 i)
    rw [he _ _ hw,mul_left_comm]

lemma first_iff (z : Vec F m × Vec F m) :
    L.First e σ W z ↔ z ∈ L.kernel e σ W ∧ z.2 ≠ 0 := by
  constructor
  · rintro ⟨hq,hd,hn,hh⟩
    exact ⟨⟨hq,hd,hh⟩,hn⟩
  · rintro ⟨⟨hq,hd,hh⟩,hn⟩
    exact ⟨hq,hd,hn,hh⟩

lemma scan {I : Type} (g : I → Vec F m × Vec F m)
    (hg : Submodule.span F (Set.range g) = L.kernel e σ W) :
    (∃ z, L.First e σ W z) ↔ ∃ i, (g i).2 ≠ 0 := by
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨hk,hn⟩ := (L.first_iff _ _ _ _).mp hz
    rw [← hg] at hk
    by_contra! h
    apply hn
    clear hz hn
    induction hk using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact h i
    | zero => rfl
    | add x y _ _ hx hy => simp [hx,hy]
    | smul a x _ hx => simp [hx]
  · rintro ⟨i,hi⟩
    refine ⟨g i,(L.first_iff _ _ _ _).mpr ⟨?_,hi⟩⟩
    rw [← hg]
    exact Submodule.subset_span (Set.mem_range_self i)

lemma total :
    ∃ (first : Option (Vec F m × Vec F m)) (second : Option (Vec F m)),
      Answer (L.First e σ W) first ∧
      ∀ z, first = some z → Answer (L.Second z) second := by
  obtain ⟨_ | z,ha⟩ := answer_exists (L.First e σ W)
  · exact ⟨none,none,ha,by simp⟩
  · obtain ⟨b,hb⟩ := answer_exists (L.Second z)
    exact ⟨some z,b,ha,by simpa⟩

end Spaces

end FixedHost.Rank.SplitMatroid

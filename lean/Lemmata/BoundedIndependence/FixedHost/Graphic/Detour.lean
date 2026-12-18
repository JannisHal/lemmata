module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.StretchFactor
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Graphic
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Two possible terminals at one end of a switch are joined through
a short fixed midpoint. Rerouting an external edge in a different
input adds at most five edges at each end.
-/
namespace Stretch
variable {V : Type} (P : Stretch V) (G H : SimpleGraph V)

def Replace (i j : V) : Prop :=
  P.gap i = 0 ∧ P.gap j = 0 ∧
    (i = j ∨ ∃ k, H.Adj i k ∧ H.Adj j k ∧ P.gap k ≤ 3)

def Alternative : Prop :=
  ∀ ⦃i j⦄, G.Adj i j → H.Adj i j ∨
    ∃ a b, H.Adj a b ∧ P.Replace H i a ∧ P.Replace H j b

variable {P G H} [DecidableEq V] {b : Bool}

lemma Replace.short {x y : P.City} (h : P.Replace H x.1 y.1) (hc : H.Connected) :
    (P.graph H b).dist x y ≤ 5 := by
  obtain ⟨hx,hy,he|⟨k,hi,hj,hk⟩⟩ := h
  · have := P.same hx he
    simp [this]
  · have hh : (P.graph H b).Connected := P.connected hc
    have hu : (P.graph H b).Adj x (P.port k x.1) :=
      .inl ⟨hi,P.same hx rfl,rfl⟩
    have hv : (P.graph H b).Adj y (P.port k y.1) :=
      .inl ⟨hj,P.same hy rfl,rfl⟩
    have he := (P.across_path H b k x.1 y.1).trans hk
    have h₁ := hh.dist_triangle (u := x) (v := P.port k x.1) (w := y)
    have h₂ := hh.dist_triangle (u := P.port k x.1) (v := P.port k y.1) (w := y)
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hu] at h₁
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hv.symm] at h₂
    omega

lemma detour (h : P.Alternative G H) (hc : H.Connected)
    {x y : P.City} (ha : (P.graph G b).Adj x y) : (P.graph H b).dist x y ≤ 11 := by
  have hh : (P.graph H b).Connected := P.connected hc
  by_cases hn : (P.graph H b).Adj x y
  · rw [SimpleGraph.dist_eq_one_iff_adj.mpr hn]
    decide
  rcases ha with ⟨he,hx,hy⟩|hs|hs
  · rcases h he with h'|⟨i,j,hij,hi,hj⟩
    · exact (hn (.inl ⟨h',hx,hy⟩)).elim
    · have h₁ : (P.graph H b).dist x (P.port i j) ≤ 5 := Replace.short hi hc
      have h₂ : (P.graph H b).dist y (P.port j i) ≤ 5 := Replace.short hj hc
      rw [SimpleGraph.dist_comm] at h₂
      have h₃ := hh.dist_triangle (u := x) (v := P.port i j) (w := y)
      have h₄ := hh.dist_triangle (u := P.port i j) (v := P.port j i) (w := y)
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr (P.exterior hij)] at h₄
      omega
  · exact (hn (.inr (.inl hs))).elim
  · exact (hn (.inr (.inr hs))).elim

variable {I : Type} {A : Cube I → SimpleGraph V} {k : ℕ}

lemma candidates (f : ∀ z, P.Fits (A z)) (hb : b = true → P.EvenLengths)
    (s : Scope A 4 k) (x : P.City) :
    ∃ U : Finset P.City, U.card ≤ 4 ∧
      ∀ z y, (P.graph (A z) b).Adj x y → y ∈ U := by
  by_cases hx : P.gap x.1 = 0
  · refine ⟨(s.near x.1).image (fun j => P.port j x.1),card_image_le.trans (s.degree _),?_⟩
    intro z y hy
    obtain ⟨ha,he⟩ := (P.tiny hx).mp hy
    exact mem_image.mpr ⟨_,s.covers ha,he.symm⟩
  · have hp := Nat.pos_of_ne_zero hx
    let a : Cube I := fun _ => false
    obtain ⟨U,hu,he⟩ := large (f a) hp hb
    refine ⟨U,by rw [hu]; split <;> decide,?_⟩
    intro z y hy
    apply (he y).mp
    rcases hy with ⟨ha,hi,hj⟩|hs|hs
    · exact .inl ⟨((f a).neighbors _ hp _).mpr (((f z).neighbors _ hp _).mp ha),hi,hj⟩
    · exact .inr (.inl hs)
    · exact .inr (.inr hs)

def scope (f : ∀ z, P.Fits (A z)) (hb : b = true → P.EvenLengths) (s : Scope A 4 k) :
    Scope (fun z => P.graph (A z) b) 4 k where
  near x := (candidates f hb s x).choose
  bits x y := s.bits x.1 y.1
  degree x := (candidates f hb s x).choose_spec.1
  width x y := s.width x.1 y.1
  covers {z x y} h := (candidates f hb s x).choose_spec.2 z y h
  reads x y u v he := by
    have hh := s.reads x.1 y.1 u v he
    simp only [graph,Outer,hh]

end Stretch

end FixedHost.Rank.Graphic

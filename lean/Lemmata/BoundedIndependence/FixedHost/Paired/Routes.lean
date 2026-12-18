module

public import Lemmata.BoundedIndependence.FixedHost.Paired.Pricing
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Paired
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-! Each physical mode traverses all eight cities using cheap edges,
in either direction. A matched pair provides the next cheap step. -/

namespace Town

def middle (mode : Bool) : List (Fin 8) :=
  if mode then [1,0,4,3,7,6] else [1,2,3,4,5,6]

def route (side mode : Bool) :=
  index side mode :: ((if side then (middle mode).reverse else middle mode) ++
    [index (!side) mode])

lemma route_ok : ∀ side mode, (route side mode).Nodup ∧
    (route side mode).toFinset = univ ∧
    (route side mode).IsChain (fun i j => adjacent i j = true) := by
  decide +kernel

variable {E : Type} {p : ℕ}

lemma follow {P : Pricing (Town E p)} {i : E}
    (hc : ∀ a b, adjacent a b → P.cheap (node p i a) (node p i b))
    (l : List (Fin 8)) (a b : Fin 8) (h : (a :: (l ++ [b])).IsChain
      (fun r t => adjacent r t = true)) (u : List (Town E p)) (y : Town E p) :
    toll P (node p i a) (((l ++ [b]).map (node p i)) ++ u) y =
      toll P (node p i b) u y := by
  induction l generalizing a with
  | nil =>
    have he := hc a b ((List.isChain_pair (R := fun r t => adjacent r t = true)).mp h)
    simp [toll_cons,Pricing.extra,he]
  | cons c l ih =>
    obtain ⟨hl,hr⟩ := List.isChain_cons_cons.mp h
    rw [List.cons_append,List.map_cons,List.cons_append,toll_cons,
      ih c hr, show P.extra _ _ = 0 by simp [Pricing.extra,hc a c hl],zero_add]

lemma cheap_path [DecidableEq E] {P : Pricing (Town E p)} {i : E}
    (hc : ∀ a b, adjacent a b → P.cheap (node p i a) (node p i b))
    (side mode : Bool) :
    Passage P (block p i) (pin p (i,side) mode) (pin p (i,!side) mode) := by
  obtain ⟨hn,hs,hh⟩ := route_ok side mode
  refine ⟨(route side mode).map (node p i),hn.map (embed p i).injective,?_,?_⟩
  · ext x
    rw [List.mem_toFinset,List.mem_map,mem_block]
    exact ⟨fun ⟨k,_,he⟩ => ⟨k,he⟩,fun ⟨k,he⟩ => ⟨k,List.mem_toFinset.mp
      (by rw [hs]; exact mem_univ _),he⟩⟩
  intro x y u
  rw [route,List.map_cons,List.cons_append,toll_cons,follow hc _ _ _ hh]
  rfl

end Town

namespace Plan
open Town
variable {J E X : Type} [DecidableEq E] (P : Plan J E X)
  {b : Cube J} {w : Cube E} {s : Side E → Bool}

omit [DecidableEq E] in
lemma report_pin (p : ℕ) {a : Side E} (h : Reports w s a = true) :
    pin p a (w a.1) = rowPort p s a := by
  unfold Reports at h
  have he : w a.1 = !(s a) := by
    cases hw : w a.1 <;> cases hs : s a <;> simp_all
  rw [he,rowPort]

omit [DecidableEq E] in
lemma wire_pin (p : ℕ) {a : Side E} (h : Reports w s a = false) :
    pin p a (w a.1) = privatePort p s a := by
  unfold Reports at h
  have he : w a.1 = s a := by
    cases hw : w a.1 <;> cases hs : s a <;> simp_all
  rw [he,privatePort]

def realization (p : ℕ) (hs : P.Signals b s) (hw : P.RealizesInput b w) :
    Realizes (P.matching hs hw) (P.price p s) where
  area := block p
  port a := pin p a (w a.1)
  apart := Town.apart
  path a := by
    obtain ⟨i,u⟩ := a
    exact cheap_path (fun _ _ h => P.same_block.mpr h) u _
  join := by
    intro a c h
    apply P.cheap.mpr
    right
    refine ⟨a,c,?_⟩
    rcases h with ⟨ha,hc,he⟩|⟨ha,hc,he⟩
    · exact .inl ⟨report_pin p ha,report_pin p hc,he⟩
    · exact .inr ⟨wire_pin p ha,wire_pin p hc,he⟩

end Plan

end FixedHost.Rank.Paired

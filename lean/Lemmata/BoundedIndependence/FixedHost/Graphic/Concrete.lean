module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.Build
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
Choose the signs, a far translate and a single cyclic rail
on the same layered system. The two rail letters are reused,
so the original alphabet of six involutions suffices.
-/
namespace Concrete
open Layered
variable {H : Type} [Group H] {l n g d u N : ℕ} (A : Alphabet H g)

def initial : Equiv.Perm (Layered.Row H l n) :=
  ((Equiv.refl _).prodCongr (Equiv.mulRight (A.step west * A.step east))).prodCongr
    (Equiv.refl _)

lemma ideal [DecidableEq H] (ω : Draws H l n) (hg : 2 ≤ g) :
    Ideal A (Layered.lift A ω hg).coord (initial A) := by
  intro j
  change j.1.2 * (A.step west * A.step east) = j.1.2 * A.step west * A.step east
  rw [mul_assoc]

variable [Fintype H] [DecidableEq H] {regular : Bool}

abbrev Place (H : Type) (l n : ℕ) [DecidableEq H] :=
  Frame (Layered.Row H l n) (Layered.Tile H l n) (Half H l n)

theorem construct (hl : l = Layered.steps) (hg : 100000000 ≤ g) (hn : 0 < n)
    (hu : u ≤ 5*(Fintype.card H*n)) (hz : regular = true → u%2 = 0)
    (hN : N = Graphic.scale regular * (1000000*(Fintype.card H*n)) + u)
    (hd : Layered.scale H l*d ≤ n) :
    ∃ (ω : Draws H l n) (a : Cube (Layered.Row H l n))
      (F : Place H l n) (D : Fill (Layered.Row H l n)),
      D.regular = regular ∧ Fintype.card (F.stretch D).City = N ∧
      IndependentTo (system ω) (2*d) ∧ Single F.R ∧
      (∀ z, F.P.Signals z (labels A ω z)) ∧
      Core (fun z => F.net (labels A ω z)) (translate (system ω) a) (evaluate (system ω))
        (F.stretch D) (2*l) (Fintype.card (Layered.Row H l n)) D.regular := by
  have hl' : 0 < l := by rw [hl]; decide
  have h₂ : 2 ≤ g := by omega
  have hr := rows_card H n hl
  have he := tiles_card H n hl
  have hh : 0 < Fintype.card H := Fintype.card_pos
  have hm := Nat.mul_pos hh hn
  have hj : Nonempty (Layered.Row H l n) := Fintype.card_pos_iff.mp (by omega)
  have ht : Nonempty (Layered.Tile H l n) := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨ω,hω⟩ := Layered.supply (H := H) hl' hn hd
  let L := Layered.lift A ω h₂
  let P := Layered.plan A ω h₂
  have hi := ideal A ω h₂
  obtain ⟨R,hR,hc⟩ := hi.join
  let F : Place H l n := ⟨P,R⟩
  let D : Fill (Layered.Row H l n) := ⟨hj.some,u,regular⟩
  have hh' : P.O.heads.card ≤ 3*(Fintype.card H*n) := Layered.heads
  have he' : 2*Fintype.card (Layered.Tile H l n) = 3*Fintype.card (Layered.Row H l n) := by omega
  obtain ⟨a,ha⟩ := P.G.missing P.O (n := 100*(Fintype.card H*n)) (by omega) (by omega) hr (by omega)
  refine ⟨ω,a,F,D,rfl,?_,hω,hR,signals A ω h₂,?_⟩
  · rw [F.size D he',hr,hN]
    have h : 10000*(100*(Fintype.card H*n)) = 1000000*(Fintype.card H*n) := by omega
    rw [h]
  · have hh'' : 1000000*F.P.O.heads.card ≤ 3*Fintype.card (Layered.Row H l n) := by
      change 1000000*P.O.heads.card ≤ _
      omega
    exact F.build D L hi hR hc hg hh'' hr he' hz
      (show 1000*u ≤ Fintype.card (Layered.Row H l n) by omega)
      (signals A ω h₂) (reads A ω)
      (S := system ω) (fun y => ⟨Layered.word y,encoded A ω h₂ y⟩) ha

end Concrete

end FixedHost.Rank.Graphic

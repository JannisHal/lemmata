module

public import Lemmata.BoundedIndependence.LPPCP.Graphic.Deficit

/-! Read the four terminal votes, charging at most one dissent per unit of
lost degree. The local subtour obstruction is checked on the actual graph,
including expanded switches, rather than contracting a putative tour. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset
open scoped Classical
namespace LPPCP.Graphic.Network.Retained
open Core
variable {A R : Type} [Fintype A] [Fintype R] {P : Network A R} {s : A → Bool}
  (C : P.Retained s)

def ext (a : A) (b : Bool) := C.edge (pin a b) (P.external s a b)
def arm (a : A) (b : Bool) := C.edge (pin a b) (hub (P.center a b))
def axis (a : A) := C.edge (hub a) (hub (P.pair a))
def feeSide (a : A) := C.fee (pin a false) + C.fee (pin a true) + C.fee (hub a) + C.amount (.inl a)

lemma ext_le (a : A) (b : Bool) : C.ext a b ≤ 1 := C.binary ..
lemma axis_le (a : A) : C.axis a ≤ 1 := C.binary ..

lemma pin_eq (a : A) (b : Bool) :
    C.fee (pin a b) + (C.arm a b + C.ext a b) + C.endBit (.inl a) b = 2 := by
  have hn : hub (P.center a b) ≠ P.external s a b := by
    unfold Frame.external; split <;> simp [Frame.dest,Frame.outlet]
  simpa only [Frame.base,sum_insert (notMem_singleton.mpr hn),sum_singleton,Frame.exit,arm,ext] using
    C.balance (pin a b)

lemma hub_eq (a : A) : C.fee (hub a) + (C.axis a + (C.arm a true + C.arm (P.pair a) false)) = 2 := by
  have h := C.balance (hub a)
  simp [Frame.base,Frame.exit] at h
  have h₁ : C.arm a true = C.edge (hub a) (pin a true) := C.symm ..
  have h₂ : C.arm (P.pair a) false = C.edge (hub a) (pin (P.pair a) false) := by
    simp [arm,Frame.center,edge]; exact C.symm ..
  rw [h₁,h₂]; exact h

lemma reverse_axis (a : A) : C.axis (P.pair a) = C.axis a := by
  simp [axis,edge]; exact C.symm ..

/-- `T` chooses which side paths to include with the two hubs. If no
terminal exits these paths and no unused path attaches to a hub, the tour
has an island. -/
def inside (P : Network A R) (a : A) (T : A → Prop) : P.V → Prop
  | .inl (.hub t) => t = a ∨ t = P.pair a
  | .inl (.pin t _) | .inr ⟨.inl t,_⟩ => T t
  | _ => False

lemma escape (a : A) (T : A → Prop) (hT : ∀ t, T t → t = a ∨ t = P.pair a)
    (hz : C.feeSide a + C.feeSide (P.pair a) = 0)
    (he : ∀ t, T t → ∀ b, C.ext t b = 0)
    (ha : ∀ t, t = a ∨ t = P.pair a → ¬T t → ∀ b, C.arm t b = 0) : False := by
  have zero (t) (ht : t = a ∨ t = P.pair a) : C.feeSide t = 0 := by rcases ht with rfl|rfl <;> omega
  have other {t} (ht : t = a ∨ t = P.pair a) : P.pair t = a ∨ P.pair t = P.pair a := by
    rcases ht with rfl|rfl <;> simp
  apply C.no_island (inside P a T) ⟨P.atCore (hub a),.inl rfl⟩ ⟨P.atCore (tap (P.face a).1 none),id⟩
  · rintro (x|⟨l,i⟩) hx
    · cases x with
      | pin t b =>
        have h := zero t (hT t hx); unfold feeSide at h
        change C.fee (pin t b) = 0; cases b <;> omega
      | hub t =>
        have h := zero t hx; unfold feeSide at h; change C.fee (hub t) = 0; omega
      | _ => contradiction
    · cases l with
      | inl t =>
        have h := zero t (hT t hx); unfold feeSide at h
        exact Nat.eq_zero_of_le_zero ((C.paid (.inl t) (i := i)).trans (by omega))
      | inr j => contradiction
  · intro x hx y hy; have hl := C.live x y hy
    rcases x with x|⟨l,i⟩
    · rcases y with y|⟨k,j⟩
      · rw [show (P.graph s).Adj (.inl x) (.inl y) ↔ _ from P.core s x y] at hl
        cases x with
        | hub t =>
          have ht : t = a ∨ t = P.pair a := hx
          simp only [Frame.base,mem_insert,mem_singleton] at hl
          rcases hl with rfl|rfl|rfl
          · exact other ht
          · by_contra hn
            have hh : C.edge (hub t) (pin t true) = C.arm t true := C.symm ..
            exact Nat.ne_of_gt hy (hh.trans (ha t ht hn true))
          · by_contra hn
            have hh : C.edge (hub t) (pin (P.pair t) false) = C.arm (P.pair t) false := by
              simp [arm,edge,Frame.center]; exact C.symm ..
            exact Nat.ne_of_gt hy (hh.trans (ha _ (other ht) hn false))
        | pin t b =>
          simp only [Frame.base,mem_insert,mem_singleton] at hl
          rcases hl with rfl|rfl
          · have ht := hT t hx; cases b
            · exact other ht
            · exact ht
          · exact (Nat.ne_of_gt hy (he t hx b)).elim
        | _ => contradiction
      · obtain ⟨b,rfl,_⟩ := (P.line_core k j x).mp hl.symm
        cases k with
        | inl t => exact hx
        | inr r => cases b <;> contradiction
    · rcases y with y|⟨k,j⟩
      · obtain ⟨b,rfl,_⟩ := (P.line_core l i y).mp hl
        cases l with
        | inl t => exact hx
        | inr r => contradiction
      · have hk := mid_only (P := P) (s := s) (i := i) (j := j) hl
        subst k; cases l <;> exact hx

lemma exits (a : A) (hz : C.feeSide a + C.feeSide (P.pair a) = 0) :
    0 < C.ext a false + C.ext a true + C.ext (P.pair a) false + C.ext (P.pair a) true := by
  by_contra! h
  apply C.escape a (fun t => t = a ∨ t = P.pair a) (fun _ => id) hz
  · rintro t (rfl|rfl) b <;> cases b <;> omega
  · exact fun _ ht hn => (hn ht).elim

lemma side_exits (a : A) (hz : C.feeSide a + C.feeSide (P.pair a) = 0) :
    0 < C.ext a false + C.ext a true + C.arm (P.pair a) false + C.arm (P.pair a) true := by
  by_contra! h
  apply C.escape a (fun t => t = a) (fun _ ht => .inl ht) hz
  · rintro _ rfl b; cases b <;> omega
  · rintro t (he|he) ht b
    · exact (ht he).elim
    · rw [he]; cases b <;> omega

lemma side_budget (a : A) : ∃ k : ℕ,
    C.feeSide a + C.arm a false + C.arm a true + C.ext a false + C.ext a true = 2 + C.fee (hub a) + 2*k := by
  obtain ⟨k,hk⟩ := C.end_account (.inl a)
  have hl := C.bit (.inl a) false; have hr := C.bit (.inl a) true
  have h₀ := C.pin_eq a false; have h₁ := C.pin_eq a true
  exact ⟨C.amount (.inl a)-k,by unfold feeSide; omega⟩

lemma full (a : A) (hz : C.feeSide a = 0) :
    C.fee (hub a) = 0 ∧ C.arm a false+C.ext a false = 1 ∧ C.arm a true+C.ext a true = 1 := by
  unfold feeSide at hz
  have := C.pin_eq a true; have := C.pin_eq a false; have := C.bit (.inl a) true
  have := C.bit (.inl a) false; have := C.end_payment (.inl a); omega

def dissent (a : A) (b m : Bool) := if b = m then 1 - C.ext a b else C.ext a b

def errors (a : A) (m : Bool) := C.dissent a false m + C.dissent a true m

def read (a : A) := decide (C.errors a true + C.errors (P.pair a) true <
      C.errors a false + C.errors (P.pair a) false)

lemma read_pair (a : A) : C.read (P.pair a) = C.read a := by simp [read,add_comm]

lemma complementary (a : A) : C.errors a false + C.errors a true = 2 := by
  have := C.ext_le a false; have := C.ext_le a true; simp [errors,dissent]; omega

lemma count_votes (a : A) : C.errors a false + 2*C.ext a false = 1+C.ext a false+C.ext a true := by
  have := C.ext_le a false; simp [errors,dissent]; omega

lemma parity (a : A) : ∃ i j : ℕ, C.feeSide a + C.feeSide (P.pair a) +
    C.errors a false + C.errors (P.pair a) false + 2*i = 2*j := by
  obtain ⟨k,hk⟩ := C.side_budget a; obtain ⟨l,hl⟩ := C.side_budget (P.pair a)
  have hp := C.hub_eq (P.pair a); rw [Frame.swap_pair,C.reverse_axis] at hp
  refine ⟨C.ext a false+C.ext (P.pair a) false,1+k+l+C.fee (hub a)+C.fee (hub (P.pair a))+C.axis a,?_⟩
  linarith only [hk,hl,hp,C.hub_eq a,C.count_votes a,C.count_votes (P.pair a)]

lemma no_tie (a : A) (hz : C.feeSide a + C.feeSide (P.pair a) = 0) :
    C.errors a false + C.errors (P.pair a) false ≠ 2 := by
  have hp := C.hub_eq (P.pair a); rw [Frame.swap_pair,C.reverse_axis] at hp
  have hx := C.side_exits (P.pair a); rw [Frame.swap_pair,add_comm (C.feeSide (P.pair a))] at hx
  have ht := C.hub_eq a; have hu := C.axis_le a
  have h₁ := C.full a (by omega); have h₂ := C.full (P.pair a) (by omega)
  have h₃ := C.exits a hz; have h₄ := C.side_exits a hz; have h₅ := hx hz
  have hv := C.count_votes a; have hv' := C.count_votes (P.pair a)
  omega

lemma majority (a : A) : C.errors a (C.read a) + C.errors (P.pair a) (C.read a) ≤
    C.feeSide a + C.feeSide (P.pair a) := by
  obtain ⟨i,j,h⟩ := C.parity a
  have ht := C.no_tie a; have h₁ := C.complementary a; have h₂ := C.complementary (P.pair a)
  cases he : C.read a <;> simp [read] at he <;> omega
end LPPCP.Graphic.Network.Retained

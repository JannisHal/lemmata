module

public import Lemmata.BoundedIndependence.LPPCP.Graphic.Metric
public import Lemmata.BoundedIndependence.LPPCP.TSP.Tour

/-! Doubling the switch layout, joining the free private pins across copies,
and padding one guard give the two size formulas on the same row data. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset
open scoped Classical
namespace LPPCP.Graphic
abbrev Side (E : Type) := E × Bool

/-- A fixed point of `wire` denotes an unwired end of an occurrence list. -/
structure Board (J E : Type) where
  face : Side E ≃ J × Color
  wire : Side E → Side E
  undo : Function.Involutive wire
  loose : ∃ a, wire a = a
  order : TSP.Tour J

namespace Board
variable {J E : Type} (D : Board J E)

abbrev A (E : Type) := Bool × Side E
abbrev R (J : Type) := Bool × J

def cross (u : A E) : A E :=
  if D.wire u.2 = u.2 then (!u.1,u.2) else (u.1,D.wire u.2)

lemma exchange : Function.Involutive D.cross := by
  rintro ⟨b,a⟩
  by_cases h : D.wire a = a
  · simp [cross,h]
  · simp [cross,h,D.undo a,Ne.symm h]

lemma unequal (u : A E) : D.cross u ≠ u := by
  obtain ⟨b,a⟩ := u; unfold cross; split <;> simp_all

def double : Frame (A E) (R J) where
  pair u := (u.1,u.2.1,!u.2.2)
  swap := by rintro ⟨b,i,k⟩; simp
  diff := by rintro ⟨b,i,k⟩; simp
  peer := D.cross
  mates := D.exchange
  apart := D.unequal
  face := (Equiv.prodCongr (Equiv.refl Bool) D.face).trans (Equiv.prodAssoc Bool J Color).symm
  next := Equiv.prodCongr (Equiv.refl Bool) D.order.val

def build (r : Bool) (q : ℕ) (j : J) : Network (A E) (R J) where
  toFrame := D.double
  cubic := r
  extra i := if i = (false,j) then q else 0

abbrev labels (s : Side E → Bool) : A E → Bool := fun u => s u.2

variable [Fintype J] (r : Bool) (q : ℕ) (j : J)

theorem linked : (D.build r q j).Linked := by
  intro T hn hc
  have all (b : Bool) (i k : J) : T (b,i) → T (b,k) :=
    D.order.all (fun a => T (b,a)) (fun a => hn (b,a)) i k
  rintro ⟨b,i⟩ ⟨b',k⟩ hi
  rcases Bool.eq_or_eq_not b' b with rfl|rfl
  · exact all _ _ _ hi
  obtain ⟨a,ha⟩ := D.loose
  have h := hc (b,a) (all b i (D.face a).1 hi)
  change T ((D.double.face (D.cross (b,a))).1) at h
  rw [show D.cross (b,a) = (!b,a) by simp [cross,ha]] at h
  exact all (!b) (D.face a).1 k h

theorem connected (s : A E → Bool) : ((D.build r q j).graph s).Connected := by
  have : Nonempty J := ⟨j⟩
  exact (D.build r q j).connected s (D.linked r q j)

theorem bound (s t : A E → Bool) {x y : (D.build r q j).V}
    (h : ((D.build r q j).graph s).Adj x y) : ((D.build r q j).graph t).dist x y ≤ 11 :=
  (D.build r q j).reroute (D.connected r q j t) h

variable [Fintype E]

theorem size : Fintype.card (D.build r q j).V =
    (if r then 60 else 36)*Fintype.card J + (if r then 2 else 1)*q := by
  rw [Network.size]
  have he : (∑ i, (D.build r q j).extra i) = q := by simp [build]
  rw [he]; change (if r then 30 else 18)*Fintype.card (Bool × J) + _ = _
  cases r <;> simp [build] <;> ring

/-- Quantifiers over labels and endpoints are simultaneous. The row set,
ordering, wires, expansion flag and padding do not vary with the objective. -/
theorem construction (s : Side E → Bool) :
    let P := D.build r q j
    let G := P.graph (labels s)
    Fintype.card P.V = (if r then 60 else 36)*Fintype.card J + (if r then 2 else 1)*q ∧
    G.Connected ∧ (∀ x, (P.nb (labels s) x).card ≤ 3 ∧ (r → (P.nb (labels s) x).card = 3)) ∧
    (∀ x, (P.possible x).card ≤ 5) ∧
    ∀ x y, G.Adj x y → y ∈ P.possible x ∧ ∀ t, (P.graph (labels t)).dist x y ≤ 11 := by
  intro P G
  exact ⟨D.size r q j,D.connected _ _ _ _,P.degrees _,P.possible_size,
    fun _ _ h => ⟨P.covers _ h,fun t => D.bound r q j _ (labels t) h⟩⟩

end Board
end LPPCP.Graphic

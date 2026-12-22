module

public import Lemmata.TspBounds.Diamond.Plan

/-! Partition the degree sum into internal and external terms. Each original
edge has exactly one possible pair of ports, even for adjacent diamonds. -/

@[expose] public noncomputable section

namespace Lemmata.TspBounds.Diamond
open Finset SimpleGraph Lemmata.BoundedIndependence.FixedHost.Rank.Graphic

variable {V : Type} (P : Stretch V)

def inside (z : Load P.City) (i : V) :=
  ∑ a : Fin (P.gap i + 1), ∑ b : Fin (P.gap i + 1), z ⟨i,a⟩ ⟨i,b⟩

def pt {i : V} (hi : P.gap i = 3) (a : Fin 4) : P.City :=
  ⟨i,⟨a.val,by omega⟩⟩

variable {P} {G : SimpleGraph V} {z : Load P.City} {i : V}

lemma four (hi : P.gap i = 3) (f : P.City → ℕ) :
    (∑ a : Fin (P.gap i + 1), f ⟨i,a⟩) =
      f (pt P hi 0) + f (pt P hi 1) + f (pt P hi 2) + f (pt P hi 3) := by
  let e : Fin 4 ≃ Fin (P.gap i + 1) := finCongr (by omega)
  rw [← Equiv.sum_comp e (fun a => f ⟨i,a⟩),Fin.sum_univ_four]
  rfl

lemma every {Q : P.City → Prop} (hi : P.gap i = 3) (h : ∀ a, Q (pt P hi a))
    (x : P.City) (hx : x.1 = i) : Q x := by
  have := x.2.isLt
  have hg := (congrArg P.gap hx).trans hi
  let a : Fin 4 := ⟨x.2.val,by omega⟩
  rw [show x = pt P hi a from P.ext hx rfl]
  exact h a

variable [DecidableEq V]

lemma inside_small (h : Legal (P.graph G true) z) (hi : P.gap i = 0) :
    inside P z i = 0 := by
  refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
  have he : (⟨i,a⟩ : P.City) = ⟨i,b⟩ := P.same hi rfl
  rw [he,h.zero]

/-- The multiplicities retained by contraction. -/
def outer (P : Stretch V) (z : Load P.City) : Load V :=
  fun i j => z (P.port i j) (P.port j i)

lemma outer_legal (h : Legal (P.graph G true) z) : Legal G (outer P z) := by
  refine ⟨fun i j => h.sym _ _,?_⟩
  intro i j he
  by_cases hn : i = j
  · subst j; simp [outer,h.zero] at he
  exact (P.across (h.edge _ _ he) hn).1

variable [Fintype V]

def exitSum (P : Stretch V) (w : Load V) (x : P.City) :=
  ∑ j, if x = P.port x.1 j then w x.1 j else 0

lemma row_split (h : Legal (P.graph G true) z) (x : P.City) :
    deg z x = (∑ b : Fin (P.gap x.1 + 1), z x ⟨x.1,b⟩) + exitSum P (outer P z) x := by
  unfold deg exitSum
  rw [Fintype.sum_sigma]
  have eq (j : V) : (∑ b : Fin (P.gap j + 1), z x ⟨j,b⟩) =
      (if j = x.1 then (∑ b : Fin (P.gap x.1 + 1), z x ⟨x.1,b⟩) else 0) +
      if x = P.port x.1 j then outer P z x.1 j else 0 := by
    by_cases hj : j = x.1
    · subst j; simp [outer,h.zero]
    have everyEdge (b : Fin (P.gap j + 1)) (he : 0 < z x ⟨j,b⟩) :
        x = P.port x.1 j ∧ (⟨j,b⟩ : P.City) = P.port j x.1 :=
      (P.across (h.edge _ _ he) (Ne.symm hj)).2
    rw [ite_eq_right hj,zero_add]
    split
    next hx =>
      rw [Fintype.sum_eq_single (f := fun b : Fin (P.gap j + 1) => z x ⟨j,b⟩) (P.port j x.1).2]
      · exact congrArg (fun y => z y (P.port j x.1)) hx
      · intro b hb
        exact Nat.eq_zero_of_not_pos fun he => hb (by
          have hv := congrArg (fun y : P.City => y.2.val) (everyEdge b he).2
          exact Fin.ext hv)
    next hx => exact sum_eq_zero fun b _ => Nat.eq_zero_of_not_pos fun he => hx (everyEdge b he).1
  rw [sum_congr rfl fun j (_ : j ∈ univ) => eq j, sum_add_distrib]
  simp

lemma exit_total (P : Stretch V) (w : Load V) (i : V) :
    (∑ a : Fin (P.gap i + 1), exitSum P w ⟨i,a⟩) = deg w i := by
  unfold exitSum deg
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have eq (a : Fin (P.gap i + 1)) : (⟨i,a⟩ : P.City) = P.port i j ↔ a = (P.port i j).2 := by
    constructor
    · intro he; exact Fin.ext (congrArg (fun x : P.City => x.2.val) he)
    · rintro rfl; rfl
  change (∑ a : Fin (P.gap i + 1), if (⟨i,a⟩ : P.City) = P.port i j then w i j else 0) = _
  refine (Fintype.sum_eq_single (f := fun a : Fin (P.gap i + 1) =>
    if (⟨i,a⟩ : P.City) = P.port i j then w i j else 0) (P.port i j).2 ?_).trans ?_
  · exact fun a ha => ite_eq_right (fun he => ha ((eq a).mp he))
  · exact ite_eq_left ((eq _).mpr rfl)

lemma fibre (h : Legal (P.graph G true) z) (i : V) :
    (∑ a : Fin (P.gap i + 1), deg z ⟨i,a⟩) = inside P z i + deg (outer P z) i := by
  simp only [row_split h,sum_add_distrib,exit_total,inside]

lemma total (h : Legal (P.graph G true) z) :
    mass z = (∑ i, inside P z i) + mass (outer P z) := by
  unfold mass
  rw [Fintype.sum_sigma]
  simp only [fibre h,sum_add_distrib]

lemma exit_pair (s : Plan G P) {w : Load V} (h : Legal G w) (x : P.City)
    (hx : P.gap x.1 = 3) :
    exitSum P w x = (if x.2.val = 0 then w x.1 (P.l x.1) else 0) +
      if x.2.val = 3 then w x.1 (P.r x.1) else 0 := by
  have pos : 0 < P.gap x.1 := by omega
  have hn := s.fits.distinct x.1 pos
  let f := fun j => if x = P.port x.1 j then w x.1 j else 0
  have eq : exitSum P w x = ∑ j ∈ ({P.l x.1,P.r x.1} : Finset V), f j := by
    refine (sum_subset (subset_univ _) ?_).symm
    intro j _ hj
    have hz : w x.1 j = 0 := Nat.eq_zero_of_not_pos fun hp =>
      hj (by simpa using (s.fits.neighbors x.1 pos j).mp (h.edge _ _ hp))
    simp [hz]
  have a : x = P.start x.1 ↔ x.2.val = 0 :=
    ⟨fun h => congrArg (fun y : P.City => y.2.val) h,fun h => P.ext rfl h⟩
  have b : x = P.finish x.1 ↔ x.2.val = 3 :=
    ⟨fun h => (congrArg (fun y : P.City => y.2.val) h).trans hx,fun h => P.ext rfl (h.trans hx.symm)⟩
  rw [eq,sum_pair hn]
  simp [f,P.port_eq,hn,a,b]

omit [Fintype V] [DecidableEq V] in
lemma inner_row (z : Load P.City) (hi : P.gap i = 3) (a : Fin 4) :
    let x := pt P hi
    (∑ b : Fin (P.gap i + 1), z (x a) ⟨i,b⟩) =
      z (x a) (x 0) + z (x a) (x 1) + z (x a) (x 2) + z (x a) (x 3) := by
  exact four hi (z (pt P hi a))

omit [Fintype V] in
lemma inside_four (h : Legal (P.graph G true) z) (hi : P.gap i = 3) :
    let x := pt P hi
    inside P z i = 2 * (z (x 0) (x 1) + z (x 0) (x 2) + z (x 0) (x 3) +
      z (x 1) (x 2) + z (x 1) (x 3) + z (x 2) (x 3)) := by
  let x := pt P hi
  unfold inside
  rw [four hi (fun a => ∑ b : Fin (P.gap i + 1), z a ⟨i,b⟩)]
  simp only [inner_row z hi,h.zero]
  rw [h.sym (x 1) (x 0),h.sym (x 2) (x 0),h.sym (x 2) (x 1),h.sym (x 3) (x 0),
    h.sym (x 3) (x 1),h.sym (x 3) (x 2)]
  ring

end Lemmata.TspBounds.Diamond

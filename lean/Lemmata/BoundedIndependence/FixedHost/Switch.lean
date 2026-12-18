module

public import Lemmata.BoundedIndependence.FixedHost.Rounding
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-!
Each count is a count of retained cheap tour edges. The three strict
inequalities exclude the proper cycles 0-1-2-3-4-0, 3-4-5-6-7-3 and
0-1-2-3-7-6-5-4-0. Terminals 2 and 5 may each have two exterior links.
-/
namespace FixedHost
open Finset

structure Switch where
  p : ℕ
  q : ℕ
  c : ℕ
  d : ℕ
  x01 : ℕ
  x12 : ℕ
  x23 : ℕ
  x34 : ℕ
  x45 : ℕ
  x56 : ℕ
  x67 : ℕ
  x04 : ℕ
  x37 : ℕ
  p_le : p ≤ 1
  q_le : q ≤ 1
  h01 : x01 ≤ 1
  h12 : x12 ≤ 1
  h23 : x23 ≤ 1
  h34 : x34 ≤ 1
  h45 : x45 ≤ 1
  h56 : x56 ≤ 1
  h67 : x67 ≤ 1
  h04 : x04 ≤ 1
  h37 : x37 ≤ 1
  deg0 : x01+x04+p ≤ 2
  deg1 : x01+x12 ≤ 2
  deg2 : x12+x23+c ≤ 2
  deg3 : x23+x34+x37 ≤ 2
  deg4 : x34+x45+x04 ≤ 2
  deg5 : x45+x56+d ≤ 2
  deg6 : x56+x67 ≤ 2
  deg7 : x67+x37+q ≤ 2
  noLeft : x01+x12+x23+x34+x04 < 5
  noRight : x34+x45+x56+x67+x37 < 5
  noRing : x01+x12+x23+x37+x67+x56+x45+x04 < 8

namespace Switch

def deficit (s : Switch) : ℕ :=
  16 - (2*(s.x01+s.x12+s.x23+s.x34+s.x45+s.x56+s.x67+s.x04+s.x37)
    + s.p + s.q + s.c + s.d)

def change (s : Switch) : ℕ := if s.p = s.q then 0 else 1

theorem clean (s : Switch) (h : s.deficit = 0) :
    (s.p = 1 ∧ s.q = 1 ∧ s.c = 0 ∧ s.d = 0 ∧
     s.x01 = 1 ∧ s.x12 = 1 ∧ s.x23 = 1 ∧ s.x34 = 1 ∧ s.x45 = 1 ∧
     s.x56 = 1 ∧ s.x67 = 1 ∧ s.x04 = 0 ∧ s.x37 = 0) ∨
    (s.p = 0 ∧ s.q = 0 ∧ s.c = 1 ∧ s.d = 1 ∧
     s.x01 = 1 ∧ s.x12 = 1 ∧ s.x23 = 0 ∧ s.x34 = 1 ∧ s.x45 = 0 ∧
     s.x56 = 1 ∧ s.x67 = 1 ∧ s.x04 = 1 ∧ s.x37 = 1) := by
  unfold deficit at h
  by_cases hx : s.x23 = 1
  · left
    cases s
    simp only at *
    omega
  right
  cases s
  simp only at *
  omega

theorem change_le (s : Switch) : s.change ≤ s.deficit := by
  by_cases h : s.deficit = 0
  · have hm := s.clean h
    unfold change
    split <;> omega
  · unfold change
    split <;> omega

theorem change_parity (s : Switch) : s.change % 2 = (s.p + s.q) % 2 := by
  have := s.p_le
  have := s.q_le
  unfold change
  split <;> omega

theorem row_parity (s : Switch) : (s.deficit - s.change) % 2 = (s.c + s.d) % 2 := by
  have hc := s.change_le
  have hp := s.change_parity
  have hd : (s.deficit+s.p+s.q+s.c+s.d)%2 = 0 := by
    unfold deficit
    cases s
    simp only
    omega
  omega

end Switch

/-- All the links of a route line up in the given order. -/
def Route {J : Type} (f : J → Switch) : ℕ → List J → ℕ → Prop
  | start, [], finish => start = finish
  | start, j :: tail, finish => start = (f j).p ∧ Route f (f j).q tail finish

namespace Route
variable {J : Type} {f : J → Switch} {l : List J} {a b : ℕ}

theorem parity (hr : Route f a l b) :
    (l.map (fun j => (f j).change)).sum % 2 = (a+b)%2 := by
  induction l generalizing a with
  | nil => simp only [Route] at hr; simp only [List.map_nil, List.sum_nil]; omega
  | cons j l ih =>
    obtain ⟨hl, hr'⟩ := hr
    have := ih hr'
    have := (f j).change_parity
    simp only [List.map_cons, List.sum_cons]
    omega

theorem same (hr : Route f a l b) (hz : (l.map (fun j => (f j).change)).sum = 0) :
    ∀ j ∈ l, (f j).p = a := by
  induction l generalizing a with
  | nil => simp
  | cons j l ih =>
    obtain ⟨hl, hr'⟩ := hr
    simp only [List.map_cons, List.sum_cons, Nat.add_eq_zero_iff] at hz
    obtain ⟨hzj, hzl⟩ := hz
    have he : (f j).p = (f j).q := by
      unfold Switch.change at hzj
      split at hzj <;> omega
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk'
    · exact hl.symm
    · exact (ih hr' hzl k hk').trans (he.symm.trans hl.symm)

end Route
end FixedHost

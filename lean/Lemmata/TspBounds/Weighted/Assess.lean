module

public import Lemmata.TspBounds.Weighted.Six

@[expose] public section

namespace Lemmata.TspBounds

/-! A shortfall against a prescribed charge is possible only at a hub
with total exterior multiplicity two, even at every port. -/
noncomputable section
namespace TspWeighted
variable {a d : Six}

def bill (hub t : Bool) (d : Six) := 73 + toll hub t (view t d)

lemma Grades.valid (h : Grades a d) (t : Bool) : TspWeighted.valid (view t d) := by
  have he := odd_false.mpr h.even
  simp only [odd_add] at he
  cases t <;>
    change (odd (d 0) ^^ odd (d 2)) = _ <;>
    simp [view,flip] <;> grind

lemma clean_charge (h : TspSwitch.clean (d 0) (d 2) (d 3) (d 5)) (hub t : Bool) :
    toll hub t (view t d) = 0 := by
  rcases h with ⟨h0,h2,h3,h5⟩|⟨h0,h2,h3,h5⟩ <;> cases t <;>
    simp [toll,view,flip,odd,h0,h2,h3,h5]

lemma assessed (h : Grades a d) (hub t : Bool) :
    bill hub t d ≤ cost6 a d ∨
      hub = true ∧ bill hub t d = 116 ∧ 88 ≤ cost6 a d ∧
        (∀ k, Even (d k)) ∧ outside d = 2 := by
  have hb := h.base
  by_cases hc : cost6 a d < 87
  · left
    rw [bill,clean_charge (h.cheap hc)]
    exact hb
  by_cases hl : odd (d 0) ^^ odd (d 2)
  · left
    unfold bill toll
    change 73 + (if (odd (d 0) ^^ odd (d 2)) = true then _ else _) ≤ _
    rw [ite_eq_left hl]; split <;> omega
  have he := h.repeated (odd_false.mp (by rw [odd_add]; simpa using hl))
  have hz : (odd (d 0) ^^ odd (d 2)) = false := by simpa using hl
  have ht : bill hub t d = 73 + if hub && !odd (d 0) && !odd (d (flip t 5)) then 43 else 15 := by
    simp [bill,toll,view,hz]
  rw [ht]
  split
  next h₀ =>
    by_cases hw : 116 ≤ cost6 a d
    · exact .inl hw
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h₀
    have hu := odd_false.mpr h.even
    simp only [odd_add] at hu
    have hall (i) : Even (d i) := by
      obtain ⟨h₁,h₄⟩ := h.blank
      rw [← odd_false]
      cases t <;> simp [flip] at h₀ <;> fin_cases i <;> simp [h₁,h₄,show odd 0 = false by rfl] <;> grind
    exact .inr ⟨h₀.1.1,rfl,he,hall,h.doubled hall (by omega)⟩
  next => exact .inl (by omega)

end TspWeighted

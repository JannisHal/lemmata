module

public import Lemmata.BoundedIndependence.FixedHost.Switch
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
namespace FixedHost
open Finset

/-- External links at U and V are the links between consecutive rows and to
    the variable route. All other fields count retained edges inside the row.
    The two internal contact counts count edges once each. -/
structure RowFrame where
  outU : ℕ
  outV : ℕ
  uv : ℕ
  uc : ℕ
  ud : ℕ
  vc : ℕ
  cc : ℕ
  dd : ℕ
  degU : outU + uv + uc + ud ≤ 2
  degV : outV + uv + vc ≤ 2
  cap : outU + outV ≤ 3

def RowFrame.deficit (r : RowFrame) : ℕ :=
  4 - (r.outU+r.outV+2*r.uv+r.uc+r.ud+r.vc)

variable {V : Type}

/-- Retained degree identities, permitted target prices, and the tour cuts
    for the set W of a clean row and its two one-anchor deletions. -/
structure Realizes (vs : Finset V) (b : Bool) (f : V → Switch) (r : RowFrame) : Prop where
  sideC : (∑ v ∈ vs, (f v).c) = 2*r.cc + r.uc + r.vc
  sideD : (∑ v ∈ vs, (f v).d) = 2*r.dd + r.ud
  evenPrice : b = false → r.ud = 0
  oddPrice : b = true → r.uv + r.uc = 0
  cuts : r.deficit = 0 → (∀ v ∈ vs, (f v).deficit = 0) →
    2 ≤ r.outU+r.outV ∧ 2 ≤ r.outV+r.uv+r.uc+r.ud ∧ 2 ≤ r.outU+r.uv+r.vc

def rowCharge (vs : Finset V) (f : V → Switch) (r : RowFrame) :=
  r.deficit + ∑ v ∈ vs, ((f v).deficit - (f v).change)

lemma sum_parity {ι : Type} {s : Finset ι} {f g : ι → ℕ}
    (h : ∀ i ∈ s, f i % 2 = g i % 2) :
    (∑ i ∈ s, f i) % 2 = (∑ i ∈ s, g i) % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    have := h i (mem_insert_self _ _)
    have h' := ih (fun j hj => h j (mem_insert_of_mem hj))
    omega

namespace Realizes
variable {vs : Finset V} {b : Bool} {f : V → Switch} {r : RowFrame}

theorem parity (hr : Realizes vs b f r) :
    rowCharge vs f r % 2 = (r.outU + r.outV) % 2 := by
  have hp := sum_parity (s := vs)
    (f := fun v => (f v).deficit - (f v).change)
    (g := fun v => (f v).c + (f v).d) (fun v _ => (f v).row_parity)
  rw [sum_add_distrib, hr.sideC, hr.sideD] at hp
  have := r.degU
  have := r.degV
  unfold rowCharge RowFrame.deficit
  omega

theorem correct (hr : Realizes vs b f r) (y : V → Bool)
    (hz : rowCharge vs f r = 0)
    (hm : ∀ v ∈ vs, (f v).change = 0 ∧ y v = decide ((f v).p = 0)) :
    (∑ v ∈ vs, (y v).toNat) % 2 = b.toNat := by
  unfold rowCharge at hz
  obtain ⟨ha,hc⟩ := Nat.add_eq_zero_iff.mp hz
  have hclean : ∀ v ∈ vs, (f v).deficit = 0 := by
    intro v hv
    have := sum_eq_zero_iff.mp hc v hv
    have := (hm v hv).1
    omega
  have hd : (∑ v ∈ vs, (y v).toNat) = 2*r.dd + r.ud := by
    rw [← hr.sideD]
    refine sum_congr rfl ?_
    intro v hv
    rw [(hm _ hv).2]
    rcases (f v).clean (hclean v hv) with he|he <;> simp [he.1,he.2.2.2.1]
  obtain ⟨ht,hl,hright⟩ := hr.cuts ha hclean
  have hpar := hr.parity
  have hrz : rowCharge vs f r = 0 := by simp [rowCharge, ha, hc]
  rw [hrz] at hpar
  have := r.cap
  have := r.degU
  have := r.degV
  unfold RowFrame.deficit at ha
  have hlinks : r.outU = 1 ∧ r.outV = 1 := by omega
  rw [hd]
  cases hb : b
  · have := hr.evenPrice hb
    simp only [Bool.toNat_false]
    omega
  · have := hr.oddPrice hb
    simp only [Bool.toNat_true]
    omega

end Realizes
end FixedHost
